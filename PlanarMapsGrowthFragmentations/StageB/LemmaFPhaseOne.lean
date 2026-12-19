/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFTwoPhase
public import PlanarMapsGrowthFragmentations.StageB.LemmaFCycleConfig

/-!
# Phase-one agreement with the actual outgoing low-edge choice
-/

@[expose] public section

open scoped Classical List

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open StatefulPeeling PeelingD2

/-- Choose the ideal offset corresponding to the outgoing low dart on the actual
finite cycle. A fallback is needed only off the coupled event. -/
noncomputable def phaseOneOffset (s : IntervalState) (flags : List Bool) : ℕ :=
  if h : ∃ j < flags.length, ∃ l r g, flags = l ++ false :: r ∧ j = l.length ∧
      s.labels.rotate ((outgoingLowEdge s.labels).getD 0) =
        Label.low :: (r.map activeLabel ++ inactiveGap g ++ l.map activeLabel)
  then h.choose else 0

/-- The adapted ideal offset is valid even after the coupling has failed. -/
theorem phaseOneOffset_lt (s : IntervalState) {flags : List Bool} (h : flags ≠ []) :
    phaseOneOffset s flags < flags.length := by
  unfold phaseOneOffset
  split
  · rename_i h
    exact h.choose_spec.1
  · exact List.length_pos_iff.mpr h

/-- A low flag supplies a real low dart when the finite labels encode the ideal arc. -/
theorem EncodesInterval.outgoingLow_isSome {s : IntervalState} {flags : List Bool}
    (henc : EncodesInterval s.labels flags) (hlow : false ∈ flags) :
    (outgoingLowEdge s.labels).isSome := by
  obtain ⟨g, hg⟩ := henc
  have hm : Label.low ∈ s.labels := hg.mem_iff.mpr
    (List.mem_append_left _ (List.mem_map.mpr ⟨false, hlow, rfl⟩))
  rw [outgoingLowEdge, List.findIdx?_isSome, List.any_eq_true]
  exact ⟨.low, hm, rfl⟩

/-- Simultaneous finite and ideal phase-one transition, at the edge actually chosen
by the trial. The finite update here is before the phase-two reset. -/
theorem phaseOne_actual_step {s : IntervalState} {flags : List Bool} {j : ℕ}
    (henc : EncodesInterval s.labels flags) (hj : outgoingLowEdge s.labels = some j)
    (e : OrientedJump)
    (hmargin : e = .grow ∨ flags.length + e.loss < s.labels.length ∧
      2 * e.loss + 1 < s.labels.length) :
    let k := phaseOneOffset s flags
    let s' := s.advance (s.hole, j) (finiteIntervalEvent s.labels.length e)
    EncodesInterval s'.labels (idealStep flags k e) ∧
      s'.depth = s.depth + layerIncrement (idealRetain (idealRaw flags k e)) ∧
      (s'.labels.length : ℤ) = (s.labels.length : ℤ) + jumpIncrement e := by
  obtain ⟨hidx, hlo, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
  have hlabel : s.labels[j]? = some .low :=
    List.getElem?_eq_some_iff.mpr ⟨hidx, by simpa using hlo⟩
  have h : ∃ k < flags.length, ∃ l r g, flags = l ++ false :: r ∧ k = l.length ∧
      s.labels.rotate ((outgoingLowEdge s.labels).getD 0) =
        Label.low :: (r.map activeLabel ++ inactiveGap g ++ l.map activeLabel) := by
    obtain ⟨l, r, g, hflags, hs⟩ := henc.at_low hlabel
    exact ⟨l.length, by simp [hflags], l, r, g, hflags, rfl, by simpa [hj] using hs⟩
  obtain ⟨_, l, r, g, hflags, hk, hrot⟩ := h.choose_spec
  have hs : s.labels.rotate j =
      activeLabel false :: (r.map activeLabel ++ inactiveGap g ++ l.map activeLabel) := by
    simpa [hj, activeLabel] using hrot
  have hh := congrArg List.length hs
  simp only [List.length_rotate, List.length_cons, List.length_append, List.length_map,
    List.length_replicate] at hh
  have hsize : e = .grow ∨ e.loss < g ∧ 2 * e.loss + 1 < s.labels.length := by
    rcases hmargin with he | ⟨ha, hp⟩
    · exact Or.inl he
    · rw [hflags, List.length_append, List.length_cons] at ha
      exact Or.inr ⟨by omega, hp⟩
  have hout : phaseOneOffset s flags = l.length := by
    unfold phaseOneOffset
    rwa [dite_eq_left h]
  rw [hout, hflags]
  exact ⟨(finiteInterval_step_depth (pos := (s.hole, j)) hs hsize).1,
    (finiteInterval_step_depth (pos := (s.hole, j)) hs hsize).2,
    finiteInterval_length (pos := (s.hole, j)) hs (hsize.imp_right And.right)⟩

/-- First choose the outgoing dart and then do the raw phase-one update on the
oriented trace. On the controlled paths a low origin always exists. -/
def phaseOneAdvance (s : IntervalState) (e : OrientedJump) : IntervalState :=
  s.advance (s.hole, (outgoingLowEdge s.labels).getD 0) (finiteIntervalEvent s.labels.length e)

/-- The native trial issues the coupled position if the growth budgets allow it. -/
theorem phaseOne_choose_eq {limits : TrialLimits} {s : IntervalState} {n j : ℕ}
    (hj : outgoingLowEdge s.labels = some j) (hp : limits.barrier ≤ s.labels.length)
    (hn : n < limits.growthSteps) (hh : s.depth < limits.growthDepth) :
    (TrialState.mk s (.grow n)).choose limits = some (s.hole, j) := by
  simp [TrialState.choose, hj, hp, hn, hh]

/-- A controlled phase-one prefix stops when it first attains the arc target.
The conditions are evaluated on the adapted ideal flags and finite-cycle clock. -/
def PhaseOneReady (limits : TrialLimits) :
    ℕ → IntervalState → List Bool → List OrientedJump → Prop
  | _, _, flags, [] => limits.target ≤ flags.length
  | n, s, flags, e :: t =>
    limits.target > flags.length ∧ false ∈ flags ∧
      limits.barrier ≤ s.labels.length ∧ n < limits.growthSteps ∧ s.depth < limits.growthDepth ∧
      (e = .grow ∨ flags.length + e.loss < s.labels.length ∧ 2 * e.loss + 1 < s.labels.length) ∧
      PhaseOneReady limits (n + 1) (phaseOneAdvance s e)
        (idealStep flags (phaseOneOffset s flags) e) t

/-- Every controlled phase-one prefix is executable by the actual two-phase
policy, with its finite-cycle weight. -/
theorem phaseOne_ready_plan {limits : TrialLimits} {i n : ℕ} {s : IntervalState}
    {flags : List Bool} {trace : List OrientedJump} {q : List ℕ}
    (henc : EncodesInterval s.labels flags) (hq : q[s.hole]? = some s.labels.length)
    (h : PhaseOneReady limits n s flags trace) :
    (twoPhasePolicy limits i).Plan ⟨s, .grow n⟩ q (cycleEvents s.labels.length trace)
      (finiteCycleTraceWeight s.labels.length trace) := by
  induction trace generalizing n s flags q with
  | nil => exact .nil _ _
  | cons e t ih =>
    obtain ⟨_, hlow, hbar, hn, hd, he, ht⟩ := h
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (henc.outgoingLow_isSome hlow)
    have hidx := (List.findIdx?_eq_some_iff_getElem.mp hj).choose
    have hpos : 0 < s.labels.length := by omega
    let pos := (s.hole, j)
    let p := s.labels.length
    let next := s.advance pos (finiteIntervalEvent p e)
    let nextFlags := idealStep flags (phaseOneOffset s flags) e
    let q' := Policy.replaceAt q s.hole p (finiteIntervalEvent p e)
    have he' : e = .grow ∨ 2 * e.loss + 1 < p := he.imp_right And.right
    have hstep := phaseOne_actual_step henc hj e he
    have hp := finiteCycle_config hq hidx he'
    change next.labels.length = nextCyclePerimeter p e ∧
      q'[next.hole]? = some next.labels.length at hp
    have henc' : EncodesInterval next.labels nextFlags := hstep.1
    have hnext : PhaseOneReady limits (n + 1) next nextFlags t := by
      simpa only [phaseOneAdvance, hj, Option.getD_some] using ht
    have hchoose : (twoPhasePolicy limits i).choose ⟨s, .grow n⟩ q = some pos :=
      phaseOne_choose_eq hj hbar hn hd
    refine .cons hchoose hq hidx (finiteCycle_event hpos he').1
      (finiteCycle_positive hpos he') ?_
    change (twoPhasePolicy limits i).Plan (TrialState.update limits ⟨s, .grow n⟩ pos
      (finiteIntervalEvent p e)) q' (cycleEvents (nextCyclePerimeter p e) t)
      (finiteCycleTraceWeight (nextCyclePerimeter p e) t)
    change (twoPhasePolicy limits i).Plan
      (if limits.target ≤ next.labels.countP Label.active
        then ⟨next.resetLayer, .search 0⟩ else ⟨next, .grow (n + 1)⟩) q'
      (cycleEvents (nextCyclePerimeter p e) t) (finiteCycleTraceWeight (nextCyclePerimeter p e) t)
    by_cases hhit : limits.target ≤ next.labels.countP Label.active
    · rw [ite_eq_left hhit]
      cases t with
      | nil => exact .nil _ _
      | cons a t =>
        have hn := hnext.1
        rw [henc'.active_count] at hhit
        omega
    · rw [ite_eq_right hhit, ← hp.1]
      exact ih henc' hp.2 hnext

end LemmaF
end PlanarMapsGrowthFragmentations
