/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFPhaseTwoArc
public import PlanarMapsGrowthFragmentations.StageB.LemmaFCycleCylinders

/-!
# Executable phase-two prefixes ending at the first side mark
-/

@[expose] public section

open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open StatefulPeeling PeelingD2

/-- A ready search trace uses the actual finite-contour transitions and ends
on the first event for which the trial records a side. -/
def PhaseTwoReady (limits : TrialLimits) :
    ℕ → IntervalState → List OrientedJump → Prop
  | _, _, [] => False
  | n, s, e :: t =>
    (outgoingLowEdge s.labels).isSome ∧
      limits.barrier ≤ s.labels.length ∧ n < limits.searchSteps ∧ s.depth < limits.searchDepth ∧
      (e = .grow ∨ 2 * e.loss + 1 < s.labels.length) ∧
      let pos := (s.hole, (outgoingLowEdge s.labels).getD 0)
      let E := finiteIntervalEvent s.labels.length e
      if (activeSideIndex s pos limits.scale E).isSome then t = []
      else PhaseTwoReady limits (n + 1) (phaseOneAdvance s e) t

/-- A ready phase-two prefix has a strict continuing-cycle trace. -/
theorem PhaseTwoReady.cycle_trace {limits : TrialLimits} {n : ℕ} {s : IntervalState}
    {trace : List OrientedJump} (h : PhaseTwoReady limits n s trace) :
    FiniteCycleTrace s.labels.length trace := by
  induction trace generalizing n s with
  | nil => exact False.elim h
  | cons e t ih =>
    obtain ⟨hl, _, _, _, he, ht⟩ := h
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hl
    have hidx := (List.findIdx?_eq_some_iff_getElem.mp hj).choose
    have hpos : 0 < s.labels.length := by omega
    let pos := (s.hole, j)
    let p := s.labels.length
    have hn : s.labels.rotate j ≠ [] :=
      fun h => (List.rotate_eq_nil_iff.mp h ▸ hidx).not_ge (Nat.zero_le _)
    obtain ⟨a, l, hh⟩ := List.exists_cons_of_ne_nil hn
    have hp := finiteInterval_length (pos := pos) hh he
    have hlen : (phaseOneAdvance s e).labels.length = nextCyclePerimeter p e := by
      have hh' : (phaseOneAdvance s e).labels.length =
          (s.advance pos (finiteIntervalEvent p e)).labels.length := by
        simp [phaseOneAdvance, hj, pos, p]
      rw [hh']
      have hcast : ((s.advance pos (finiteIntervalEvent p e)).labels.length : ℤ) =
          (p : ℤ) + jumpIncrement e := hp
      exact_mod_cast hcast.trans (nextCyclePerimeter_cast he).symm
    refine ⟨hpos, he, ?_⟩
    dsimp only at ht
    split at ht
    · subst t
      have hh' : 0 < nextCyclePerimeter p e := by
        cases e with
        | grow => simp [nextCyclePerimeter]
        | left k | right k =>
          have he' := he.resolve_left (by simp)
          simp only [OrientedJump.loss] at he'
          simp only [nextCyclePerimeter, p]
          omega
      exact hh'
    · rw [← hlen]
      exact ih ht

/-- The actual two-phase policy executes every ready search prefix above a
configuration having the matching continuing perimeter. -/
theorem phaseTwo_ready_plan {limits : TrialLimits} {i n : ℕ} {s : IntervalState}
    {trace : List OrientedJump} {q : List ℕ}
    (hq : q[s.hole]? = some s.labels.length) (h : PhaseTwoReady limits n s trace) :
    (twoPhasePolicy limits i).Plan ⟨s, .search n⟩ q (cycleEvents s.labels.length trace)
      (finiteCycleTraceWeight s.labels.length trace) := by
  induction trace generalizing n s q with
  | nil => exact False.elim h
  | cons e t ih =>
    obtain ⟨hl, hbar, hn, hd, he, ht⟩ := h
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hl
    have hidx := (List.findIdx?_eq_some_iff_getElem.mp hj).choose
    have hpos : 0 < s.labels.length := by omega
    let pos := (s.hole, j)
    let p := s.labels.length
    let E := finiteIntervalEvent p e
    let s' := s.advance pos E
    let q' := Policy.replaceAt q s.hole p E
    have hp := finiteCycle_config hq hidx he
    change s'.labels.length = nextCyclePerimeter p e ∧ q'[s'.hole]? = some s'.labels.length at hp
    have hchoose : (twoPhasePolicy limits i).choose ⟨s, .search n⟩ q = some pos := by
      change (TrialState.mk s (.search n)).choose limits = _
      simp [TrialState.choose, hj, hbar, hn, hd, pos]
    refine .cons hchoose hq hidx (finiteCycle_event hpos he).1 (finiteCycle_positive hpos he) ?_
    change (twoPhasePolicy limits i).Plan (TrialState.update limits ⟨s, .search n⟩ pos E)
      q' (cycleEvents (nextCyclePerimeter p e) t)
      (finiteCycleTraceWeight (nextCyclePerimeter p e) t)
    simp only [TrialState.update]
    have hs' : phaseOneAdvance s e = s' := by simp [phaseOneAdvance, hj, s', pos, E, p]
    change (if (activeSideIndex s (s.hole, (outgoingLowEdge s.labels).getD 0)
      limits.scale E).isSome then t = [] else PhaseTwoReady limits (n + 1)
        (phaseOneAdvance s e) t) at ht
    rw [hj, Option.getD_some] at ht
    change (if (activeSideIndex s pos limits.scale E).isSome then _ else _) at ht
    cases hm : activeSideIndex s pos limits.scale E with
    | none =>
      rw [← hp.1]
      simp only [hm, Option.isSome_none, Bool.false_eq_true, ite_false, hs'] at ht
      exact ih hp.2 ht
    | some side =>
      simp only [hm, Option.isSome_some, ite_true] at ht
      subst t
      exact .nil _ _

/-- Ready search prefixes cannot properly extend one another. -/
theorem PhaseTwoReady.prefix_eq {limits : TrialLimits} {n : ℕ} {s : IntervalState}
    {u v : List OrientedJump} (hu : PhaseTwoReady limits n s u)
    (hv : PhaseTwoReady limits n s v) (h : u <+: v) : u = v := by
  induction u generalizing n s v with
  | nil => exact False.elim hu
  | cons a u ih =>
    cases v with
    | nil => exact False.elim hv
    | cons b v =>
      obtain ⟨w, hw⟩ := h
      have hc := List.cons.inj hw
      have he : a = b := hc.1
      subst b
      have hut := hu.2.2.2.2.2
      have hvt := hv.2.2.2.2.2
      dsimp only at hut hvt
      split at hut
      · rename_i hmark
        rw [ite_eq_left hmark] at hvt
        rw [hut, hvt]
      · rename_i hmark
        rw [ite_eq_right hmark] at hvt
        exact congrArg (List.cons a) (ih hut hvt ⟨w, hc.2⟩)

end LemmaF
end PlanarMapsGrowthFragmentations
