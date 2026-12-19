/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFPhaseOneMass
public import PlanarMapsGrowthFragmentations.StageB.LemmaFCycleCylinders

/-!
# Transferring stopped phase-one success to the actual peeling histories
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open StatefulPeeling PeelingD2

/-- The guard on each ready phase-one step ensures the strict finite-cycle law. -/
theorem PhaseOneReady.cycle_trace {limits : TrialLimits} {n : ℕ} {s : IntervalState}
    {flags : List Bool} {u : List OrientedJump}
    (h : PhaseOneReady limits n s flags u) (hp : 0 < s.labels.length)
    (henc : EncodesInterval s.labels flags) : FiniteCycleTrace s.labels.length u := by
  induction u generalizing n s flags with
  | nil => exact hp
  | cons e t ih =>
    obtain ⟨_, hlo, _, _, _, hm, ht⟩ := h
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (henc.outgoingLow_isSome hlo)
    have hstep := phaseOne_actual_step henc hj e hm
    have hs' : phaseOneAdvance s e =
      s.advance (s.hole, j) (finiteIntervalEvent s.labels.length e) := by
      simp [phaseOneAdvance, hj]
    rw [← hs'] at hstep
    have he := hm.imp_right And.right
    have hc := (hstep.2.2.trans (nextCyclePerimeter_cast he).symm)
    have hlen : (phaseOneAdvance s e).labels.length = nextCyclePerimeter s.labels.length e := by
      exact_mod_cast hc
    have hp' : 0 < (phaseOneAdvance s e).labels.length := by
      have hr := List.countP_le_length (l := (phaseOneAdvance s e).labels) (p := Label.active)
      rw [hstep.1.active_count] at hr
      exact (List.length_pos_iff.mpr (idealStep_nonempty _ _ _)).trans_le hr
    refine ⟨hp, he, ?_⟩
    rw [← hlen]
    exact ih ht hp' hstep.1

/-- Two ready phase-one prefixes cannot properly extend one another. -/
theorem PhaseOneReady.prefix_eq {limits : TrialLimits} {n : ℕ} {s : IntervalState}
    {flags : List Bool} {u v : List OrientedJump}
    (hu : PhaseOneReady limits n s flags u) (hv : PhaseOneReady limits n s flags v)
    (h : u <+: v) : u = v := by
  induction u generalizing v n s flags with
  | nil =>
    cases v with
    | nil => rfl
    | cons e t => exact False.elim ((Nat.not_lt_of_ge hu) hv.1)
  | cons e u ih =>
    obtain ⟨w, hw⟩ := h
    cases v with
    | nil => simp at hw
    | cons f v =>
      have hcons := List.cons.inj hw
      have heq : e = f := hcons.1
      subst f
      exact congrArg (List.cons e) (ih hu.2.2.2.2.2.2 hv.2.2.2.2.2.2 ⟨w, hcons.2⟩)

private theorem controlled_prefix_end {p : ℕ} {base x M : ℝ} {u t : List OrientedJump}
    (hp : (p : ℝ) = base + x) (hcycle : FiniteCycleTrace p u) (hpre : u <+: t)
    (hcontrolled : BackgroundControlled (fun e => (jumpIncrement e : ℝ)) (fun _ => False) M x t) :
    |(endCyclePerimeter p u : ℝ) - base| < M := by
  induction u generalizing p t x with
  | nil =>
    have h : |x| < M := by cases t with | nil => exact hcontrolled | cons a t => exact hcontrolled.1
    have he : (p : ℝ) - base = x := by linarith
    change |(p : ℝ) - base| < M
    rwa [he]
  | cons e u ih =>
    obtain ⟨w, rfl⟩ := hpre
    obtain ⟨_, he, hrest⟩ := hcycle
    have hnext : (nextCyclePerimeter p e : ℝ) = base + (x + (jumpIncrement e : ℝ)) := by
      have hh : (nextCyclePerimeter p e : ℝ) = p + (jumpIncrement e : ℝ) := by
        exact_mod_cast nextCyclePerimeter_cast he
      rw [hh, hp, add_assoc]
    exact ih hnext hrest ⟨w, rfl⟩ hcontrolled.2.2

/-- The phase-one leaf set uses the guards of the actual trial and retains the
endpoint range needed for the finite Boltzmann change of weights. -/
def phaseOneLeaves (limits : TrialLimits) (s : IntervalState) (N : ℕ) (M : ℝ) :
    Set (List OrientedJump) :=
  {u | PhaseOneReady limits 0 s [false] u ∧ u.length ≤ N ∧
    (endCyclePerimeter s.labels.length u : ℝ) ≤ 2 * s.labels.length ∧
    (s.labels.length : ℝ) - M < endCyclePerimeter s.labels.length u}

/-- A controlled good trace has a ready phase-one prefix in the endpoint range
for the finite-cycle transfer. -/
theorem phaseOneGood_has_leaf {limits : TrialLimits} {s : IntervalState}
    {N J : ℕ} {M : ℝ} (hM : 0 < M)
    (henc : EncodesInterval s.labels [false])
    (hlarge : (limits.target : ℝ) + 5 * M + 1 < s.labels.length)
    (hbar : (limits.barrier : ℝ) ≤ s.labels.length - M)
    (hsteps : N ≤ limits.growthSteps) (hdepth : s.depth + J ≤ limits.growthDepth)
    {t : List OrientedJump} (ht : t ∈ phaseOneGood limits.target N J M s) :
    ∃ u ∈ phaseOneLeaves limits s N M, u <+: t := by
  obtain ⟨hlen, hhit, hlayers, hctrl⟩ := ht
  let u := phaseOneRule.usedTrace limits.target s [false] t
  have hpre : u <+: t := phaseOneRule.usedTrace_prefix _ _ _ _
  have hul : u.length ≤ N := hlen ▸ hpre.length_le
  have hbudget : (s.depth : ℝ) + phaseOneRule.cost limits.target idealLayerReward s [false] t <
      limits.growthDepth := by
    have hdepth' : (s.depth : ℝ) + J ≤ limits.growthDepth := by exact_mod_cast hdepth
    linarith
  have hready : PhaseOneReady limits 0 s [false] u :=
    phaseOne_ready_of_controlled henc (by simp) hlarge hbar (add_zero _).symm
      hctrl hhit (by simpa only [zero_add] using hul.trans hsteps) hbudget
  have hp : 0 < s.labels.length := by
    exact_mod_cast (show (0 : ℝ) < s.labels.length by
      linarith [show (0 : ℝ) ≤ limits.target by positivity])
  have hend := controlled_prefix_end (add_zero (s.labels.length : ℝ)).symm
    (hready.cycle_trace hp henc) hpre hctrl
  exact ⟨u, ⟨hready, hul, by linarith [(abs_lt.mp hend).2], by linarith [(abs_lt.mp hend).1]⟩, hpre⟩

/-- Transfer a lower bound for the independent controlled phase-one event to the
concrete two-phase policy above a finite reference history. -/
theorem boltzmann_phaseOne_transfer :
    ∃ c : ℝ, 0 < c ∧
      ∀ (limits : TrialLimits) (i : ℕ) (T : Triangulation) [Finite T.Dart]
        {n N J : ℕ} {M : ℝ} {s : IntervalState},
        let P := twoPhasePolicy limits i
        (P.run T n).2 = ⟨s, .grow 0⟩ →
        ((P.run T n).1.holes.map List.length)[s.hole]? = some s.labels.length →
        EncodesInterval s.labels [false] →
        0 < M → (limits.target : ℝ) + 5 * M + 1 < s.labels.length →
        (limits.barrier : ℝ) ≤ s.labels.length - M →
        N ≤ limits.growthSteps → s.depth + J ≤ limits.growthDepth →
        (∀ j < n, (P.selected (P.run T j).1 (P.run T j).2).isSome) →
        boltzmann T.perimeter {U | P.SameHistory T U n} ≠ 0 →
        (boltzmann T.perimeter {U | P.SameHistory T U n}) * ENNReal.ofReal c *
          (idealTraceLaw N).toMeasure (phaseOneGood limits.target N J M s) ≤
          boltzmann T.perimeter (cycleCylinderUnion P T n s.labels.length
            (phaseOneLeaves limits s N M)) := by
  obtain ⟨c, hc, htransfer⟩ := boltzmann_cycleCylinderUnion_lower (A := 2) (by norm_num)
  refine ⟨c, hc, ?_⟩
  intro limits i T _ n N J M s P hstate hper henc hM hlarge hbar hn hd hsteps hS
  have hp : 1 ≤ s.labels.length := by
    have hp' : (0 : ℝ) < s.labels.length := by
      linarith [show (0 : ℝ) ≤ limits.target by positivity]
    exact Nat.one_le_of_lt (by exact_mod_cast hp')
  let W := phaseOneLeaves limits s N M
  have hw (u : List OrientedJump) (hu : u ∈ W) :
      u.length ≤ N ∧ FiniteCycleTrace s.labels.length u ∧
      1 ≤ endCyclePerimeter s.labels.length u ∧
      (endCyclePerimeter s.labels.length u : ℝ) ≤ 2 * s.labels.length ∧
      P.Plan (P.run T n).2 ((P.run T n).1.holes.map List.length)
        (cycleEvents s.labels.length u) (finiteCycleTraceWeight s.labels.length u) := by
    obtain ⟨hr, hlen, hend, _⟩ := hu
    have hcycle := hr.cycle_trace hp henc
    have hpos : 0 < endCyclePerimeter s.labels.length u := by
      have hh (p : ℕ) (u : List OrientedJump) (h : FiniteCycleTrace p u) :
          0 < endCyclePerimeter p u := by
        induction u generalizing p with
        | nil => exact h
        | cons a u ih => exact ih _ h.2.2
      exact hh _ _ hcycle
    exact ⟨hlen, hcycle, hpos, hend, hstate.symm ▸ phaseOne_ready_plan henc hper hr⟩
  have hmono : phaseOneGood limits.target N J M s ⊆ {t | ∃ u ∈ W, u <+: t} :=
    fun _ ht => phaseOneGood_has_leaf hM henc hlarge hbar hn hd ht
  refine (show _ ≤ boltzmann T.perimeter {U | P.SameHistory T U n} * ENNReal.ofReal c *
      (idealTraceLaw N).toMeasure {t | ∃ u ∈ W, u <+: t} by
    gcongr).trans ?_
  exact htransfer P T W hp hsteps hS hw
    (fun _ hu _ hv hpre => PhaseOneReady.prefix_eq hu.1 hv.1 hpre)

end LemmaF
end PlanarMapsGrowthFragmentations
