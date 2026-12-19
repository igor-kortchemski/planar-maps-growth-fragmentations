/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFPhaseTwoControl
public import PlanarMapsGrowthFragmentations.StageB.LemmaFPhaseOneTransfer

/-!
# Positive mass on actual marked search histories
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open StatefulPeeling

/-- The projectable search prefixes stop exactly at the first side mark and
have endpoints in the range of the finite Boltzmann weight transfer. -/
def phaseTwoLeaves (limits : TrialLimits) (s : IntervalState) (N : ℕ) :
    Set (List OrientedJump) :=
  {u | PhaseTwoReady limits 0 s u ∧ u.length ≤ N ∧
    (endCyclePerimeter s.labels.length u : ℝ) ≤ 2 * s.labels.length}

/-- The ideal marked event lies almost surely over the ready search prefixes. -/
theorem phaseTwo_prefix_event_le {limits : TrialLimits} {s : IntervalState}
    {flags : List Bool} {N : ℕ} (hs : 1 ≤ limits.scale)
    (hp : 8 * limits.scale ^ 2 ≤ s.labels.length)
    (hb : limits.barrier + limits.scale ^ 2 ≤ s.labels.length)
    (henc : EncodesInterval s.labels flags) (hlow : false ∈ flags)
    (ha : 8 * limits.scale ^ 2 ≤ s.labels.countP Label.active)
    (hd : 4 * limits.scale ^ 2 * s.depth + s.labels.count .high + N ≤
      4 * limits.scale ^ 2 * limits.searchDepth)
    (ht : N ≤ limits.searchSteps) :
    (idealTraceLaw N).toMeasure {t | MarkedControlled limits.scale
        (phaseTwoOrientation s limits.scale) [] 0 t} ≤
      (idealTraceLaw N).toMeasure {t | ∃ u ∈ phaseTwoLeaves limits s N, u <+: t} := by
  let S := {t | MarkedControlled limits.scale (phaseTwoOrientation s limits.scale) [] 0 t}
  let G := {t | ∃ u ∈ phaseTwoLeaves limits s N, u <+: t}
  let B := {t : List OrientedJump | t.length ≠ N}
  have hsub : S ⊆ G ∪ B := by
    intro t ht₀
    by_cases hlen : t.length = N
    · obtain ⟨u, hpre, hr, hend⟩ := phaseTwo_controlled_has_prefix hs hp hb henc hlow ha
        (hlen.symm ▸ hd) (hlen.symm ▸ ht) ht₀
      exact Or.inl ⟨u, ⟨hr, hpre.length_le.trans hlen.le, hend⟩, hpre⟩
    · exact Or.inr hlen
  refine (measure_mono hsub).trans ?_
  simpa only [B, idealTraceLaw_wrong_length, add_zero] using
    (measure_union_le (μ := (idealTraceLaw N).toMeasure) G B)

/-- A finite search history with a large active arc has a uniform mass of
executable prefixes ending at the first marked side. -/
theorem boltzmann_phaseTwo_transfer :
    ∃ a ε : ℝ, 0 < a ∧ 0 < ε ∧
      ∀ (limits : TrialLimits) (i : ℕ) (T : Triangulation) [Finite T.Dart]
        {n : ℕ} {s : IntervalState} {flags : List Bool},
        let P := twoPhasePolicy limits i
        let N := ⌈a * (limits.scale : ℝ) ^ 3⌉₊
        (P.run T n).2 = ⟨s, .search 0⟩ →
        ((P.run T n).1.holes.map List.length)[s.hole]? = some s.labels.length →
        1 ≤ limits.scale → 8 * limits.scale ^ 2 ≤ s.labels.length →
        limits.barrier + limits.scale ^ 2 ≤ s.labels.length →
        EncodesInterval s.labels flags → false ∈ flags →
        8 * limits.scale ^ 2 ≤ s.labels.countP Label.active →
        4 * limits.scale ^ 2 * s.depth + s.labels.count .high + N ≤
          4 * limits.scale ^ 2 * limits.searchDepth →
        N ≤ limits.searchSteps →
        (∀ j < n, (P.selected (P.run T j).1 (P.run T j).2).isSome) →
        boltzmann T.perimeter {U | P.SameHistory T U n} ≠ 0 →
        (boltzmann T.perimeter {U | P.SameHistory T U n}) * ENNReal.ofReal ε ≤
          boltzmann T.perimeter (cycleCylinderUnion P T n s.labels.length
            (phaseTwoLeaves limits s N)) := by
  obtain ⟨a, δ, ha, hδ, hsuccess⟩ := idealTraceLaw_phaseTwo_from_finite
  obtain ⟨c, hc, htransfer⟩ := boltzmann_cycleCylinderUnion_lower (A := 2) (by norm_num)
  refine ⟨a, c * δ, ha, mul_pos hc hδ, ?_⟩
  intro limits i T _ n s flags P N hstate hper hs hp hb henc hlow hactive hd ht hsteps hS
  have hm := Nat.one_le_pow 2 _ hs
  have hpos : 1 ≤ s.labels.length := by omega
  let W := phaseTwoLeaves limits s N
  have hw (u : List OrientedJump) (hu : u ∈ W) :
      u.length ≤ N ∧ FiniteCycleTrace s.labels.length u ∧
      1 ≤ endCyclePerimeter s.labels.length u ∧
      (endCyclePerimeter s.labels.length u : ℝ) ≤ 2 * s.labels.length ∧
      P.Plan (P.run T n).2 ((P.run T n).1.holes.map List.length)
        (cycleEvents s.labels.length u) (finiteCycleTraceWeight s.labels.length u) := by
    obtain ⟨hr, hlen, hend⟩ := hu
    have hc' := hr.cycle_trace
    have hpos' (p : ℕ) (v : List OrientedJump) (hv : FiniteCycleTrace p v) :
        0 < endCyclePerimeter p v := by
      induction v generalizing p with
      | nil => exact hv
      | cons a v ih => exact ih _ hv.2.2
    exact ⟨hlen, hc', hpos' _ _ hc', hend, hstate.symm ▸ phaseTwo_ready_plan hper hr⟩
  have hμ := hsuccess hs hp (phaseTwoOrientation s limits.scale)
  have hμ' := hμ.trans (phaseTwo_prefix_event_le hs hp hb henc hlow hactive hd ht)
  rw [ENNReal.ofReal_mul hc.le, ← mul_assoc]
  refine (show _ ≤ boltzmann T.perimeter {U | P.SameHistory T U n} * ENNReal.ofReal c *
      (idealTraceLaw N).toMeasure {t | ∃ u ∈ W, u <+: t} by gcongr).trans ?_
  exact htransfer P T W hpos hsteps hS hw
    (fun _ hu _ hv hpre => PhaseTwoReady.prefix_eq hu.1 hv.1 hpre)

end LemmaF
end PlanarMapsGrowthFragmentations
