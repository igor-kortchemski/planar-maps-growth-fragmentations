/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFCycleCylinders

/-!
# Composing conditional estimates over stopped history cylinders
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open StatefulPeeling PeelingD2

/-- A nonzero observed cylinder has a finite representative and agrees with
its longer history class. -/
theorem exists_cycleCylinder_reference {σ : Type*} (P : Policy σ)
    (T : Triangulation) [Finite T.Dart] {n : ℕ} {es : List Event}
    (hsteps : ∀ j < n, (P.selected (P.run T j).1 (P.run T j).2).isSome)
    (hC : boltzmann T.perimeter {U | P.SameHistory T U n ∧ P.observes U n es} ≠ 0) :
    ∃ U : Triangulation, Finite U.Dart ∧ U.perimeter = T.perimeter ∧
      P.SameHistory T U n ∧ P.observes U n es ∧
      (∀ j < n + es.length, (P.selected (P.run U j).1 (P.run U j).2).isSome) ∧
      {V | P.SameHistory T V n ∧ P.observes V n es} =
        {V | P.SameHistory U V (n + es.length)} := by
  obtain ⟨U, hU, hfin, hp⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hC
    (ae_mono Measure.restrict_le_self (BoltzmannProbability.ae_finite_perimeter T.perimeter))
  let := hfin
  have hUs (j : ℕ) (hj : j < n + es.length) :
      (P.selected (P.run U j).1 (P.run U j).2).isSome := by
    by_cases hj' : j < n
    · rw [P.sameHistory_selected hsteps hU.1 j hj'.le]
      exact hsteps j hj'
    · exact P.observes_steps hU.2 (by omega) hj
  refine ⟨U, hfin, hp, hU.1, hU.2, hUs, ?_⟩
  ext V
  change (P.SameHistory T V n ∧ P.observes V n es) ↔ P.SameHistory U V (n + es.length)
  rw [P.sameHistory_append_observes (fun j hj => hUs j (by omega)) hU.2]
  refine and_congr_left fun _ => ?_
  constructor <;> intro hh j hj
  · exact same_trans (valid_of_reachable (P.run_reachable U j))
      (same_symm (valid_of_reachable (P.run_reachable T j))
        (valid_of_reachable (P.run_reachable U j)) (hU.1 j hj)) (hh j hj)
  · exact same_trans (valid_of_reachable (P.run_reachable T j)) (hU.1 j hj) (hh j hj)

/-- If every leaf of a prefix-free cylinder union has the same lower conditional
mass for a target event, the lower bound holds on the whole union. -/
theorem cycleCylinderUnion_inter_lower {σ : Type*} (P : Policy σ)
    (T : Triangulation) [Finite T.Dart] {n p : ℕ} {W : Set (List OrientedJump)}
    (hsteps : ∀ j < n, (P.selected (P.run T j).1 (P.run T j).2).isSome)
    (hcycle : ∀ u ∈ W, FiniteCycleTrace p u)
    (hfree : ∀ u ∈ W, ∀ v ∈ W, u <+: v → u = v)
    {G : Set Triangulation} (hG : NullMeasurableSet G (boltzmann T.perimeter))
    {δ : ℝ≥0∞}
    (hlocal : ∀ u ∈ W,
      let C := {U | P.SameHistory T U n ∧ P.observes U n (cycleEvents p u)}
      boltzmann T.perimeter C * δ ≤ boltzmann T.perimeter (C ∩ G)) :
    boltzmann T.perimeter (cycleCylinderUnion P T n p W) * δ ≤
      boltzmann T.perimeter (cycleCylinderUnion P T n p W ∩ G) := by
  let C (u : W) := {U | P.SameHistory T U n ∧ P.observes U n (cycleEvents p u.1)}
  have hC (u : W) : NullMeasurableSet (C u) (boltzmann T.perimeter) :=
    P.nullMeasurableSet_observes hsteps _
  have hdis : Pairwise (fun a b : W => Disjoint (C a) (C b)) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro U ha hb
    rcases P.observes_prefix_comparable ha.2 hb.2 with he | he
    · exact hab (Subtype.ext (hfree _ a.2 _ b.2 (cycleEvents_prefix_reflect
        (hcycle _ a.2) (hcycle _ b.2) he)))
    · exact hab (Subtype.ext (hfree _ b.2 _ a.2 (cycleEvents_prefix_reflect
        (hcycle _ b.2) (hcycle _ a.2) he)).symm)
  have heq : cycleCylinderUnion P T n p W = ⋃ u : W, C u := by
    ext U
    simp only [cycleCylinderUnion, mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨hs, u, hu, ho⟩ => ⟨⟨u, hu⟩, hs, ho⟩,
      fun ⟨u, hs, ho⟩ => ⟨hs, u.1, u.2, ho⟩⟩
  have hdisG : Pairwise (fun a b : W => Disjoint (C a ∩ G) (C b ∩ G)) := by
    intro a b hab
    exact (hdis hab).mono Set.inter_subset_left Set.inter_subset_left
  rw [heq, iUnion_inter, measure_iUnion₀ (fun _ _ h => (hdis h).aedisjoint) hC,
    measure_iUnion₀ (fun _ _ h => (hdisG h).aedisjoint) (fun u => (hC u).inter hG),
    ← ENNReal.tsum_mul_right]
  exact ENNReal.tsum_le_tsum (fun u => hlocal u.1 u.2)

end LemmaF
end PlanarMapsGrowthFragmentations
