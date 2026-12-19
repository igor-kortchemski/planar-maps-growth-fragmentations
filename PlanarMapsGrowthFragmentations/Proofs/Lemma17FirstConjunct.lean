/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Twigs.CellSystemDrivingTree
public import PlanarMapsGrowthFragmentations.Twigs.CellSystemInjective

/-!
# Lemma 17: finite-dimensional laws of the marked left-twigs
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

open Twigs MartingaleNode PeelingD2

theorem fits_measurable (A : PeelingAlgorithm) (hA : A.IsLayers) {s : PeelTree}
    (hs : s.Positive) : MeasurableSet {T | s.Fits A T (0, T.boundary)} := by
  classical
  let f (T : Triangulation) : ℝ := if replay A T s s.peels = some [] then 1 else 0
  have hm : Measurable f := by
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.mono _ (A.filtration.le s.peels)
    apply stronglyMeasurable_history measurableSet_history A s.peels
    rintro T U ⟨_, h⟩
    exact congrArg (fun q => if q = some [] then (1 : ℝ) else 0) (replay_iso A s h)
  have he : {T | s.Fits A T (0, T.boundary)} = {T | f T = 1} := by
    ext T
    simp [f, fits_iff_replay_complete A hA T hs]
  rw [he]
  exact measurableSet_eq_fun hm measurable_const

/-- The complete marked career array has the law of the independent driving system. -/
theorem marked_twig_event_law (A : PeelingAlgorithm) (hA : A.IsLayers)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Ω → Ulam → ℕ → ℕ → ℕ × ℕ) (hD : IsMarkedDriving D μ)
    (p : ℕ) (hp : 1 ≤ p) (B : Set (Ulam → ℕ → ℕ × ℕ)) :
    boltzmann p {T | (fun u k => ((A.cycle T u k).length, A.daughterSize T u k)) ∈ B} =
      μ {ω | markedCell p (D ω) ∈ B} := by
  classical
  let := boltzmannProbability p hp
  let I := {s : PeelTree // s.Positive ∧ s.size = p ∧
    ∃ T : Triangulation, Ends A T ∧ s.Fits A T (0, T.boundary)}
  let E (i : I) := {T : Triangulation | i.val.Fits A T (0, T.boundary)}
  let S (i : I) := {ω : Ω | markedCell p (D ω) = i.val.careers}
  have hE (i : I) : NullMeasurableSet (E i) (boltzmann p) :=
    (fits_measurable A hA i.property.1).nullMeasurableSet
  have hS (i : I) : NullMeasurableSet (S i) μ := by
    obtain ⟨T, hT, hf⟩ := i.property.2.2
    exact driving_careers_nullMeasurableSet hD hf hT p i.property.2.1
  have hmass (i : I) : boltzmann p (E i) = μ (S i) := by
    obtain ⟨T, hT, hf⟩ := i.property.2.2
    exact (fits_probability A hA i.property.1 p hp i.property.2.1).trans
      (driving_careers_probability hD hf hT p i.property.2.1).symm
  have hEd : Pairwise (fun i j => AEDisjoint (boltzmann p) (E i) (E j)) := by
    intro i j hne
    exact (Set.disjoint_left.mpr fun _ hi hj =>
      hne (Subtype.ext (fits_unique hi hj))).aedisjoint
  have hSd : Pairwise (fun i j => AEDisjoint μ (S i) (S j)) := by
    intro i j hne
    apply Disjoint.aedisjoint
    apply Set.disjoint_left.mpr
    intro ω hi hj
    exact hne (Subtype.ext (PeelTree.careers_injective i.property.1 j.property.1
      (hi.symm.trans hj)))
  have hcoverE : ∀ᵐ T ∂boltzmann p, T ∈ ⋃ i, E i := by
    filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T ht
    let := ht.1
    have hEnd := ends_of_finite reachableRegions hA (T := T)
    obtain ⟨N, hN⟩ := hEnd
    obtain ⟨s, hs, hf⟩ := exists_positive_fits hN (recorded_boundary A T)
    have hsize : s.size = p := by
      rw [s.size_eq_of_fits hf, length_boundary, ht.2]
    exact mem_iUnion.mpr ⟨⟨s, hs, hsize, T, ⟨N, hN⟩, hf⟩, hf⟩
  have hcoverS : ∀ᵐ ω ∂μ, ω ∈ ⋃ i, S i := by
    apply (mem_ae_iff_prob_eq_one₀ (NullMeasurableSet.iUnion hS)).mpr
    rw [measure_iUnion₀ hSd hS, ← tsum_congr hmass, ← measure_iUnion₀ hEd hE]
    exact (mem_ae_iff_prob_eq_one₀ (NullMeasurableSet.iUnion hE)).mp hcoverE
  let J := {i : I // i.val.careers ∈ B}
  have he : {T | (fun u k => ((A.cycle T u k).length, A.daughterSize T u k)) ∈ B} =ᵐ[boltzmann p]
        ⋃ j : J, E j.val := by
    filter_upwards [hcoverE] with T hT
    obtain ⟨i, hi⟩ := mem_iUnion.mp hT
    apply propext
    constructor
    · intro hw
      have hf : i.val.Fits A T (0, T.boundary) := hi
      have heq := funext fun u => funext (careers_of_fits hf u)
      exact mem_iUnion.mpr ⟨⟨i, heq ▸ hw⟩, hi⟩
    · intro h
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      have hf : j.val.val.Fits A T (0, T.boundary) := hj
      have heq := funext fun u => funext (careers_of_fits hf u)
      exact heq.symm ▸ j.property
  have hs : {ω | markedCell p (D ω) ∈ B} =ᵐ[μ] ⋃ j : J, S j.val := by
    filter_upwards [hcoverS] with ω hω
    obtain ⟨i, hi⟩ := mem_iUnion.mp hω
    apply propext
    constructor
    · intro hw
      have hf : markedCell p (D ω) = i.val.careers := hi
      exact mem_iUnion.mpr ⟨⟨i, hf ▸ hw⟩, hi⟩
    · intro h
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      have hf : markedCell p (D ω) = j.val.val.careers := hj
      exact hf.symm ▸ j.property
  rw [measure_congr he, measure_congr hs,
    measure_iUnion₀ (fun (_ _ : J) h => hEd (fun e => h (Subtype.ext e))) (fun j => hE j.val),
    measure_iUnion₀ (fun (_ _ : J) h => hSd (fun e => h (Subtype.ext e))) (fun j => hS j.val)]
  exact tsum_congr fun j : J => hmass j.val

/-- The first assertion of Lemma 17. The marked careers of any finite family of left-twigs
have the law of the independent marked driving system. -/
theorem marked_twig_finite_dimensional_law (A : PeelingAlgorithm) (hA : A.IsLayers)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Ω → Ulam → ℕ → ℕ → ℕ × ℕ) (hD : IsMarkedDriving D μ)
    (p : ℕ) (hp : 1 ≤ p) (F : Finset Ulam) (n : ℕ) (w : Ulam → ℕ → ℕ × ℕ) :
    boltzmann p {T | ∀ u ∈ F, ∀ k ≤ n, ((A.cycle T u k).length, A.daughterSize T u k) = w u k} =
      μ {ω | ∀ u ∈ F, ∀ k ≤ n, markedCell p (D ω) u k = w u k} := by
  exact marked_twig_event_law A hA μ D hD p hp {z | ∀ u ∈ F, ∀ k ≤ n, z u k = w u k}

end Lemma17Node
end PlanarMapsGrowthFragmentations
