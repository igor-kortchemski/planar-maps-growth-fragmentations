/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma17FirstConjunct
public import PlanarMapsGrowthFragmentations.Limit.TwigLimitSelected
public import PlanarMapsGrowthFragmentations.Limit.TwigLimitPoisson

/-!
# Uniform bounds on marked careers selected in a Boltzmann map
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.Corollary19Node

open Lemma17Node D61

/-- Any event with a uniform bound for the marked chain at every initial
perimeter has the same bound on a ranked twig of the Boltzmann map. -/
theorem measure_mapCareer_le (A : PeelingAlgorithm) (hA : A.IsLayers)
    {p : ℕ} (hp : 0 < p) (u : Ulam) {C : Set (ℕ → ℕ × ℕ)} (hC : MeasurableSet C)
    (b : ℝ≥0∞) (hb : ∀ m, markedCareerLaw A m C ≤ b) :
    boltzmann p {T | mapCareers A T u ∈ C} ≤ b := by
  let μ := markedSeedMeasure A
  let _ : IsProbabilityMeasure μ := (markedSeed_isDriving A hA).1
  let _ (m : ℕ) : IsProbabilityMeasure (markedCareerLaw A m) :=
    markedCareerLaw_isProbability A m
  have hD := (markedSeed_isDriving A hA).2
  have hseed (v : Ulam) (m : ℕ) :
      μ {z | z v m ∈ C} = markedCareerLaw A m C := by
    let f : MarkedSeedSpace → (ℕ → ℕ × ℕ) :=
      (fun a : ℕ → ℕ → ℕ × ℕ => a m) ∘ fun z => z v
    have hf : Measurable f := (measurable_pi_apply m).comp (measurable_pi_apply v)
    change μ (f ⁻¹' C) = _
    rw [← Measure.map_apply hf hC]
    dsimp only [f, μ]
    rw [← Measure.map_map (measurable_pi_apply _) (measurable_pi_apply _),
      markedSeedMeasure, Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  have hlaw : boltzmann p {T | mapCareers A T u ∈ C} =
      μ {z | markedCell p z u ∈ C} :=
    marked_twig_event_law A hA μ id hD p hp {w | w u ∈ C}
  rw [hlaw]
  cases u with
  | nil => exact (hseed [] p).le.trans (hb p)
  | cons j v =>
    let P (m : ℕ) := {z : MarkedSeedSpace | rankedDaughter (markedCell p z v) j = m}
    let E := {z : MarkedSeedSpace | markedCell p z (j :: v) ∈ C}
    change μ E ≤ b
    have hP (m : ℕ) : MeasurableSet (P m) := measurableSet_eq_fun
      ((measurable_rankedDaughter j).comp (measurable_markedCell p v)) measurable_const
    have hdis : Pairwise (fun i j => Disjoint (P i) (P j)) :=
      fun i j h => Set.disjoint_left.mpr fun _ hi hj => h (hi.symm.trans hj)
    have huniv : (⋃ m, P m) = univ := eq_univ_of_forall fun z => mem_iUnion.mpr ⟨_, rfl⟩
    have hE : E = ⋃ m, P m ∩ E := by
      ext z
      simp only [mem_iUnion, mem_inter_iff]
      exact ⟨fun hz => ⟨_, rfl, hz⟩, fun ⟨_, _, hz⟩ => hz⟩
    calc
      μ E = μ (⋃ m, P m ∩ E) := congrArg μ hE
      _ ≤ ∑' m, μ (P m ∩ E) := measure_iUnion_le _
      _ ≤ ∑' m, μ (P m) * b := by
        apply ENNReal.tsum_le_tsum
        intro m
        have h := daughter_career_mass hD p v j m MeasurableSet.univ hC
        simp only [mem_univ, true_and, id_eq] at h
        change μ (P m ∩ E) = μ (P m) * μ {z | z (j :: v) m ∈ C} at h
        rw [h, hseed]
        exact mul_le_mul_right (hb m) _
      _ = b := by rw [ENNReal.tsum_mul_right, ← measure_iUnion hdis hP, huniv,
        measure_univ, one_mul]

/-- Every ranked marked career of a Boltzmann map has legal transitions almost surely. -/
theorem ae_legal_mapCareer (A : PeelingAlgorithm) (hA : A.IsLayers)
    {p : ℕ} (hp : 0 < p) (u : Ulam) :
    ∀ᵐ T ∂boltzmann p, ∀ k, LegalMark (mapCareers A T u k).1
      (mapCareers A T u (k + 1)).1 (mapCareers A T u k).2 := by
  rw [ae_iff]
  apply le_antisymm _ bot_le
  apply measure_mapCareer_le A hA hp u (C := {w | ¬ ∀ k,
    LegalMark (w k).1 (w (k + 1)).1 (w k).2})
  · rw [show {w : ℕ → ℕ × ℕ | ¬ ∀ k, LegalMark (w k).1 (w (k + 1)).1 (w k).2} =
      (⋂ k : ℕ, {w | LegalMark (w k).1 (w (k + 1)).1 (w k).2})ᶜ by ext w; simp]
    apply (MeasurableSet.iInter fun k : ℕ => ?_).compl
    exact (((measurable_pi_apply (k + 1)).prodMk (measurable_pi_apply k)) :
      Measurable (fun z : ℕ → ℕ × ℕ => (z (k + 1), z k)))
        (MeasurableSet.of_discrete (s := {z : (ℕ × ℕ) × (ℕ × ℕ) |
          LegalMark z.2.1 z.1.1 z.2.2}))
  · intro m
    exact (ae_iff.mp (markedCareerLaw_ae_legal A hA m)).le

/-- The probability of a low perimeter followed by a high perimeter on any
labelled map career obeys the uniform cubic bound. -/
theorem measure_mapCareer_excursion_le (A : PeelingAlgorithm) (hA : A.IsLayers)
    {p : ℕ} (hp : 0 < p) (u : Ulam) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) :
    boltzmann p {T | (fun k => (mapCareers A T u k).1) ∈
      lowThenHigh ⌊ε * (p : ℝ)⌋₊ (δ * p)} ≤ ENNReal.ofReal (18 * (ε / δ) ^ 3) := by
  let P (w : ℕ → ℕ × ℕ) (k : ℕ) := (w k).1
  let S := lowThenHigh ⌊ε * (p : ℝ)⌋₊ (δ * p)
  have hS := measurableSet_lowThenHigh ⌊ε * (p : ℝ)⌋₊ (δ * p)
  have hP : Measurable P := Measurable.of_eval fun k => (measurable_pi_apply k).fst
  apply measure_mapCareer_le A hA hp u (hP hS)
  intro m
  let _ := markedCareerLaw_isProbability A m
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hfst : MeasurePreserving Prod.fst (poissonCareerLaw A m) (markedCareerLaw A m) :=
    measurePreserving_fst
  rw [← hfst.measure_preimage (hP hS).nullMeasurableSet]
  exact poissonCareer_discrete_excursion_le A hA m p hp hε hδ

end PlanarMapsGrowthFragmentations.Corollary19Node
