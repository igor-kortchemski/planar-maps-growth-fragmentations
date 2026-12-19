/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary18OccupationBlocks
public import PlanarMapsGrowthFragmentations.Proofs.Lemma17FirstConjunct
public import PlanarMapsGrowthFragmentations.Twigs.CellSystemModel
public import PlanarMapsGrowthFragmentations.Twigs.CellSystemIndependence

/-!
# Uniform expected stopped perimeter displacement on ranked careers

The marked career law gives the perimeter-only estimate without conditioning the
oriented height profile on a size rank.
-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations.Corollary18Node

open PeelingD2 Twigs Lemma17Node Lemma13Geometry

/-- Uniform nonnegative integral bounds for the marked chain transfer to the ranked
career of a map. -/
theorem lintegral_mapCareers_le (A : PeelingAlgorithm) (hA : A.IsLayers)
    {p : ℕ} (hp : 0 < p) (u : Ulam) {F : (ℕ → ℕ × ℕ) → ℝ≥0∞}
    (hF : Measurable F) {c : ℝ≥0∞}
    (hc : ∀ m, (∫⁻ w, F w ∂markedCareerLaw A m) ≤ c) :
    (∫⁻ T, F (mapCareers A T u) ∂boltzmann p) ≤ c := by
  let μ := markedSeedMeasure A
  let _ : IsProbabilityMeasure μ := (markedSeed_isDriving A hA).1
  let _ (m : ℕ) : IsProbabilityMeasure (markedCareerLaw A m) :=
    markedCareerLaw_isProbability A m
  let D := fun z : MarkedSeedSpace => z
  have hD : IsMarkedDriving D μ := (markedSeed_isDriving A hA).2
  let f := fun T => mapCareers A T u
  let g := fun z : MarkedSeedSpace => markedCell p z u
  have hf : AEMeasurable f (boltzmann p) :=
    (measurable_pi_apply u).comp_aemeasurable (aemeasurable_mapCareers A hA p)
  have hg : Measurable g := measurable_markedCell p u
  have hmap : (boltzmann p).map f = μ.map g := by
    ext C hC
    rw [Measure.map_apply_of_aemeasurable hf hC, Measure.map_apply hg hC]
    exact marked_twig_event_law A hA μ D hD p hp {w | w u ∈ C}
  rw [← lintegral_map' hF.aemeasurable hf, hmap]
  have hseed (v : Ulam) (m : ℕ) :
      μ.map (fun z : MarkedSeedSpace => z v m) = markedCareerLaw A m := by
    change μ.map ((fun z : ℕ → ℕ → ℕ × ℕ => z m) ∘ fun z => z v) = _
    dsimp only [μ]
    rw [← Measure.map_map (measurable_pi_apply _) (measurable_pi_apply _),
      markedSeedMeasure, Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  cases u with
  | nil => exact (hseed [] p).symm ▸ hc p
  | cons j v =>
    let P (m : ℕ) := {z : MarkedSeedSpace | rankedDaughter (markedCell p z v) j = m}
    have hP (m : ℕ) : MeasurableSet (P m) := measurableSet_eq_fun
      ((measurable_rankedDaughter j).comp (measurable_markedCell p v)) measurable_const
    have hdis : Pairwise (fun i j => Disjoint (P i) (P j)) :=
      fun i j h => disjoint_left.mpr fun _ hi hj => h (hi.symm.trans hj)
    have huniv : (⋃ m, P m) = univ := eq_univ_of_forall fun z => mem_iUnion.mpr ⟨_, rfl⟩
    have hmix : μ.map g = Measure.sum (fun m => μ (P m) • markedCareerLaw A m) := by
      ext C hC
      rw [Measure.map_apply hg hC, Measure.sum_apply _ hC]
      have hE : g ⁻¹' C = ⋃ m, P m ∩ g ⁻¹' C := by
        ext z
        simp only [mem_iUnion, mem_inter_iff]
        exact ⟨fun hz => ⟨_, rfl, hz⟩, fun ⟨_, _, hz⟩ => hz⟩
      rw [hE, measure_iUnion (fun i j hij => (hdis hij).mono inter_subset_left inter_subset_left)
        (fun m => (hP m).inter (hg hC))]
      apply tsum_congr
      intro m
      have h := daughter_career_mass hD p v j m MeasurableSet.univ hC
      simp only [mem_univ, true_and] at h
      change μ (P m ∩ g ⁻¹' C) = μ (P m) * μ {z | z (j :: v) m ∈ C} at h
      have hme : Measurable (fun z : MarkedSeedSpace => z (j :: v) m) :=
        (measurable_pi_apply m).comp (measurable_pi_apply (j :: v))
      have hseed' : μ {z | z (j :: v) m ∈ C} = markedCareerLaw A m C := by
        change μ ((fun z : MarkedSeedSpace => z (j :: v) m) ⁻¹' C) = _
        rw [← Measure.map_apply hme hC, hseed]
      rw [hseed'] at h
      exact h.trans (by simp [Measure.smul_apply, smul_eq_mul])
    rw [hmix, lintegral_sum_measure]
    calc
      _ = ∑' m, μ (P m) * ∫⁻ w, F w ∂markedCareerLaw A m := by
        simp only [lintegral_smul_measure, smul_eq_mul]
      _ ≤ ∑' m, μ (P m) * c := ENNReal.tsum_le_tsum fun m => mul_le_mul_right (hc m) _
      _ = c := by rw [ENNReal.tsum_mul_right, ← measure_iUnion hdis hP, huniv,
        measure_univ, one_mul]

theorem measurable_careerDisplacement (b : ℝ) (s l : ℕ) :
    Measurable (careerDisplacement b s l) := by
  have he (k : ℕ) : Measurable (fun Q : ℕ → ℕ => Q (stoppedIndex Q b k)) := by
    let W (w : Fin (k + 1) → ℕ) (n : ℕ) := if hn : n ≤ k then w ⟨n, by omega⟩ else 0
    have hf : Measurable (fun Q : ℕ → ℕ => fun n : Fin (k + 1) => Q n) :=
      Measurable.of_eval fun n => measurable_pi_apply n.val
    have hh : ∀ Q : ℕ → ℕ, stoppedIndex (W fun n => Q n) b k = stoppedIndex Q b k := by
      intro Q
      have hcap (P : ℕ → ℕ) (i : ℕ) : i < stoppedIndex P b k ↔ i < k ∧ ∀ j ≤ i, b < P j := by
        constructor
        · intro hi
          exact ⟨hi.trans_le (stoppedIndex_le_cap _ _ _),
            fun j hj => lt_perimeter_of_lt_stoppedIndex (hj.trans_lt hi)⟩
        · exact fun ⟨hi, hj⟩ => lt_stoppedIndex_of_before hi hj
      have hiff (i : ℕ) : i < stoppedIndex (W fun n => Q n) b k ↔
          i < stoppedIndex Q b k := by
        rw [hcap, hcap]
        exact and_congr_right (fun hi => forall_congr' fun j =>
          forall_congr' fun hj : j ≤ i => by simp [W, hj.trans hi.le])
      exact le_antisymm (le_of_not_gt fun h => (lt_irrefl _) ((hiff _).mp h))
        (le_of_not_gt fun h => (lt_irrefl _) ((hiff _).mpr h))
    have heq : (fun Q : ℕ → ℕ => Q (stoppedIndex Q b k)) =
        (fun w : Fin (k + 1) → ℕ => W w (stoppedIndex (W w) b k)) ∘
          (fun Q => fun n : Fin (k + 1) => Q n) := by
      funext Q
      simp only [Function.comp_apply, hh, W, dite_eq_left (stoppedIndex_le_cap Q b k)]
    rw [heq]
    exact (measurable_of_countable _).comp hf
  let e (k : ℕ) (Q : ℕ → ℕ) : ℝ := Q (stoppedIndex Q b k)
  have hm (k : ℕ) : Measurable (e k) := (measurable_of_countable _).comp (he k)
  exact measurable_blockMaximum (fun j => (hm (s + j)).sub (hm s)) l

/-- Lemma 13's block displacement estimate holds uniformly for all ranked twigs. -/
theorem lintegral_rankedCareerDisplacement_le :
    ∀ η : ℝ, 0 < η → ∃ D : ℝ, 0 ≤ D ∧ ∃ M : ℕ,
      ∀ {A : PeelingAlgorithm}, A.IsLayers → ∀ {p : ℕ}, 1 ≤ p → ∀ {b : ℝ}, 2 ≤ b →
        (M : ℝ) ≤ b → ∀ (u : Ulam) (s l : ℕ), 0 < l →
          (∫⁻ T, ENNReal.ofReal (careerDisplacement b s l
            (fun k => (A.cycle T u k).length)) ∂boltzmann p) ≤ ENNReal.ofReal (η * l + D) := by
  intro η hη
  obtain ⟨D, hD, M, ho⟩ := integral_perimeterDisplacement_le η hη
  refine ⟨D, hD, M, fun {A} hA {p} hp {b} hb hMb u s l hl => ?_⟩
  let F (w : ℕ → ℕ × ℕ) := ENNReal.ofReal (careerDisplacement b s l (fun k => (w k).1))
  have hF : Measurable F := ENNReal.measurable_ofReal.comp
    ((measurable_careerDisplacement b s l).comp
      (Measurable.of_eval fun k => (measurable_pi_apply k).fst))
  apply lintegral_mapCareers_le A hA hp u hF (F := F)
  intro m
  by_cases hm : m = 0
  · rw [markedCareerLaw, ite_eq_left hm, lintegral_dirac' _ hF]
    have he : F (fun _ => (0, 0)) = 0 := by
      simp [F, careerDisplacement, blockMaximum]
    rw [he]
    exact bot_le
  have hmapM : AEMeasurable (fun T => mapCareers A T []) (boltzmann m) :=
    (measurable_pi_apply []).comp_aemeasurable (aemeasurable_mapCareers A hA m)
  rw [markedCareerLaw, ite_eq_right hm, lintegral_map' hF.aemeasurable hmapM]
  have he : (fun T => F (mapCareers A T [])) =
      (fun T => ENNReal.ofReal (perimeterDisplacement A b s l T)) := by
    rfl
  rw [he]
  have hI := ho hA (Nat.one_le_iff_ne_zero.mpr hm) hb hMb s l hl
  have h := ofReal_integral_eq_lintegral_ofReal hI.1
    (ae_of_all _ (perimeterDisplacement_nonneg A b s l))
  rw [← h]
  exact ENNReal.ofReal_le_ofReal hI.2

end PlanarMapsGrowthFragmentations.Corollary18Node
