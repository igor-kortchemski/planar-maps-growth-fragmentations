/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma13Martingale
public import PlanarMapsGrowthFragmentations.Proofs.Lemma13Orthogonality
public import Mathlib.Probability.Martingale.OptionalStopping

/-!
# Second moments of the stopped height martingale
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace Lemma13Geometry

private theorem abs_centeredHeightStep_le {A : PeelingAlgorithm} (hA : A.IsLayers)
    {b : ℝ} (hb : 2 ≤ b) {C : ℝ} (hC : 0 ≤ C)
    (hCd : ∀ m j : ℕ, 3 ≤ m → j ≤ m → |drift m j| ≤ C / m) (i : ℕ) (T : Triangulation) :
    |centeredHeightStep A b i T| ≤ 1 + C := by
  by_cases hT : T ∈ aboveCutoff A b i
  · have hm := large_of_aboveCutoff hb hT
    have hh := (root_height_counts (A := A) (T := T) (i := i) hA
      (List.length_pos_iff.mp (by omega))).1
    have hd := hCd _ _ hm (by omega : highCount (A.cycle T [] i) ≤ (A.cycle T [] i).length)
    rw [centeredHeightStep, indicator_of_mem hT, rootDrift, Function.comp_apply,
      rootCountPair]
    exact (abs_sub _ _).trans (add_le_add (abs_rootIncrement_le_one hA hm)
      (hd.trans (div_le_self hC (by exact_mod_cast (show 1 ≤ (A.cycle T [] i).length by omega)))))
  · rw [centeredHeightStep, indicator_of_notMem hT, abs_zero]
    linarith

/-- Each increment has a second moment of order cutoff to the power `-3/2`. -/
theorem integral_sq_centeredHeightStep_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : PeelingAlgorithm}, A.IsLayers → ∀ {p : ℕ}, 1 ≤ p →
      ∀ {b : ℝ}, 2 ≤ b → ∀ i : ℕ,
        (∫ T, centeredHeightStep A b i T ^ 2 ∂boltzmann p) ≤ C * b ^ (-(3 / 2) : ℝ) := by
  obtain ⟨C, hC, hCd⟩ := drift_secondMoment_bounds partitionFunction
  refine ⟨2 * C + 2 * C ^ 2, by positivity, ?_⟩
  intro A hA p hp b hb i
  let := boltzmannProbability p hp
  let S := aboveCutoff A b i
  have hS : MeasurableSet[rootFiltration hA i] S := measurableSet_aboveCutoff hA
  have hm := (rootFiltration hA).le _ _ hS
  have hlarge (T : Triangulation) (hT : T ∈ S) := large_of_aboveCutoff hb hT
  have hi := setIntegral_root_moments hA p i hS hlarge hp
  have hF (T : Triangulation) (hT : T ∈ S) :
      rootSecondMoment A i T ≤ C * b ^ (-(3 / 2) : ℝ) ∧
        rootDrift A i T ^ 2 ≤ C ^ 2 * b ^ (-(3 / 2) : ℝ) := by
    let m := (A.cycle T [] i).length
    have hm' : b ≤ (m : ℝ) := (hT i le_rfl).le
    have hb' : (0 : ℝ) < b := by linarith
    have hpos : (0 : ℝ) < m := hb'.trans_le hm'
    have hne : A.cycle T [] i ≠ [] := List.length_pos_iff.mp (by
      have := hlarge T hT; omega)
    have h := (root_height_counts hA hne).1
    have hd := hCd m _ (hlarge T hT)
      (show highCount (A.cycle T [] i) ≤ m by dsimp [m]; omega)
    constructor
    · exact hd.2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hb' hm' (by norm_num)) hC.le)
    · have hδ : |rootDrift A i T| ≤ C / b :=
        hd.1.trans (div_le_div_of_nonneg_left hC.le hb' hm')
      calc
        _ = |rootDrift A i T| ^ 2 := (sq_abs _).symm
        _ ≤ (C / b) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hδ _
        _ = C ^ 2 * b ^ (-(2 : ℝ)) := by
          rw [div_pow, div_eq_mul_inv, Real.rpow_neg hb'.le, Real.rpow_two]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (sq_nonneg _)
  have he : (fun T => centeredHeightStep A b i T ^ 2) =
      S.indicator (fun T => (rootIncrement A i T - rootDrift A i T) ^ 2) := by
    funext T
    by_cases hT : T ∈ S <;> simp [centeredHeightStep, S, hT]
  have hAE := ae_restrict_mem (μ := boltzmann p) hm
  have hmδ : IntegrableOn (fun T => rootIncrement A i T ^ 2) S (boltzmann p) := by
    apply Measure.integrableOn_of_bounded (measure_ne_top _ _)
      ((measurable_rootIncrement hA).pow_const 2).aestronglyMeasurable (M := 1)
    filter_upwards [hAE] with T ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, ← one_pow 2]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_rootIncrement_le_one hA (hlarge T ht)) _
  have hmD : IntegrableOn (fun T => rootDrift A i T ^ 2) S (boltzmann p) :=
    Measure.integrableOn_of_bounded (measure_ne_top _ _)
      ((measurable_rootDrift hA).pow_const 2).aestronglyMeasurable
      (hAE.mono fun T ht => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact (hF T ht).2)
  have hms : IntegrableOn (fun T => (rootIncrement A i T - rootDrift A i T) ^ 2)
      S (boltzmann p) := by
    apply Measure.integrableOn_of_bounded (measure_ne_top _ _)
      (((measurable_rootIncrement hA).sub
        (measurable_rootDrift hA)).pow_const 2).aestronglyMeasurable
      (M := (1 + C) ^ 2)
    filter_upwards [hAE] with T ht
    change ‖(rootIncrement A i T - rootDrift A i T) ^ 2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, ← indicator_of_mem ht
      (fun T => rootIncrement A i T - rootDrift A i T)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_centeredHeightStep_le hA hb hC.le
      (fun m j hm hj => (hCd m j hm hj).1) i T) _
  have hv : (∫ T in S, rootDrift A i T ^ 2 ∂boltzmann p) ≤ C ^ 2 * b ^ (-(3 / 2) : ℝ) := by
    apply (integral_mono_ae hmD (integrable_const _) (hAE.mono fun T ht => (hF T ht).2)).trans
    rw [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
    exact mul_le_of_le_one_left (by positivity)
      (by
        rw [← ENNReal.toReal_one]
        apply ENNReal.toReal_mono (by simp)
        rw [← measure_univ (μ := boltzmann p)]
        exact measure_mono (subset_univ S))
  have hs : (∫ T in S, rootSecondMoment A i T ∂boltzmann p) ≤ C * b ^ (-(3 / 2) : ℝ) := by
    have hFmeas : Measurable (rootSecondMoment A i) := by
      unfold rootSecondMoment
      apply Measurable.comp (measurable_of_countable _)
      exact (measurable_rootState hA i).fst.prodMk (measurable_rootState hA i).snd.fst
    have hsI : IntegrableOn (rootSecondMoment A i) S (boltzmann p) := by
      apply Measure.integrableOn_of_bounded (measure_ne_top _ _) hFmeas.aestronglyMeasurable
      filter_upwards [hAE] with T ht
      have hh : 0 ≤ rootSecondMoment A i T := by
        have hpositive : 1 ≤ (A.cycle T [] i).length := by have := hlarge T ht; omega
        exact add_nonneg
          (mul_nonneg (K1Weights.bNew_nonneg partitionFunction hpositive) (sq_nonneg _))
          (Finset.sum_nonneg fun k hk => mul_nonneg
            (K1Weights.bSplit_nonneg partitionFunction hpositive (Finset.mem_range.mp hk))
            (sq_nonneg _))
      rw [Real.norm_eq_abs, abs_of_nonneg hh]
      exact (hF T ht).1
    apply (integral_mono_ae hsI (integrable_const _) (hAE.mono fun T ht => (hF T ht).1)).trans
    rw [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
    exact mul_le_of_le_one_left (by positivity)
      (by
        rw [← ENNReal.toReal_one]
        apply ENNReal.toReal_mono (by simp)
        rw [← measure_univ (μ := boltzmann p)]
        exact measure_mono (subset_univ S))
  rw [he, integral_indicator hm]
  calc
    _ ≤ ∫ T in S, 2 * rootIncrement A i T ^ 2 + 2 * rootDrift A i T ^ 2 ∂boltzmann p := by
      apply integral_mono_ae hms ((hmδ.const_mul 2).add (hmD.const_mul 2))
      exact ae_of_all _ fun T => by
        change (rootIncrement A i T - rootDrift A i T) ^ 2 ≤
          2 * rootIncrement A i T ^ 2 + 2 * rootDrift A i T ^ 2
        nlinarith [sq_nonneg (rootIncrement A i T + rootDrift A i T)]
    _ ≤ _ := by
      rw [integral_add (hmδ.const_mul 2) (hmD.const_mul 2), integral_const_mul,
        integral_const_mul, hi.2, add_mul, mul_assoc, mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left hs (by norm_num))
        (mul_le_mul_of_nonneg_left hv (by norm_num))

private theorem abs_centeredHeight_le {A : PeelingAlgorithm} (hA : A.IsLayers)
    {b : ℝ} (hb : 2 ≤ b) {C : ℝ} (hC : 0 ≤ C)
    (hCd : ∀ m j : ℕ, 3 ≤ m → j ≤ m → |drift m j| ≤ C / m) (n : ℕ)
    (T : Triangulation) : |centeredHeight A b n T| ≤ n * (1 + C) := by
  unfold centeredHeight
  calc
    _ ≤ ∑ i ∈ Finset.range n, |centeredHeightStep A b i T| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range n, (1 + C) :=
      Finset.sum_le_sum fun i _ => abs_centeredHeightStep_le hA hb hC hCd i T
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- At a deterministic horizon the stopped height fluctuation has variance bounded by
the number of steps times the uniform increment second-moment bound. -/
theorem integral_sq_centeredHeight_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : PeelingAlgorithm}, A.IsLayers → ∀ {p : ℕ}, 1 ≤ p →
      ∀ {b : ℝ}, 2 ≤ b → ∀ N : ℕ,
        (∫ T, centeredHeight A b N T ^ 2 ∂boltzmann p) ≤ C * N * b ^ (-(3 / 2) : ℝ) := by
  obtain ⟨C, hC, hstep⟩ := integral_sq_centeredHeightStep_le
  obtain ⟨D, hD, hbound⟩ := drift_secondMoment_bounds partitionFunction
  refine ⟨C, hC, ?_⟩
  intro A hA p hp b hb N
  let := boltzmannProbability p hp
  have hzero : centeredHeight A b 0 = 0 := by ext T; simp [centeredHeight]
  have hM := martingale_centeredHeight hA p hp hb
  rw [integral_sq_martingale_eq_sum hM hzero
    (fun n => ⟨n * (1 + D), abs_centeredHeight_le hA hb hD.le
      (fun m j hm hj => (hbound m j hm hj).1) n⟩)]
  calc
    _ ≤ ∑ _i ∈ Finset.range N, C * b ^ (-(3 / 2) : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [centeredHeight, Finset.sum_range_succ, add_sub_cancel_left] using
        hstep hA hp hb i
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- Uniform probability bound on the stopped centered height over a finite horizon. -/
theorem measure_centeredHeight_max_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : PeelingAlgorithm}, A.IsLayers → ∀ {p : ℕ}, 1 ≤ p →
      ∀ {b : ℝ}, 2 ≤ b → ∀ (N : ℕ) {r : ℝ}, 0 < r →
        boltzmann p {T | ∃ i ≤ N, r ≤ |centeredHeight A b i T|} ≤
          ENNReal.ofReal ((1 + C * N * b ^ (-(3 / 2) : ℝ)) / r) := by
  obtain ⟨C, hC, hs⟩ := integral_sq_centeredHeight_le
  obtain ⟨D, hD, hd⟩ := drift_secondMoment_bounds partitionFunction
  refine ⟨C, hC, ?_⟩
  intro A hA p hp b hb N r hr
  let := boltzmannProbability p hp
  have hM := martingale_centeredHeight hA p hp hb
  have hsq : Integrable (fun T => centeredHeight A b N T ^ 2) (boltzmann p) := by
    apply Integrable.of_bound ((hM.stronglyMeasurable N).measurable.le
      ((rootFiltration hA).le N) |>.pow_const 2).aestronglyMeasurable ((N * (1 + D)) ^ 2)
    exact ae_of_all _ fun T => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_centeredHeight_le hA hb hD.le
        (fun m j hm hj => (hd m j hm hj).1) N T) _
  refine (measure_martingale_max_le hM N hr).trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right ?_ hr.le))
  calc
    _ ≤ ∫ T, 1 + centeredHeight A b N T ^ 2 ∂boltzmann p := by
      apply integral_mono (hM.integrable N).abs ((integrable_const _).add hsq)
      intro T
      change |centeredHeight A b N T| ≤ 1 + centeredHeight A b N T ^ 2
      rw [← sq_abs]
      nlinarith [sq_nonneg (|centeredHeight A b N T| - 1)]
    _ ≤ _ := by
      rw [integral_add (integrable_const (1 : ℝ)) hsq]
      simpa using add_le_add_left (hs hA hp hb N) 1

end Lemma13Geometry
end PlanarMapsGrowthFragmentations
