/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Weights.StepMoments
public import PlanarMapsGrowthFragmentations.Limit.ExponentsDrift
public import PlanarMapsGrowthFragmentations.Statements.Discrete

/-!
# Quadratic tests and their limits for Lemma 10
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations.Lemma10Proof

open Filter MeasureTheory Set Topology Asymptotics intervalIntegral
open K1Weights

private lemma abs_log_ratio {x : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) 2) :
    |Real.log x| ≤ 2 * |1 - x| := by
  have hp : 0 < x := by linarith [hx.1]
  rcases le_total x 1 with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact K2.abs_log_le_two_sub hx.1 h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonneg (Real.log_nonneg h)]
    linarith [Real.log_le_sub_one_of_pos hp]

private lemma exists_quadratic_log_bound {F : ℝ → ℝ} (hc : Continuous F)
    (hO : F =O[𝓝 0] (fun x => x ^ 2)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Icc (1 / 2 : ℝ) 2, |F (Real.log x)| ≤ B * (1 - x) ^ 2 := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp hO
  obtain ⟨r, hr, hloc⟩ := Metric.eventually_nhds_iff_ball.mp hC
  have hcts : ContinuousOn (fun x => |F (Real.log x)|) (Icc (1 / 2 : ℝ) 2) :=
    (hc.abs.comp_continuousOn (continuousOn_id.log fun x hx => by
      have hh := hx.1
      change x ≠ 0
      linarith))
  obtain ⟨D, hD⟩ := (isCompact_Icc.image_of_continuousOn hcts).bddAbove
  refine ⟨max (4 * max C 0) (max D 0 / (r / 2) ^ 2), ?_, fun x hx => ?_⟩
  · exact (mul_nonneg (by norm_num) (le_max_right C 0)).trans (le_max_left _ _)
  have hlog := abs_log_ratio hx
  by_cases hh : |Real.log x| < r
  · have hb : Real.log x ∈ Metric.ball 0 r := by simpa [Real.dist_eq] using hh
    have H := hloc _ hb
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log x))] at H
    have hs := pow_le_pow_left₀ (abs_nonneg _) hlog 2
    rw [sq_abs, mul_pow, sq_abs] at hs
    calc
      _ ≤ C * Real.log x ^ 2 := H
      _ ≤ max C 0 * Real.log x ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      _ ≤ max C 0 * (2 ^ 2 * (1 - x) ^ 2) :=
        mul_le_mul_of_nonneg_left hs (le_max_right _ _)
      _ ≤ _ := by
        rw [← mul_assoc, show (max C 0 * 2 ^ 2 : ℝ) = 4 * max C 0 by ring]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · have hd : |F (Real.log x)| ≤ D := hD ⟨x, hx, rfl⟩
    have hb : r / 2 ≤ |1 - x| := by linarith [le_of_not_gt hh]
    have hs := pow_le_pow_left₀ (half_pos hr).le hb 2
    rw [sq_abs] at hs
    calc
      _ ≤ max D 0 := hd.trans (le_max_left _ _)
      _ = (max D 0 / (r / 2) ^ 2) * (r / 2) ^ 2 := by field_simp
      _ ≤ (max D 0 / (r / 2) ^ 2) * (1 - x) ^ 2 :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

/-- The quadratic-test convergence of Lemma 10. -/
theorem tendsto_log_test (hZ : PartitionFunction) {F : ℝ → ℝ} (hc : Continuous F)
    (hO : F =O[𝓝 0] (fun x => x ^ 2)) :
    Tendsto (fun p : ℕ => (p : ℝ) ^ (3 / 2 : ℝ) * ∫ x, F x ∂logStepLaw p) atTop
      (𝓝 (2 * tTri * ∫ x, F x ∂levyMeasure)) := by
  obtain ⟨M, hM, hquad⟩ := exists_quadratic_log_bound hc hO
  have h := tendsto_ratio_test hZ (fun x => F (Real.log x))
    (hc.measurable.comp Real.measurable_log)
    (fun x hx => hc.continuousAt.comp (Real.continuousAt_log hx.1.ne')) hM hquad
  simpa only [Real.log_exp, levyMeasure, integral_map Real.measurable_log.aemeasurable
    hc.aestronglyMeasurable] using h

private noncomputable def squarePrimitive (x : ℝ) : ℝ :=
  -2 * (K2.uCoord x + K2.uCoord x ^ 3 / 3)

private lemma squarePrimitive_deriv {x : ℝ} (hx : 0 < x) (hx₁ : x < 1) :
    HasDerivAt squarePrimitive ((x * (1 - x)) ^ (-5 / 2 : ℝ) * (1 - x) ^ 2) x := by
  have hu := K2.hasDerivAt_uCoord hx hx₁
  have h := (hu.add ((hu.pow 3).div_const 3)).const_mul (-2)
  convert h using 1
  · rfl
  rw [K2.weight_uCoord hx hx₁, K2.one_sub_eq_uCoord hx hx₁.le]
  have hxinv := K2.one_add_uCoord_sq hx hx₁.le
  conv_rhs => rw [show (-1 / x ^ 2 : ℝ) = -(1 + K2.uCoord x ^ 2) ^ 2 by
    rw [hxinv, div_pow, one_pow, ← neg_div, div_eq_mul_inv]]
  field_simp [ne_of_gt (K2.uCoord_pos hx hx₁)]
  ring

/-- The second ratio moment of the dislocation measure. -/
theorem integral_square_ratio : ∫ x, (1 - x) ^ 2 ∂nu = (8 / 3 : ℝ) := by
  rw [K2.nu_integral]
  have hb : ∀ x ∈ Icc (1 / 2 : ℝ) 1, x ≠ 0 := by
    intro x hx
    have h := hx.1
    linarith
  have huc : ContinuousOn K2.uCoord (Icc (1 / 2 : ℝ) 1) := by
    unfold K2.uCoord
    exact (continuous_const.sub continuous_id).continuousOn.div continuousOn_id hb |>.sqrt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := squarePrimitive)
    (by norm_num) (by unfold squarePrimitive; fun_prop)
    (fun x hx => squarePrimitive_deriv (by linarith [hx.1]) hx.2)
    ((K2.integrable_nu_iff _).1 K2.integrable_sq_nu)]
  unfold squarePrimitive K2.uCoord
  norm_num

/-- The rescaled second ratio moment converges to the second dislocation moment. -/
theorem tendsto_square_ratio (hZ : PartitionFunction) :
    Tendsto (fun p : ℕ => (p : ℝ) ^ (3 / 2 : ℝ) *
      ∫ x, (1 - Real.exp x) ^ 2 ∂logStepLaw p) atTop (𝓝 (16 / 3 * tTri)) := by
  have h := tendsto_ratio_test hZ (fun x => (1 - x) ^ 2) (by fun_prop)
    (fun x _ => by fun_prop) (M := 1) (by norm_num) (fun x _ => by simp)
  rw [integral_square_ratio] at h
  convert h using 2
  ring

private lemma abs_log_compensation {x : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) 2) :
    |1 - x + Real.log x| ≤ 2 * (1 - x) ^ 2 := by
  rcases le_total x 1 with h | h
  · exact K2.abs_one_sub_add_log_le hx.1 h
  · have hp : 0 < x := zero_lt_one.trans_le h
    have hu := Real.log_le_sub_one_of_pos hp
    have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at hl
    rw [abs_of_nonpos (by linarith)]
    have he : x - 1 + x⁻¹ - 1 = (1 - x) ^ 2 / x := by field_simp; ring
    calc
      _ ≤ x - 1 + x⁻¹ - 1 := by linarith
      _ = (1 - x) ^ 2 / x := he
      _ ≤ (1 - x) ^ 2 := div_le_self (sq_nonneg _) h
      _ ≤ _ := by linarith [sq_nonneg (1 - x)]

/-- The logarithmic compensation term has the limit given by its dislocation integral. -/
theorem tendsto_log_compensation (hZ : PartitionFunction) :
    Tendsto (fun p : ℕ => (p : ℝ) ^ (3 / 2 : ℝ) *
      ∫ x, (1 - Real.exp x + x) ∂logStepLaw p) atTop
      (𝓝 (2 * tTri * (8 / 9 * (17 - 6 * Real.pi)))) := by
  have h := tendsto_ratio_test hZ (fun x => 1 - x + Real.log x) (by fun_prop)
    (fun x hx => (continuousAt_const.sub continuousAt_id).add
      (Real.continuousAt_log hx.1.ne')) (M := 2) (by norm_num)
    (fun _ hx => abs_log_compensation hx)
  simpa only [Real.log_exp, K2.integral_drift_nu] using h

end PlanarMapsGrowthFragmentations.Lemma10Proof
