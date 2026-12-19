/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import PlanarMapsGrowthFragmentations.Statements.Limit

/-!
# Integrability and differentiation for the exponents

These are elementary estimates and measure-theoretic interfaces for the dislocation measure `nu`.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set Topology intervalIntegral
open scoped ENNReal NNReal Topology
namespace PlanarMapsGrowthFragmentations.K2

lemma nuDensity_measurable : Measurable (fun x : ℝ =>
    ENNReal.ofReal ((x * (1 - x)) ^ (-5 / 2 : ℝ))) := by fun_prop

lemma nuDensity_toReal {x : ℝ} (hx : 0 ≤ x * (1 - x)) :
    (ENNReal.ofReal ((x * (1 - x)) ^ (-5 / 2 : ℝ))).toReal =
      (x * (1 - x)) ^ (-5 / 2 : ℝ) := by
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hx _)]

lemma nu_integral (f : ℝ → ℝ) :
    ∫ x, f x ∂nu = ∫ x in (1 / 2 : ℝ)..1,
      (x * (1 - x)) ^ (-5 / 2 : ℝ) * f x := by
  rw [nu, integral_withDensity_eq_integral_toReal_smul nuDensity_measurable]
  · rw [MeasureTheory.integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [] with x
    intro hx
    rw [uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
    rw [nuDensity_toReal]
    · rfl
    · have hx0 : 0 ≤ x := by linarith [hx.1]
      have hx1 : 0 ≤ 1 - x := by linarith [hx.2]
      positivity
  · filter_upwards with x
    exact ENNReal.ofReal_lt_top

end PlanarMapsGrowthFragmentations.K2

namespace PlanarMapsGrowthFragmentations.K2

lemma intervalIntegrable_one_sub_rpow {a b r : ℝ} (h : -1 < r) :
    IntervalIntegrable (fun x => (1 - x) ^ r) volume a b := by
  have h' := (intervalIntegrable_rpow' (a := 1 - b) (b := 1 - a) h).comp_sub_left 1
  have h'' := h'.symm
  convert h'' using 1 <;> ring

end PlanarMapsGrowthFragmentations.K2

namespace PlanarMapsGrowthFragmentations.K2

lemma weighted_tail_eq {x q : ℝ} (hx : 0 < x) (hx1 : 0 < 1 - x) :
    (x * (1 - x)) ^ (-5 / 2 : ℝ) * (1 - x) ^ q =
      x ^ (-5 / 2 : ℝ) * (1 - x) ^ (q - 5 / 2 : ℝ) := by
  rw [Real.mul_rpow hx.le hx1.le]
  rw [show q - 5 / 2 = -5 / 2 + q by ring, Real.rpow_add hx1]
  ring

lemma intervalIntegrable_weighted_tail {q : ℝ} (hq : 3 / 2 < q) :
    IntervalIntegrable
      (fun x => (x * (1 - x)) ^ (-5 / 2 : ℝ) * (1 - x) ^ q) volume (1 / 2) 1 := by
  have hbase := (intervalIntegrable_one_sub_rpow (a := (1 / 2 : ℝ)) (b := 1)
    (r := q - 5 / 2) (by linarith)).const_mul ((1 / 2 : ℝ) ^ (-5 / 2 : ℝ))
  apply hbase.mono_fun
  · fun_prop
  filter_upwards [ae_restrict_mem measurableSet_uIoc,
    ae_restrict_of_ae (volume.ae_ne 1)] with x hx hxne
  rw [uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
  have hx0 : 0 < x := by linarith [hx.1]
  have hx1 : 0 < 1 - x := by
    have : x < 1 := lt_of_le_of_ne hx.2 hxne
    linarith
  rw [weighted_tail_eq hx0 hx1, norm_mul, norm_mul]
  simp only [Real.norm_eq_abs]
  simp only [abs_of_nonneg (Real.rpow_nonneg hx0.le _),
    abs_of_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _),
    abs_of_nonneg (Real.rpow_nonneg hx1.le _)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) hx.1.le
      (by norm_num : (-5 / 2 : ℝ) ≤ 0)) (Real.rpow_nonneg hx1.le _)

end PlanarMapsGrowthFragmentations.K2

namespace PlanarMapsGrowthFragmentations.K2

lemma abs_log_le_two_sub {x : ℝ} (hx : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    |Real.log x| ≤ 2 * (1 - x) := by
  have hx0 : 0 < x := by linarith
  have hup : Real.log x ≤ 0 := Real.log_nonpos hx0.le hx1
  have hlo := Real.log_le_sub_one_of_pos (show 0 < x⁻¹ by positivity)
  rw [Real.log_inv] at hlo
  rw [abs_of_nonpos hup]
  have hcalc : x⁻¹ - 1 = (1 - x) / x := by field_simp
  calc
    -Real.log x ≤ x⁻¹ - 1 := by linarith
    _ = (1 - x) / x := hcalc
    _ ≤ 2 * (1 - x) := by
      apply (div_le_iff₀ hx0).2
      nlinarith [sq_nonneg (1 - x)]

lemma abs_one_sub_add_log_le {x : ℝ} (hx : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    |1 - x + Real.log x| ≤ 2 * (1 - x) ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hy : 0 ≤ 1 - x := by linarith
  have hup := Real.log_le_sub_one_of_pos hx0
  have hlo := Real.log_le_sub_one_of_pos (show 0 < x⁻¹ by positivity)
  rw [Real.log_inv] at hlo
  rw [abs_of_nonpos (by linarith : 1 - x + Real.log x ≤ 0)]
  calc
    -(1 - x + Real.log x) ≤ x + x⁻¹ - 2 := by linarith
    _ = (1 - x) ^ 2 / x := by field_simp; ring
    _ ≤ 2 * (1 - x) ^ 2 := by
      apply (div_le_iff₀ hx0).2
      nlinarith [sq_nonneg (1 - x), hy]

lemma abs_rpow_sub_one_le {x q : ℝ} (hx : 1 / 2 ≤ x) (hx1 : x ≤ 1)
    (hq : |q| ≤ 1 / 2) : |x ^ q - 1| ≤ 2 * (1 - x) := by
  have hx0 : 0 < x := by linarith
  have hlog := abs_log_le_two_sub hx hx1
  have hz : |Real.log x * q| ≤ 1 := by
    rw [abs_mul]
    have hy : 0 ≤ 1 - x := by linarith
    calc
      |Real.log x| * |q| ≤ 2 * (1 - x) * (1 / 2) :=
        mul_le_mul hlog hq (abs_nonneg _) (by positivity)
      _ ≤ 1 := by nlinarith
  rw [Real.rpow_def_of_pos hx0]
  calc
    |Real.exp (Real.log x * q) - 1| ≤ 2 * |Real.log x * q| := Real.abs_exp_sub_one_le hz
    _ = 2 * (|Real.log x| * |q|) := by rw [abs_mul]
    _ ≤ 2 * (2 * (1 - x) * (1 / 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hlog hq (abs_nonneg _) (by positivity)) (by norm_num)
    _ = 2 * (1 - x) := by ring

end PlanarMapsGrowthFragmentations.K2

namespace PlanarMapsGrowthFragmentations.K2

lemma abs_exp_rpow_remainder_le {x q : ℝ} (hx : 1 / 2 ≤ x) (hx1 : x ≤ 1)
    (hq : |q| ≤ 1 / 2) : |x ^ q - 1 - q * Real.log x| ≤ (1 - x) ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hlog := abs_log_le_two_sub hx hx1
  have hy : 0 ≤ 1 - x := by linarith
  have hzy : |Real.log x * q| ≤ 1 - x := by
    rw [abs_mul]
    calc
      |Real.log x| * |q| ≤ 2 * (1 - x) * (1 / 2) :=
        mul_le_mul hlog hq (abs_nonneg _) (by positivity)
      _ = 1 - x := by ring
  have hz : |Real.log x * q| ≤ 1 := by
    have : 1 - x ≤ 1 := by linarith
    exact hzy.trans this
  rw [Real.rpow_def_of_pos hx0]
  calc
    |Real.exp (Real.log x * q) - 1 - q * Real.log x| =
        |Real.exp (Real.log x * q) - 1 - Real.log x * q| := by ring_nf
    _ ≤ (Real.log x * q) ^ 2 := Real.abs_exp_sub_one_sub_id_le hz
    _ ≤ (1 - x) ^ 2 := sq_le_sq.2 (by simpa only [abs_of_nonneg hy] using hzy)

lemma abs_psi_remainder_le {x q : ℝ} (hx : 1 / 2 ≤ x) (hx1 : x ≤ 1)
    (hq : |q| ≤ 1 / 2) : |x ^ q - 1 + q * (1 - x)| ≤ 2 * (1 - x) ^ 2 := by
  calc
    |x ^ q - 1 + q * (1 - x)| =
        |(x ^ q - 1 - q * Real.log x) + q * (1 - x + Real.log x)| := by ring_nf
    _ ≤ |x ^ q - 1 - q * Real.log x| + |q * (1 - x + Real.log x)| := abs_add_le _ _
    _ = |x ^ q - 1 - q * Real.log x| + |q| * |1 - x + Real.log x| := by rw [abs_mul]
    _ ≤ (1 - x) ^ 2 + (1 / 2) * (2 * (1 - x) ^ 2) := by
      apply add_le_add (abs_exp_rpow_remainder_le hx hx1 hq)
      exact mul_le_mul hq (abs_one_sub_add_log_le hx hx1) (abs_nonneg _) (by norm_num)
    _ = 2 * (1 - x) ^ 2 := by ring

lemma abs_psi_derivative_le {x q : ℝ} (hx : 1 / 2 ≤ x) (hx1 : x ≤ 1)
    (hq : |q| ≤ 1 / 2) : |x ^ q * Real.log x + (1 - x)| ≤ 6 * (1 - x) ^ 2 := by
  calc
    |x ^ q * Real.log x + (1 - x)| =
        |(x ^ q - 1) * Real.log x + (1 - x + Real.log x)| := by ring_nf
    _ ≤ |(x ^ q - 1) * Real.log x| + |1 - x + Real.log x| := abs_add_le _ _
    _ = |x ^ q - 1| * |Real.log x| + |1 - x + Real.log x| := by rw [abs_mul]
    _ ≤ (2 * (1 - x)) * (2 * (1 - x)) + 2 * (1 - x) ^ 2 := by
      apply add_le_add _ (abs_one_sub_add_log_le hx hx1)
      exact mul_le_mul (abs_rpow_sub_one_le hx hx1 hq) (abs_log_le_two_sub hx hx1)
        (abs_nonneg _) (by positivity)
    _ = 6 * (1 - x) ^ 2 := by ring

lemma integrable_nu_iff (f : ℝ → ℝ) :
    Integrable f nu ↔ IntervalIntegrable
      (fun x => (x * (1 - x)) ^ (-5 / 2 : ℝ) * f x) volume (1 / 2) 1 := by
  rw [nu, integrable_withDensity_iff_integrable_smul₀' nuDensity_measurable.aemeasurable]
  · rw [intervalIntegrable_iff_integrableOn_Ico_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    apply integrable_congr
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    rw [nuDensity_toReal]
    · rfl
    · have hx0 : 0 ≤ x := by linarith [hx.1]
      have hx1 : 0 ≤ 1 - x := by linarith [hx.2]
      positivity
  · filter_upwards with x
    exact ENNReal.ofReal_lt_top

lemma integrable_sq_nu : Integrable (fun x : ℝ => (1 - x) ^ 2) nu := by
  rw [integrable_nu_iff]
  simpa only [Real.rpow_two] using intervalIntegrable_weighted_tail (q := 2) (by norm_num)

end PlanarMapsGrowthFragmentations.K2

namespace PlanarMapsGrowthFragmentations.K2

lemma ae_nu_mem : ∀ᵐ x ∂nu, x ∈ Ico (1 / 2 : ℝ) 1 := by
  rw [nu, ae_withDensity_iff nuDensity_measurable]
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx _
  exact hx

lemma hasDerivAt_psiIntegrand {x q : ℝ} (hx : 0 < x) :
    HasDerivAt (fun q : ℝ => x ^ q - 1 + q * (1 - x))
      (x ^ q * Real.log x + (1 - x)) q := by
  have hpow : HasDerivAt (fun q : ℝ => x ^ q) (Real.log x * x ^ q) q := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id q).const_rpow hx
  have h := (hpow.sub_const 1).add ((hasDerivAt_id q).mul_const (1 - x))
  convert h using 1
  · funext q'
    simp only [Pi.add_apply, id_eq]
  · ring

lemma integrable_psiIntegrand_zero :
    Integrable (fun x : ℝ => x ^ (0 : ℝ) - 1 + 0 * (1 - x)) nu := by
  simp

lemma integrable_psiDerivBound : Integrable (fun x : ℝ => 6 * (1 - x) ^ 2) nu :=
  integrable_sq_nu.const_mul 6

lemma hasDerivAt_integral_psi :
    HasDerivAt (fun q : ℝ => ∫ x, (x ^ q - 1 + q * (1 - x)) ∂nu)
      (∫ x, (1 - x + Real.log x) ∂nu) 0 := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := nu) (x₀ := (0 : ℝ)) (s := Ioo (-1 / 2 : ℝ) (1 / 2))
    (F := fun q x : ℝ => x ^ q - 1 + q * (1 - x))
    (F' := fun q x : ℝ => x ^ q * Real.log x + (1 - x))
    (bound := fun x : ℝ => 6 * (1 - x) ^ 2)
    (Ioo_mem_nhds (by norm_num) (by norm_num)) ?_ integrable_psiIntegrand_zero ?_ ?_
    integrable_psiDerivBound ?_
  · convert h.2 using 1
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_nu_mem] with x hx
    have hx0 : 0 < x := by linarith [hx.1]
    simp only [Real.rpow_zero, one_mul]
    ring
  · filter_upwards with q
    fun_prop
  · fun_prop
  · filter_upwards [ae_nu_mem] with x hx q hq
    rw [Real.norm_eq_abs]
    apply (abs_psi_derivative_le hx.1 hx.2.le ?_).trans_eq
    · rfl
    · exact abs_le.2 ⟨by linarith [hq.1], hq.2.le⟩
  · filter_upwards [ae_nu_mem] with x hx q hq
    exact hasDerivAt_psiIntegrand (by linarith [hx.1])

end PlanarMapsGrowthFragmentations.K2
