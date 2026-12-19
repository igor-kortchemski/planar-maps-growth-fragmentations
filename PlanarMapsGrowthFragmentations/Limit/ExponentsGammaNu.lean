/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.ExponentsGamma

/-!
# Dislocation-measure formulas for `κ`

The square moment and the symmetric integral provide the finite-range formulas;
a power-integrability contradiction treats the diverging range.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology intervalIntegral
open scoped ENNReal NNReal Topology

namespace PlanarMapsGrowthFragmentations.K2

private noncomputable def kappaSquarePrimitive (x : ℝ) : ℝ :=
  -2 * (uCoord x + uCoord x ^ 3 / 3)

private lemma kappaSquarePrimitive_deriv {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    HasDerivAt kappaSquarePrimitive ((x * (1 - x)) ^ (-5 / 2 : ℝ) * (1 - x) ^ 2) x := by
  have hu := hasDerivAt_uCoord hx hx1
  have h := (hu.add ((hu.pow 3).div_const 3)).const_mul (-2)
  convert h using 1
  · rfl
  rw [weight_uCoord hx hx1, one_sub_eq_uCoord hx hx1.le]
  have hxinv := one_add_uCoord_sq hx hx1.le
  conv_rhs => rw [show (-1 / x ^ 2 : ℝ) = -(1 + uCoord x ^ 2) ^ 2 by
    rw [hxinv, div_pow, one_pow, ← neg_div, div_eq_mul_inv]]
  field_simp [ne_of_gt (uCoord_pos hx hx1)]
  ring

/-- The second moment of the dislocation measure. -/
lemma integral_sq_nu_eq : ∫ x, (1 - x) ^ 2 ∂nu = (8 / 3 : ℝ) := by
  rw [nu_integral]
  have hb : ∀ x ∈ Icc (1 / 2 : ℝ) 1, x ≠ 0 := by
    intro x hx
    linarith [hx.1]
  have huc : ContinuousOn uCoord (Icc (1 / 2 : ℝ) 1) := by
    unfold uCoord
    exact (continuous_const.sub continuous_id).continuousOn.div continuousOn_id hb |>.sqrt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := kappaSquarePrimitive)
    (by norm_num) (by unfold kappaSquarePrimitive; fun_prop)
    (fun x hx => kappaSquarePrimitive_deriv (by linarith [hx.1]) hx.2)
    ((integrable_nu_iff _).1 integrable_sq_nu)]
  unfold kappaSquarePrimitive uCoord
  norm_num

lemma integrable_tail {q : ℝ} (hq : 3 / 2 < q) :
    Integrable (fun x => (1 - x) ^ q) nu := by
  rw [integrable_nu_iff]
  exact intervalIntegrable_weighted_tail hq

lemma weighted_kappaIntegrand (q x : ℝ) :
    (x * (1 - x)) ^ (-5 / 2 : ℝ) * (x ^ q - 1 + q * (1 - x) + (1 - x) ^ q) =
      kappaSym q x + q * ((x * (1 - x)) ^ (-5 / 2 : ℝ) * (1 - x) ^ 2) := by
  unfold kappaSym kappaNum
  ring

lemma integrable_kappaIntegrand {q : ℝ} (hq : 3 / 2 < q) :
    Integrable (fun x => x ^ q - 1 + q * (1 - x) + (1 - x) ^ q) nu := by
  rw [integrable_nu_iff]
  have h := (intervalIntegrable_kappaSym_half hq).add
    (((integrable_nu_iff (fun x => (1 - x) ^ 2)).1 integrable_sq_nu).const_mul q)
  apply h.congr_ae
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  exact (weighted_kappaIntegrand q x).symm

lemma integrable_psiRemainder {q : ℝ} (hq : 3 / 2 < q) :
    Integrable (fun x => x ^ q - 1 + q * (1 - x)) nu := by
  have h := (integrable_kappaIntegrand hq).sub (integrable_tail hq)
  apply h.congr
  filter_upwards with x
  change x ^ q - 1 + q * (1 - x) + (1 - x) ^ q - (1 - x) ^ q =
    x ^ q - 1 + q * (1 - x)
  ring

lemma integral_kappaSym_half_eq (q : ℝ) (hq : 3 / 2 < q) :
    ∫ x in (1 / 2 : ℝ)..1, kappaSym q x = 1 / 2 * ∫ x in (0 : ℝ)..1, kappaSym q x := by
  have hfull := intervalIntegrable_kappaSym hq
  have hright := intervalIntegrable_kappaSym_half hq
  have hleft : IntervalIntegrable (kappaSym q) volume 0 (1 / 2) := by
    apply hfull.mono_set
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl (by norm_num)
  have hcomp := intervalIntegral.integral_comp_sub_left
    (kappaSym q) (a := (0 : ℝ)) (b := 1 / 2) 1
  norm_num only [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hcomp
  have hlr : (∫ x in (0 : ℝ)..1 / 2, kappaSym q x) =
      ∫ x in (1 / 2 : ℝ)..1, kappaSym q x := by
    rw [← hcomp]
    apply intervalIntegral.integral_congr
    intro x hx
    exact (kappaSym_symm q x).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright, hlr]
  ring

/-- The two dislocation integrals combine into half the symmetric integral. -/
lemma integral_kappaIntegrand_eq {q : ℝ} (hq : 3 / 2 < q) :
    -(8 / 3) * q + ∫ x, (x ^ q - 1 + q * (1 - x) + (1 - x) ^ q) ∂nu =
      1 / 2 * ∫ x in (0 : ℝ)..1, kappaSym q x := by
  have hsym := intervalIntegrable_kappaSym_half hq
  have hsq := ((integrable_nu_iff (fun x => (1 - x) ^ 2)).1 integrable_sq_nu).const_mul q
  have hadd : (∫ x in (1 / 2 : ℝ)..1,
      (x * (1 - x)) ^ (-5 / 2 : ℝ) * (x ^ q - 1 + q * (1 - x) + (1 - x) ^ q)) =
      (∫ x in (1 / 2 : ℝ)..1, kappaSym q x) +
        q * ∫ x in (1 / 2 : ℝ)..1, (x * (1 - x)) ^ (-5 / 2 : ℝ) * (1 - x) ^ 2 := by
    calc
      _ = ∫ x in (1 / 2 : ℝ)..1, kappaSym q x +
          q * ((x * (1 - x)) ^ (-5 / 2 : ℝ) * (1 - x) ^ 2) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with x
        intro hx
        exact weighted_kappaIntegrand q x
      _ = _ := by rw [intervalIntegral.integral_add hsym hsq, intervalIntegral.integral_const_mul]
  rw [nu_integral, hadd, ← nu_integral, integral_sq_nu_eq, integral_kappaSym_half_eq q hq]
  ring


lemma kappa_eq_coe_of_integrable_tail (q : ℝ)
    (h : Integrable (fun x => (1 - x) ^ q) nu) :
    kappa q = ((Psi q + ∫ x, (1 - x) ^ q ∂nu : ℝ) : EReal) := by
  have hn : 0 ≤ᵐ[nu] fun x => (1 - x) ^ q := by
    filter_upwards [ae_nu_mem] with x hx
    exact Real.rpow_nonneg (by linarith [hx.2]) _
  have hof := ofReal_integral_eq_lintegral_ofReal h hn
  have hi : 0 ≤ ∫ x, (1 - x) ^ q ∂nu := integral_nonneg_of_ae hn
  rw [kappa, ← hof]
  simp only [EReal.coe_ennreal_ofReal, max_eq_left hi, ← EReal.coe_add]

/-- The first `EReal` formula for `κ` in the finite range. -/
lemma kappa_eq_integral {q : ℝ} (hq : 3 / 2 < q) :
    kappa q = ((-(8 / 3) * q + ∫ x, (x ^ q - 1 + q * (1 - x) + (1 - x) ^ q) ∂nu : ℝ) : EReal) := by
  calc
    kappa q = ((Psi q + ∫ x, (1 - x) ^ q ∂nu : ℝ) : EReal) :=
      kappa_eq_coe_of_integrable_tail q (integrable_tail hq)
    _ = _ := by
      congr 1
      unfold Psi
      rw [integral_add (integrable_psiRemainder hq) (integrable_tail hq)]
      ring

/-- The closed `EReal` Gamma formula for `κ`. -/
lemma kappa_eq_gamma {q : ℝ} (hq : 3 / 2 < q) :
    kappa q = ((4 * √Real.pi / 3 * (Real.Gamma (q - 3 / 2) / Real.Gamma (q - 3)) : ℝ) : EReal) := by
  rw [kappa_eq_integral hq, integral_kappaIntegrand_eq hq, integral_kappaSym_eq_gamma hq]
  congr 1
  ring

lemma lintegral_tail_eq_top_of_le {q : ℝ} (hq : q ≤ 3 / 2) :
    ∫⁻ x, ENNReal.ofReal ((1 - x) ^ q) ∂nu = ⊤ := by
  by_contra htop
  have hm0 : AEStronglyMeasurable (fun x => (1 - x) ^ q)
      (volume.restrict (Ico (1 / 2 : ℝ) 1)) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ico
    apply (continuousOn_const.sub continuousOn_id).rpow_const
    intro x hx
    left
    change 1 - x ≠ 0
    linarith [hx.2]
  have hmeas : AEStronglyMeasurable (fun x => (1 - x) ^ q) nu := by
    rw [nu]
    exact hm0.mono_ac (withDensity_absolutelyContinuous _ _)
  have hn : 0 ≤ᵐ[nu] fun x => (1 - x) ^ q := by
    filter_upwards [ae_nu_mem] with x hx
    exact Real.rpow_nonneg (by linarith [hx.2]) _
  have hint : Integrable (fun x => (1 - x) ^ q) nu :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas hn).1 htop
  have hweight := (integrable_nu_iff (fun x => (1 - x) ^ q)).1 hint
  have hpow : IntervalIntegrable (fun x => (1 - x) ^ (q - 5 / 2)) volume (1 / 2) 1 := by
    apply hweight.mono_fun
    · rw [uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1), ← restrict_Ioo_eq_restrict_Ioc]
      apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioo
      apply (continuousOn_const.sub continuousOn_id).rpow_const
      intro x hx
      left
      change 1 - x ≠ 0
      linarith [hx.2]
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (1 : ℝ))] with x hx hxne
    rw [uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx1 : 0 < 1 - x := by
      have : x < 1 := lt_of_le_of_ne hx.2 hxne
      linarith
    rw [weighted_tail_eq hx0 hx1, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hx1.le _),
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hx1.le _))]
    have hp : 1 ≤ x ^ (-5 / 2 : ℝ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx0 hx.2 (by norm_num)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hx1.le (q - 5 / 2))
  have href := (hpow.comp_sub_left 1).symm
  norm_num only [sub_sub_cancel, sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at href
  have hdiv := (intervalIntegrable_iff_integrableOn_Ioo_of_le
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).1 href
  have hr : -1 < q - 5 / 2 :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)).1 hdiv
  linarith

/-- For `q ≤ 3/2`, the tail lower integral is infinite and hence `κ q = ⊤`. -/
lemma kappa_eq_top_of_le {q : ℝ} (hq : q ≤ 3 / 2) : kappa q = ⊤ := by
  rw [kappa, lintegral_tail_eq_top_of_le hq]
  exact EReal.coe_add_top _

end PlanarMapsGrowthFragmentations.K2
