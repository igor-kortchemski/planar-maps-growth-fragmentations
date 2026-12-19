/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.ExponentsKappa

/-!
# Endpoint bounds for the `κ` integral

Domination and symmetry give integrability and the required endpoint limits.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology intervalIntegral
open scoped ENNReal NNReal Topology

namespace PlanarMapsGrowthFragmentations.K2

lemma kappaZ_pos {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : 0 < kappaZ x :=
  mul_pos hx (by linarith)

lemma inv_kappaZ_sqrt_le {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1 / 2) :
    (kappaZ x * √(kappaZ x))⁻¹ ≤ 4 * x ^ (-3 / 2 : ℝ) := by
  have hz := kappaZ_pos hx (by linarith)
  have hzx : x / 2 ≤ kappaZ x := by
    unfold kappaZ
    nlinarith
  have hexp : kappaZ x * √(kappaZ x) = kappaZ x ^ (3 / 2 : ℝ) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hz,
      Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hexp]
  calc
    (kappaZ x ^ (3 / 2 : ℝ))⁻¹ = (kappaZ x) ^ (-3 / 2 : ℝ) := by
      have h := (Real.rpow_neg hz.le (3 / 2 : ℝ)).symm
      norm_num at h ⊢
      exact h
    _ ≤ (x / 2) ^ (-3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hzx (by norm_num)
    _ = 2 ^ (3 / 2 : ℝ) * x ^ (-3 / 2 : ℝ) := by
      have h2 : (2 : ℝ) ^ (-3 / 2 : ℝ) = ((2 : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        have h := Real.rpow_neg (x := (2 : ℝ)) (by norm_num) (3 / 2 : ℝ)
        norm_num at h ⊢
        exact h
      rw [Real.div_rpow hx.le (by norm_num : (0 : ℝ) ≤ 2), h2]
      field_simp
    _ ≤ 4 * x ^ (-3 / 2 : ℝ) := by
      have hpow : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
          Real.rpow_one]
        have hs : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
        rw [show (2 : ℝ) ^ (1 / 2 : ℝ) = √2 from (Real.sqrt_eq_rpow 2).symm]
        nlinarith
      exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hx.le _)

lemma inv_sqrt_kappaZ_le {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1 / 2) :
    (√(kappaZ x))⁻¹ ≤ 2 * x ^ (-1 / 2 : ℝ) := by
  have hz := kappaZ_pos hx (by linarith)
  have hzx : x / 2 ≤ kappaZ x := by unfold kappaZ; nlinarith
  rw [Real.sqrt_eq_rpow]
  calc
    (kappaZ x ^ (1 / 2 : ℝ))⁻¹ = (kappaZ x) ^ (-1 / 2 : ℝ) := by
      have h := (Real.rpow_neg hz.le (1 / 2 : ℝ)).symm
      norm_num at h ⊢
      exact h
    _ ≤ (x / 2) ^ (-1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hzx (by norm_num)
    _ = 2 ^ (1 / 2 : ℝ) * x ^ (-1 / 2 : ℝ) := by
      have h2 : (2 : ℝ) ^ (-1 / 2 : ℝ) = ((2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
        have h := Real.rpow_neg (x := (2 : ℝ)) (by norm_num) (1 / 2 : ℝ)
        norm_num at h ⊢
        exact h
      rw [Real.div_rpow hx.le (by norm_num : (0 : ℝ) ≤ 2), h2]
      field_simp
    _ ≤ 2 * x ^ (-1 / 2 : ℝ) := by
      have hpow : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
        rw [show (2 : ℝ) ^ (1 / 2 : ℝ) = √2 from (Real.sqrt_eq_rpow 2).symm,
          Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hx.le _)

lemma abs_rpow_sub_one_near_zero {q x : ℝ} (hq : 0 < q) (hx : 0 < x)
    (hx1 : x ≤ 1 / 2) (hxq : x ≤ 1 / (2 * q)) :
    |(1 - x) ^ q - 1| ≤ 4 * q * x := by
  have hy : 1 / 2 ≤ 1 - x := by linarith
  have hy1 : 1 - x ≤ 1 := by linarith
  have hlogabs : |Real.log (1 - x)| ≤ 2 * x := by
    simpa only [sub_sub_cancel] using abs_log_le_two_sub hy hy1
  have hlog : |q * Real.log (1 - x)| ≤ 1 := by
    rw [abs_mul, abs_of_pos hq]
    calc
      q * |Real.log (1 - x)| ≤ q * (2 * x) :=
        mul_le_mul_of_nonneg_left hlogabs (by positivity)
      _ ≤ q * (2 * (1 / (2 * q))) := by gcongr
      _ = 1 := by field_simp
  rw [show (1 - x) ^ q = Real.exp (q * Real.log (1 - x)) by
    rw [mul_comm q (Real.log (1 - x)), Real.rpow_def_of_pos (by linarith : 0 < 1 - x)]]
  calc
    |Real.exp (q * Real.log (1 - x)) - 1| ≤ 2 * |q * Real.log (1 - x)| :=
      Real.abs_exp_sub_one_le hlog
    _ = 2 * (q * |Real.log (1 - x)|) := by rw [abs_mul, abs_of_pos hq]
    _ ≤ 2 * (q * (2 * x)) := by gcongr
    _ = 4 * q * x := by ring

lemma abs_kappaH_le {q x : ℝ} (hq : 1 < q) (hx : 0 < x)
    (hx1 : x ≤ 1 / 2) (hxq : x ≤ 1 / (2 * (q - 1))) :
    |kappaH q x| ≤ x ^ (q - 1) + (4 * (q - 1) + 2) * x := by
  have hr : 0 < q - 1 := sub_pos.mpr hq
  have h₁ := abs_rpow_sub_one_near_zero hr hx hx1 hxq
  unfold kappaH kappaT0
  calc
    |x ^ (q - 1) - (1 - x) ^ (q - 1) - (2 * x - 1)| =
        |x ^ (q - 1) - ((1 - x) ^ (q - 1) - 1 + 2 * x)| := by ring_nf
    _ ≤ |x ^ (q - 1)| + |(1 - x) ^ (q - 1) - 1 + 2 * x| := abs_sub _ _
    _ ≤ x ^ (q - 1) + (|(1 - x) ^ (q - 1) - 1| + 2 * x) := by
      rw [abs_of_nonneg (Real.rpow_nonneg hx.le _)]
      have hmul := abs_add_le ((1 - x) ^ (q - 1) - 1) (2 * x)
      rw [abs_of_pos (by positivity : 0 < 2 * x)] at hmul
      exact add_le_add le_rfl hmul
    _ ≤ x ^ (q - 1) + (4 * (q - 1) * x + 2 * x) := by
      exact add_le_add le_rfl (add_le_add h₁ le_rfl)
    _ = x ^ (q - 1) + (4 * (q - 1) + 2) * x := by ring

lemma abs_kappaNum_le {q x : ℝ} (hq : 1 / 2 < q) (hx : 0 < x)
    (hx1 : x ≤ 1 / 2) (hxq : x ≤ 1 / (2 * q)) :
    |kappaNum q x| ≤ x ^ q + (4 * q ^ 2 + 3 * q) * x ^ 2 := by
  have hq0 : 0 < q := by linarith
  have hy : 1 / 2 ≤ 1 - x := by linarith
  have hy1 : 1 - x ≤ 1 := by linarith
  have hlogabs : |Real.log (1 - x)| ≤ 2 * x := by
    simpa only [sub_sub_cancel] using abs_log_le_two_sub hy hy1
  have hlog : |q * Real.log (1 - x)| ≤ 1 := by
    rw [abs_mul, abs_of_pos hq0]
    calc
      q * |Real.log (1 - x)| ≤ q * (2 * x) :=
        mul_le_mul_of_nonneg_left hlogabs (by positivity)
      _ ≤ q * (2 * (1 / (2 * q))) := by gcongr
      _ = 1 := by field_simp
  have hrem0 := abs_psi_remainder_general hy hy1 hlog
  rw [abs_of_pos hq0] at hrem0
  have hrem : |(1 - x) ^ q - 1 + q * x| ≤ (4 * q ^ 2 + 2 * q) * x ^ 2 := by
    simpa only [sub_sub_cancel] using hrem0
  unfold kappaNum
  rw [show x ^ q + (1 - x) ^ q - 1 + q * x * (1 - x) =
    x ^ q + (((1 - x) ^ q - 1 + q * x) - q * x ^ 2) by ring]
  calc
    |x ^ q + (((1 - x) ^ q - 1 + q * x) - q * x ^ 2)| ≤
        |x ^ q| + |((1 - x) ^ q - 1 + q * x) - q * x ^ 2| := abs_add_le _ _
    _ ≤ x ^ q + (|(1 - x) ^ q - 1 + q * x| + q * x ^ 2) := by
      rw [abs_of_nonneg (Real.rpow_nonneg hx.le _)]
      have hax : |q * x ^ 2| = q * x ^ 2 := abs_of_pos (by positivity)
      have htri := abs_sub ((1 - x) ^ q - 1 + q * x) (q * x ^ 2)
      rw [hax] at htri
      exact add_le_add le_rfl htri
    _ ≤ x ^ q + ((4 * q ^ 2 + 2 * q) * x ^ 2 + q * x ^ 2) := by
      exact add_le_add le_rfl (add_le_add hrem le_rfl)
    _ = x ^ q + (4 * q ^ 2 + 3 * q) * x ^ 2 := by ring


lemma kappaT0_abs_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : |kappaT0 x| ≤ 1 := by
  unfold kappaT0
  rw [abs_le]
  constructor <;> linarith

lemma kappaN_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    1 ≤ kappaN x ∧ kappaN x ≤ 3 := by
  have hz0 : 0 ≤ kappaZ x := mul_nonneg hx0 (by linarith)
  have hz1 : kappaZ x ≤ 1 / 4 := by unfold kappaZ; nlinarith
  unfold kappaN
  constructor <;> nlinarith

lemma kappaH'_abs_le {q x : ℝ} (hq : 1 < q) (hx : 0 < x) (hx1 : x ≤ 1 / 2) :
    |kappaH' q x| ≤ (q - 1) * x ^ (q - 2) +
      ((q - 1) * (1 + (1 / 2 : ℝ) ^ (q - 2)) + 2) := by
  have hr : 0 < q - 1 := sub_pos.mpr hq
  have hy : 1 / 2 ≤ 1 - x := by linarith
  have hy1 : 1 - x ≤ 1 := by linarith
  have hpow : (1 - x) ^ (q - 2) ≤ 1 + (1 / 2 : ℝ) ^ (q - 2) := by
    by_cases hq2 : q ≤ 2
    · have hnonpos : q - 2 ≤ 0 := by linarith
      have h := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) hy hnonpos
      linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) (q - 2)]
    · have hnonneg : 0 ≤ q - 2 := by linarith
      have h := Real.rpow_le_one (by linarith : (0 : ℝ) ≤ 1 - x) hy1 hnonneg
      linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (q - 2)]
  unfold kappaH'
  calc
    |(q - 1) * (x ^ (q - 2) + (1 - x) ^ (q - 2)) - 2| ≤
        (q - 1) * (x ^ (q - 2) + (1 - x) ^ (q - 2)) + 2 := by
      have hnonneg : 0 ≤ (q - 1) * (x ^ (q - 2) + (1 - x) ^ (q - 2)) := by positivity
      rw [abs_sub_le_iff]
      constructor <;> nlinarith
    _ ≤ (q - 1) * (x ^ (q - 2) + (1 + (1 / 2 : ℝ) ^ (q - 2))) + 2 := by
      gcongr
    _ = (q - 1) * x ^ (q - 2) + ((q - 1) * (1 + (1 / 2 : ℝ) ^ (q - 2)) + 2) := by ring

lemma intervalIntegrable_left_of_bound {q C a : ℝ} {f : ℝ → ℝ} (hq : 3 / 2 < q)
    (ha : 0 < a) (hC : 0 ≤ C) (hfc : ContinuousOn f (Ioc (0 : ℝ) a))
    (hbound : ∀ x ∈ Ioc (0 : ℝ) a, ‖f x‖ ≤ C * (x ^ (q - 5 / 2) + x ^ (-1 / 2 : ℝ))) :
    IntervalIntegrable f volume 0 a := by
  have h₁ := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a)
    (r := q - 5 / 2) (by linarith)
  have h₂ := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a)
    (r := (-1 / 2 : ℝ)) (by norm_num)
  have hbase := (h₁.add h₂).const_mul C
  apply hbase.mono_fun
  · rw [uIoc_of_le ha.le]
    exact hfc.aestronglyMeasurable measurableSet_Ioc
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  rw [uIoc_of_le ha.le] at hx
  have hnon : 0 ≤ C * (x ^ (q - 5 / 2) + x ^ (-1 / 2 : ℝ)) := by
    apply mul_nonneg hC
    exact add_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg hx.1.le _)
  change ‖f x‖ ≤ |C * (x ^ (q - 5 / 2) + x ^ (-1 / 2 : ℝ))|
  rw [abs_of_nonneg hnon]
  exact hbound x hx

lemma intervalIntegrable_of_symm_local {a : ℝ} {f : ℝ → ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 2)
    (hfc : ContinuousOn f (Ioo (0 : ℝ) 1)) (hsymm : ∀ x, f (1 - x) = f x)
    (hf : IntervalIntegrable f volume 0 a) : IntervalIntegrable f volume 0 1 := by
  have hm : IntervalIntegrable f volume a (1 - a) := by
    apply ContinuousOn.intervalIntegrable
    apply hfc.mono
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact ⟨lt_of_lt_of_le ha hx.1, by linarith [hx.2]⟩
  have hr0 := hf.comp_sub_left 1
  rw [show (1 : ℝ) - 0 = 1 by norm_num] at hr0
  have hr : IntervalIntegrable f volume (1 - a) 1 := by
    apply hr0.symm.congr_ae
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
    exact hsymm x
  exact (hf.trans hm).trans hr

lemma kappaZ_symm (x : ℝ) : kappaZ (1 - x) = kappaZ x := by
  unfold kappaZ
  ring

lemma kappaN_symm (x : ℝ) : kappaN (1 - x) = kappaN x := by
  unfold kappaN
  rw [kappaZ_symm]

lemma kappaH_symm (q x : ℝ) : kappaH q (1 - x) = -kappaH q x := by
  unfold kappaH kappaT0
  simp only [sub_sub_cancel]
  ring

lemma kappaT_symm (q x : ℝ) : kappaT q (1 - x) = kappaT q x := by
  unfold kappaT
  rw [show kappaT0 (1 - x) = -kappaT0 x by unfold kappaT0; ring,
    kappaH_symm, kappaN_symm]
  ring

lemma kappaC1_symm (q x : ℝ) :
    2 * q / 3 * (kappaT q (1 - x) * kappaZ (1 - x) ^ (-3 / 2 : ℝ)) =
      2 * q / 3 * (kappaT q x * kappaZ x ^ (-3 / 2 : ℝ)) := by
  rw [kappaT_symm, kappaZ_symm]

lemma kappaT_W1_abs_symm (q x : ℝ) :
    |kappaT q (1 - x) * kappaW1 (1 - x)| = |kappaT q x * kappaW1 x| := by
  rw [kappaT_symm]
  have hw : kappaW1 (1 - x) = -kappaW1 x := by
    unfold kappaW1 kappaT0 kappaZ
    simp only [sub_sub_cancel]
    ring_nf
  rw [hw, mul_neg, abs_neg]

lemma kappaNum_W0_abs_symm (q x : ℝ) :
    |kappaNum q (1 - x) * kappaW0 (1 - x)| = |kappaNum q x * kappaW0 x| := by
  rw [kappaNum_symm]
  have hw : kappaW0 (1 - x) = -kappaW0 x := by
    unfold kappaW0 kappaT0 kappaN kappaZ
    simp only [sub_sub_cancel]
    ring_nf
  rw [hw, mul_neg, abs_neg]

lemma rpow_mul_neg_three_halves {x r : ℝ} (hx : 0 < x) :
    x ^ r * x ^ (-3 / 2 : ℝ) = x ^ (r - 3 / 2) := by
  rw [show r - 3 / 2 = r + (-3 / 2 : ℝ) by ring, Real.rpow_add hx]

lemma rpow_mul_neg_half {x r : ℝ} (hx : 0 < x) :
    x ^ r * x ^ (-1 / 2 : ℝ) = x ^ (r - 1 / 2) := by
  rw [show r - 1 / 2 = r + (-1 / 2 : ℝ) by ring, Real.rpow_add hx]

lemma rpow_one_mul_neg_three_halves {x : ℝ} (hx : 0 < x) :
    x * x ^ (-3 / 2 : ℝ) = x ^ (-1 / 2 : ℝ) := by
  convert rpow_mul_neg_three_halves (r := (1 : ℝ)) hx using 1 <;> norm_num

lemma rpow_one_mul_neg_half {x : ℝ} (hx : 0 < x) :
    x * x ^ (-1 / 2 : ℝ) = x ^ (1 / 2 : ℝ) := by
  convert rpow_mul_neg_half (r := (1 : ℝ)) hx using 1 <;> norm_num

lemma kappaT0_continuous : Continuous kappaT0 := by unfold kappaT0; fun_prop
lemma kappaZ_continuous : Continuous kappaZ := by unfold kappaZ; fun_prop
lemma kappaN_continuous : Continuous kappaN := by
  unfold kappaN
  exact kappaZ_continuous.const_mul 8 |>.const_add 1

lemma continuousOn_kappa_aux (q : ℝ) : ContinuousOn (fun x =>
    kappaNum q x * kappaW0 x) (Ioo (0 : ℝ) 1) := by
  apply continuousOn_of_forall_continuousAt
  intro x hx
  have hx0 : 0 < x := hx.1
  exact ((hasDerivAt_kappaNum (q := q) hx0 hx.2).mul (hasDerivAt_kappaW0 hx0 hx.2)).continuousAt

lemma continuousOn_kappaC1 (q : ℝ) : ContinuousOn (fun x =>
    2 * q / 3 * (kappaT q x * kappaZ x ^ (-3 / 2 : ℝ))) (Ioo (0 : ℝ) 1) := by
  apply continuousOn_of_forall_continuousAt
  intro x hx
  have hx0 : 0 < x := hx.1
  have hz := kappaZ_pos hx0 hx.2
  have hZ := (Real.hasDerivAt_rpow_const (x := kappaZ x) (p := (-3 / 2 : ℝ))
    (Or.inl hz.ne')).comp x (hasDerivAt_kappaZ x)
  exact ((hasDerivAt_kappaT hx0 hx.2).mul hZ).continuousAt.const_mul (2 * q / 3)

lemma continuousOn_kappaT_W1 (q : ℝ) : ContinuousOn (fun x =>
    kappaT q x * kappaW1 x) (Ioo (0 : ℝ) 1) := by
  apply continuousOn_of_forall_continuousAt
  intro x hx
  have hx0 : 0 < x := hx.1
  exact ((hasDerivAt_kappaT hx0 hx.2).mul (hasDerivAt_kappaW1 hx0 hx.2)).continuousAt

lemma kappaW0_abs_le {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1 / 2) :
    |kappaW0 x| ≤ 8 * x ^ (-3 / 2 : ℝ) := by
  have hz := kappaZ_pos hx (by linarith)
  have ht := kappaT0_abs_le hx.le (by linarith)
  have hn := kappaN_bounds hx.le hx1
  have hs : kappaZ x * √(kappaZ x) ≠ 0 := by
    apply mul_ne_zero hz.ne'
    exact (Real.sqrt_pos.2 hz).ne'
  unfold kappaW0
  rw [abs_div, abs_mul]
  have hnum : |kappaT0 x| * |kappaN x| ≤ 3 := by
    rw [abs_of_nonneg (by linarith [hn.1] : 0 ≤ kappaN x)]
    nlinarith
  calc
    |kappaT0 x| * |kappaN x| / |3 / 2 * (kappaZ x * √(kappaZ x))| ≤
        3 / (3 / 2 * (kappaZ x * √(kappaZ x))) := by
      rw [abs_of_pos (by positivity : 0 < 3 / 2 * (kappaZ x * √(kappaZ x)))]
      exact div_le_div_of_nonneg_right hnum (by positivity)
    _ = 2 * (kappaZ x * √(kappaZ x))⁻¹ := by field_simp
    _ ≤ 2 * (4 * x ^ (-3 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (inv_kappaZ_sqrt_le hx hx1) (by norm_num)
    _ = 8 * x ^ (-3 / 2 : ℝ) := by ring

lemma kappaW1_abs_le {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1 / 2) :
    |kappaW1 x| ≤ 4 * x ^ (-1 / 2 : ℝ) := by
  have hz := kappaZ_pos hx (by linarith)
  have ht := kappaT0_abs_le hx.le (by linarith)
  unfold kappaW1
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    2 * |kappaT0 x| / √(kappaZ x) ≤ 2 * 1 / √(kappaZ x) := by gcongr
    _ = 2 * (√(kappaZ x))⁻¹ := by ring
    _ ≤ 2 * (2 * x ^ (-1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (inv_sqrt_kappaZ_le hx hx1) (by norm_num)
    _ = 4 * x ^ (-1 / 2 : ℝ) := by ring

lemma kappaT_abs_est {q x : ℝ} (hq : 1 < q) (hx : 0 < x)
    (hx1 : x ≤ 1 / 2) (hxq : x ≤ 1 / (2 * (q - 1))) :
    |kappaT q x| ≤ 3 * (x ^ (q - 1) + (4 * (q - 1) + 2) * x) := by
  have hH := abs_kappaH_le hq hx hx1 hxq
  have ht := kappaT0_abs_le hx.le (by linarith)
  have hn := kappaN_bounds hx.le hx1
  have hpos : 0 ≤ kappaN x := by linarith [hn.1]
  have hmul := mul_le_mul ht hH (abs_nonneg _) (by positivity)
  unfold kappaT
  rw [abs_mul, abs_mul, abs_of_nonneg hpos]
  calc
    |kappaT0 x| * |kappaH q x| * kappaN x ≤
        (1 * (x ^ (q - 1) + (4 * (q - 1) + 2) * x)) * 3 :=
      mul_le_mul hmul hn.2 (by positivity) (by positivity)
    _ = 3 * (x ^ (q - 1) + (4 * (q - 1) + 2) * x) := by ring

lemma kappaNum_W0_bound {q x : ℝ} (hq : 1 / 2 < q) (hx : 0 < x)
    (hx1 : x ≤ 1 / 2) (hxq : x ≤ 1 / (2 * q)) :
    |kappaNum q x * kappaW0 x| ≤ 8 * (4 * q ^ 2 + 3 * q + 1) *
      (x ^ (q - 3 / 2) + x ^ (1 / 2 : ℝ)) := by
  have hn := abs_kappaNum_le hq hx hx1 hxq
  have hw := kappaW0_abs_le hx hx1
  have hC : 0 ≤ 4 * q ^ 2 + 3 * q := by positivity
  rw [abs_mul]
  calc
    |kappaNum q x| * |kappaW0 x| ≤ (x ^ q + (4 * q ^ 2 + 3 * q) * x ^ 2) *
        (8 * x ^ (-3 / 2 : ℝ)) := mul_le_mul hn hw (abs_nonneg _) (by positivity)
    _ = 8 * x ^ q * x ^ (-3 / 2 : ℝ) + 8 * (4 * q ^ 2 + 3 * q) *
        (x * (x * x ^ (-3 / 2 : ℝ))) := by ring
    _ = 8 * x ^ (q - 3 / 2) + 8 * (4 * q ^ 2 + 3 * q) * x ^ (1 / 2 : ℝ) := by
      have hpow := rpow_mul_neg_three_halves (r := q) hx
      have hsq : x ^ (-3 / 2 : ℝ) * x ^ 2 = x ^ (1 / 2 : ℝ) := by
        rw [mul_comm]
        calc
          x ^ 2 * x ^ (-3 / 2 : ℝ) = x * (x * x ^ (-3 / 2 : ℝ)) := by ring
          _ = x * x ^ (-1 / 2 : ℝ) := by rw [rpow_one_mul_neg_three_halves hx]
          _ = x ^ (1 / 2 : ℝ) := by rw [rpow_one_mul_neg_half hx]
      ring_nf at hpow hsq ⊢
      linear_combination 8 * hpow + (24 * q + 32 * q ^ 2) * hsq
    _ ≤ (8 * (4 * q ^ 2 + 3 * q + 1)) * (x ^ (q - 3 / 2) + x ^ (1 / 2 : ℝ)) := by
      have h1 : 0 ≤ x ^ (q - 3 / 2) := Real.rpow_nonneg hx.le _
      have h2 : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx.le _
      have hle : x ^ (q - 3 / 2) + (4 * q ^ 2 + 3 * q) * x ^ (1 / 2 : ℝ) ≤
          (4 * q ^ 2 + 3 * q + 1) * (x ^ (q - 3 / 2) + x ^ (1 / 2 : ℝ)) := by
        nlinarith [mul_nonneg hC h1, mul_nonneg hC h2]
      have hm := mul_le_mul_of_nonneg_left hle (show 0 ≤ (8 : ℝ) by norm_num)
      ring_nf at hm ⊢
      exact hm

lemma kappaT_W1_bound {q x : ℝ} (hq : 1 < q) (hx : 0 < x)
    (hx1 : x ≤ 1 / 2) (hxq : x ≤ 1 / (2 * (q - 1))) :
    |kappaT q x * kappaW1 x| ≤ 12 * (4 * q - 1) *
      (x ^ (q - 3 / 2) + x ^ (1 / 2 : ℝ)) := by
  have hW := kappaW1_abs_le hx hx1
  have hT := kappaT_abs_est hq hx hx1 hxq
  rw [abs_mul]
  calc
    |kappaT q x| * |kappaW1 x| ≤ (3 * (x ^ (q - 1) + (4 * (q - 1) + 2) * x)) *
        (4 * x ^ (-1 / 2 : ℝ)) := mul_le_mul hT hW (abs_nonneg _) (by positivity)
    _ = 12 * (x ^ (q - 3 / 2) + (4 * (q - 1) + 2) * x ^ (1 / 2 : ℝ)) := by
      have hpow := rpow_mul_neg_half (r := -1 + q) hx
      have hone := rpow_one_mul_neg_half hx
      ring_nf at hpow hone ⊢
      linear_combination 12 * hpow + (48 * q - 24) * hone
    _ ≤ 12 * ((4 * q - 1) * (x ^ (q - 3 / 2) + x ^ (1 / 2 : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have h1 : 0 ≤ x ^ (q - 3 / 2) := Real.rpow_nonneg hx.le _
      have h2 : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx.le _
      have hc : 0 ≤ 4 * (q - 1) + 2 := by linarith
      rw [show (4 * q - 1) * (x ^ (q - 3 / 2) + x ^ (1 / 2 : ℝ)) =
        (x ^ (q - 3 / 2) + (4 * (q - 1) + 2) * x ^ (1 / 2 : ℝ)) +
          (x ^ (1 / 2 : ℝ) + (4 * (q - 1) + 2) * x ^ (q - 3 / 2)) by ring]
      exact le_add_of_nonneg_right (add_nonneg h2 (mul_nonneg hc h1))
    _ = 12 * (4 * q - 1) * (x ^ (q - 3 / 2) + x ^ (1 / 2 : ℝ)) := by ring

lemma kappaC1_bound {q x : ℝ} (hq : 3 / 2 < q) (hx : 0 < x)
    (hx1 : x ≤ 1 / 2) (hxq : x ≤ 1 / (2 * (q - 1))) :
    ‖2 * q / 3 * (kappaT q x * kappaZ x ^ (-3 / 2 : ℝ))‖ ≤
      (8 * q * (4 * q - 1)) * (x ^ (q - 5 / 2) + x ^ (-1 / 2 : ℝ)) := by
  have hq1 : 1 < q := by linarith
  have hH := abs_kappaH_le hq1 hx hx1 hxq
  have hT := kappaT_abs_est hq1 hx hx1 hxq
  have hz := kappaZ_pos hx (by linarith)
  have hZ : |kappaZ x ^ (-3 / 2 : ℝ)| ≤ 4 * x ^ (-3 / 2 : ℝ) := by
    rw [abs_of_nonneg (Real.rpow_nonneg hz.le _),
      show kappaZ x ^ (-3 / 2 : ℝ) = (kappaZ x * √(kappaZ x))⁻¹ from
        rpow_neg_three_halves hz]
    exact inv_kappaZ_sqrt_le hx hx1
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * q / 3)]
  calc
    2 * q / 3 * |kappaT q x * kappaZ x ^ (-3 / 2 : ℝ)| =
        2 * q / 3 * (|kappaT q x| * |kappaZ x ^ (-3 / 2 : ℝ)|) := by rw [abs_mul]
    _ ≤ 2 * q / 3 * ((3 * (x ^ (q - 1) + (4 * (q - 1) + 2) * x)) *
        (4 * x ^ (-3 / 2 : ℝ))) := by gcongr
    _ = 8 * q * (x ^ (q - 5 / 2) + (4 * (q - 1) + 2) * x ^ (-1 / 2 : ℝ)) := by
      have hpow := rpow_mul_neg_three_halves (r := -1 + q) hx
      have hone := rpow_one_mul_neg_three_halves hx
      ring_nf at hpow hone ⊢
      linear_combination 8 * q * hpow + (-16 * q + 32 * q ^ 2) * hone
    _ ≤ (8 * q) * ((4 * q - 1) * (x ^ (q - 5 / 2) + x ^ (-1 / 2 : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h1 : 0 ≤ x ^ (q - 5 / 2) := Real.rpow_nonneg hx.le _
      have h2 : 0 ≤ x ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hx.le _
      have hc : 0 ≤ 4 * (q - 1) + 2 := by linarith
      nlinarith [mul_nonneg hc h1, mul_nonneg hc h2]
    _ = (8 * q * (4 * q - 1)) * (x ^ (q - 5 / 2) + x ^ (-1 / 2 : ℝ)) := by ring



lemma tendsto_left_of_power_bound {q C a : ℝ} {f : ℝ → ℝ} (hq : 3 / 2 < q)
    (ha : 0 < a) (_hC : 0 ≤ C)
    (hbound : ∀ x ∈ Ioo (0 : ℝ) a,
      |f x| ≤ C * (x ^ (q - 3 / 2) + x ^ (1 / 2 : ℝ))) :
    Tendsto f (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_of_abs_le_zero (g := fun x => C * (x ^ (q - 3 / 2) + x ^ (1 / 2 : ℝ)))
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)] with x hx hxa
    exact hbound x ⟨hx, hxa⟩
  · have hc₁ : ContinuousAt (fun x : ℝ => x ^ (q - 3 / 2)) 0 :=
      Real.continuousAt_rpow_const 0 _ (Or.inr (by linarith))
    have hc₂ : ContinuousAt (fun x : ℝ => x ^ (1 / 2 : ℝ)) 0 :=
      Real.continuousAt_rpow_const 0 _ (Or.inr (by norm_num))
    have hc := (hc₁.add hc₂).const_mul C
    have hc' : Tendsto (fun x => C * (x ^ (q - 3 / 2) + x ^ (1 / 2 : ℝ))) (𝓝 0)
        (𝓝 (C * (0 ^ (q - 3 / 2) + 0 ^ (1 / 2 : ℝ)))) := hc
    have hz₁ : (0 : ℝ) ^ (q - 3 / 2) = 0 := Real.zero_rpow (by linarith)
    have hz₂ : (0 : ℝ) ^ (1 / 2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    rw [hz₁, hz₂, add_zero, mul_zero] at hc'
    exact hc'.mono_left inf_le_left

lemma tendsto_right_of_abs_symm {f : ℝ → ℝ}
    (hsymm : ∀ x, |f (1 - x)| = |f x|) (hf : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    Tendsto f (𝓝[<] 1) (𝓝 0) := by
  have hg : Tendsto (fun x : ℝ => 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hc : ContinuousAt (fun x : ℝ => 1 - x) 1 := by fun_prop
      have hc' : Tendsto (fun x : ℝ => 1 - x) (𝓝 1) (𝓝 (1 - 1)) := hc
      change Tendsto (fun x : ℝ => 1 - x) (𝓝 1 ⊓ 𝓟 (Iio 1)) (𝓝 0)
      simpa using hc'.mono_left inf_le_left
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sub_pos.mpr (show x < 1 from hx)
  have h := hf.comp hg
  apply (tendsto_zero_iff_abs_tendsto_zero f).2
  have h' := h.norm
  change Tendsto (fun x => |f x|) (𝓝[<] 1) (𝓝 0)
  simpa only [Real.norm_eq_abs, norm_zero, Function.comp_apply, hsymm] using h'


lemma intervalIntegrable_kappaC1 {q : ℝ} (hq : 3 / 2 < q) :
    IntervalIntegrable (fun x => 2 * q / 3 * (kappaT q x * kappaZ x ^ (-3 / 2 : ℝ)))
      volume 0 1 := by
  let a := min (1 / 2 : ℝ) (1 / (2 * (q - 1)))
  have ha1 : 1 < q := by linarith
  have ha : 0 < a := by
    apply lt_min (by norm_num)
    have : 0 < q - 1 := by linarith
    positivity
  have ha12 : a ≤ 1 / 2 := min_le_left _ _
  apply intervalIntegrable_of_symm_local ha ha12 (continuousOn_kappaC1 q) (kappaC1_symm q)
  apply intervalIntegrable_left_of_bound hq ha (mul_nonneg (by linarith) (by linarith) :
    0 ≤ 8 * q * (4 * q - 1))
  · apply (continuousOn_kappaC1 q).mono
    intro x hx
    exact ⟨hx.1, lt_of_le_of_lt (hx.2.trans ha12) (by norm_num)⟩
  · intro x hx
    apply kappaC1_bound hq hx.1 (hx.2.trans ha12)
    exact hx.2.trans (min_le_right _ _)

lemma tendsto_kappaNum_W0_left {q : ℝ} (hq : 3 / 2 < q) :
    Tendsto (fun x => kappaNum q x * kappaW0 x) (𝓝[>] 0) (𝓝 0) := by
  let a := min (1 / 2 : ℝ) (1 / (2 * q))
  have ha : 0 < a := by
    apply lt_min (by norm_num)
    have : 0 < q - 1 := by linarith
    positivity
  refine tendsto_left_of_power_bound (q := q) (C := 8 * (4 * q ^ 2 + 3 * q + 1))
    (a := a) (f := fun x => kappaNum q x * kappaW0 x) (by linarith) ha
    (by nlinarith [sq_nonneg q]) ?_
  intro x hx
  apply kappaNum_W0_bound (by linarith) hx.1 ((le_of_lt hx.2).trans (min_le_left _ _))
  exact (le_of_lt hx.2).trans (min_le_right _ _)

lemma tendsto_kappaNum_W0_right {q : ℝ} (hq : 3 / 2 < q) :
    Tendsto (fun x => kappaNum q x * kappaW0 x) (𝓝[<] 1) (𝓝 0) :=
  tendsto_right_of_abs_symm (kappaNum_W0_abs_symm q) (tendsto_kappaNum_W0_left hq)

lemma tendsto_kappaT_W1_left {q : ℝ} (hq : 3 / 2 < q) :
    Tendsto (fun x => kappaT q x * kappaW1 x) (𝓝[>] 0) (𝓝 0) := by
  let a := min (1 / 2 : ℝ) (1 / (2 * (q - 1)))
  have ha : 0 < a := by
    apply lt_min (by norm_num)
    have : 0 < q - 1 := by linarith
    positivity
  have hq0 : 0 ≤ q := by linarith
  have hq4 : 0 ≤ 4 * q - 1 := by linarith
  refine tendsto_left_of_power_bound (q := q) (C := 12 * (4 * q - 1))
    (a := a) (f := fun x => kappaT q x * kappaW1 x) hq ha (mul_nonneg (by norm_num) hq4) ?_
  intro x hx
  apply kappaT_W1_bound (by linarith) hx.1 ((le_of_lt hx.2).trans (min_le_left _ _))
  exact (le_of_lt hx.2).trans (min_le_right _ _)

lemma tendsto_kappaT_W1_right {q : ℝ} (hq : 3 / 2 < q) :
    Tendsto (fun x => kappaT q x * kappaW1 x) (𝓝[<] 1) (𝓝 0) :=
  tendsto_right_of_abs_symm (kappaT_W1_abs_symm q) (tendsto_kappaT_W1_left hq)

lemma kappaH'_symm (q x : ℝ) : kappaH' q (1 - x) = kappaH' q x := by
  unfold kappaH'
  simp only [sub_sub_cancel]
  ring

lemma kappaT'_antisymm (q x : ℝ) : kappaT' q (1 - x) = -kappaT' q x := by
  unfold kappaT'
  rw [show kappaT0 (1 - x) = -kappaT0 x by unfold kappaT0; ring,
    kappaH_symm, kappaH'_symm, kappaN_symm]
  ring

lemma kappaC2_symm (q x : ℝ) :
    4 * q / 3 * (kappaT0 (1 - x) * kappaT' q (1 - x) / √(kappaZ (1 - x))) =
      4 * q / 3 * (kappaT0 x * kappaT' q x / √(kappaZ x)) := by
  rw [show kappaT0 (1 - x) = -kappaT0 x by unfold kappaT0; ring,
    kappaT'_antisymm, kappaZ_symm]
  ring

end PlanarMapsGrowthFragmentations.K2
