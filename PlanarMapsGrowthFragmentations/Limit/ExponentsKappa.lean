/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PlanarMapsGrowthFragmentations.Limit.ExponentsDrift

/-!
# Primitives and real Beta integrals for `κ`

The symmetric numerator and the two primitives used in its integration by parts.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology intervalIntegral
open scoped ENNReal NNReal Topology

open MeasureTheory ProbabilityTheory Filter Set Topology intervalIntegral
open scoped ENNReal NNReal Topology
namespace PlanarMapsGrowthFragmentations.K2

lemma abs_exp_rpow_remainder_general {x q : ℝ} (hx : 1 / 2 ≤ x) (hx1 : x ≤ 1)
    (hq : |q * Real.log x| ≤ 1) :
    |x ^ q - 1 - q * Real.log x| ≤ 4 * q ^ 2 * (1 - x) ^ 2 := by
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_def_of_pos hx0]
  calc
    |Real.exp (Real.log x * q) - 1 - q * Real.log x| =
        |Real.exp (q * Real.log x) - 1 - q * Real.log x| := by ring_nf
    _ ≤ (q * Real.log x) ^ 2 := Real.abs_exp_sub_one_sub_id_le hq
    _ ≤ 4 * q ^ 2 * (1 - x) ^ 2 := by
      have hlog := abs_log_le_two_sub hx hx1
      have habs : |q * Real.log x| ≤ 2 * |q| * (1 - x) := by
        rw [abs_mul]
        calc
          |q| * |Real.log x| ≤ |q| * (2 * (1 - x)) :=
            mul_le_mul_of_nonneg_left hlog (abs_nonneg _)
          _ = 2 * |q| * (1 - x) := by ring
      have hs := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 habs
      calc
        (q * Real.log x) ^ 2 = |q * Real.log x| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * |q| * (1 - x)) ^ 2 := hs
        _ = 4 * q ^ 2 * (1 - x) ^ 2 := by simp only [mul_pow, sq_abs]; ring

lemma abs_psi_remainder_general {x q : ℝ} (hx : 1 / 2 ≤ x) (hx1 : x ≤ 1)
    (hq : |q * Real.log x| ≤ 1) :
    |x ^ q - 1 + q * (1 - x)| ≤ (4 * q ^ 2 + 2 * |q|) * (1 - x) ^ 2 := by
  calc
    |x ^ q - 1 + q * (1 - x)| =
        |(x ^ q - 1 - q * Real.log x) + q * (1 - x + Real.log x)| := by ring_nf
    _ ≤ |x ^ q - 1 - q * Real.log x| + |q * (1 - x + Real.log x)| := abs_add_le _ _
    _ = |x ^ q - 1 - q * Real.log x| + |q| * |1 - x + Real.log x| := by
      rw [abs_mul]
    _ ≤ 4 * q ^ 2 * (1 - x) ^ 2 + |q| * (2 * (1 - x) ^ 2) := by
      exact add_le_add (abs_exp_rpow_remainder_general hx hx1 hq)
        (mul_le_mul_of_nonneg_left (abs_one_sub_add_log_le hx hx1) (abs_nonneg _))
    _ = (4 * q ^ 2 + 2 * |q|) * (1 - x) ^ 2 := by ring

noncomputable def kappaNum (q x : ℝ) : ℝ := x ^ q + (1 - x) ^ q - 1 + q * x * (1 - x)
noncomputable def kappaSym (q x : ℝ) : ℝ :=
  kappaNum q x * (x * (1 - x)) ^ (-5 / 2 : ℝ)

lemma kappaNum_symm (q x : ℝ) : kappaNum q (1 - x) = kappaNum q x := by
  unfold kappaNum
  simp only [sub_sub_cancel]
  ring

lemma kappaSym_symm (q x : ℝ) : kappaSym q (1 - x) = kappaSym q x := by
  unfold kappaSym
  rw [kappaNum_symm]
  congr 2
  ring

noncomputable def realBeta (a b : ℝ) : ℝ := ∫ x in Ioc (0 : ℝ) 1,
  x ^ (a - 1 : ℝ) * (1 - x) ^ (b - 1 : ℝ)

lemma realBeta_intervalIntegrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun x => x ^ (a - 1 : ℝ) * (1 - x) ^ (b - 1 : ℝ)) volume 0 1 := by
  have hleft : IntervalIntegrable
      (fun x => x ^ (a - 1 : ℝ) * (1 - x) ^ (b - 1 : ℝ)) volume 0 (1 / 2) := by
    apply (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 / 2)
      (r := a - 1) (by linarith)).mul_continuousOn
    apply (continuousOn_const.sub continuousOn_id).rpow_const
    intro x hx
    left
    change 1 - x ≠ 0
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
    linarith [hx.2]
  have hright : IntervalIntegrable
      (fun x => x ^ (a - 1 : ℝ) * (1 - x) ^ (b - 1 : ℝ)) volume (1 / 2) 1 := by
    apply (intervalIntegrable_one_sub_rpow (a := 1 / 2) (b := 1)
      (r := b - 1) (by linarith)).continuousOn_mul
    apply continuousOn_id.rpow_const
    intro x hx
    left
    change x ≠ 0
    rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
    linarith [hx.1]
  exact hleft.trans hright

lemma realBeta_eq_complex_re {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    realBeta a b = (Complex.betaIntegral (a : ℂ) (b : ℂ)).re := by
  rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one, realBeta]
  calc
    (∫ x in Ioc (0 : ℝ) 1, x ^ (a - 1 : ℝ) * (1 - x) ^ (b - 1 : ℝ)) =
        ∫ x in Ioc (0 : ℝ) 1, RCLike.re ((x : ℂ) ^ ((a : ℂ) - 1) *
          (1 - (x : ℂ)) ^ ((b : ℂ) - 1)) := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      norm_cast
      rw [← Complex.ofReal_cpow hx.1.le (a - 1 : ℝ),
        ← Complex.ofReal_cpow (show 0 ≤ 1 - x by linarith [hx.2]) (b - 1 : ℝ)]
      norm_cast
    _ = (∫ x in Ioc (0 : ℝ) 1, (x : ℂ) ^ ((a : ℂ) - 1) *
          (1 - (x : ℂ)) ^ ((b : ℂ) - 1)).re :=
      integral_re ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (Complex.betaIntegral_convergent (u := (a : ℂ)) (v := (b : ℂ))
          (by simpa using ha) (by simpa using hb)))

lemma realBeta_eq_gamma {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    realBeta a b = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  rw [realBeta_eq_complex_re ha hb, Complex.betaIntegral_eq_Gamma_mul_div _ _ ha hb]
  simp only [Complex.Gamma_ofReal, ← Complex.ofReal_add, ← Complex.ofReal_div,
    ← Complex.ofReal_mul, Complex.ofReal_re]

lemma realBeta_symm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : realBeta b a = realBeta a b := by
  rw [realBeta_eq_gamma hb ha, realBeta_eq_gamma ha hb]
  rw [add_comm b a]
  ring

lemma realBeta_add_one_right {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    realBeta (a + 1) b = a / (a + b) * realBeta a b := by
  have hpos : 0 < a + b := add_pos ha hb
  have hga := (Real.Gamma_pos_of_pos ha).ne'
  have hgab := (Real.Gamma_pos_of_pos hpos).ne'
  rw [realBeta_eq_gamma (by linarith) hb, realBeta_eq_gamma ha hb,
    show a + 1 + b = (a + b) + 1 by ring, Real.Gamma_add_one ha.ne',
    Real.Gamma_add_one hpos.ne']
  field_simp

lemma realBeta_add_one_left {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    realBeta a (b + 1) = b / (a + b) * realBeta a b := by
  calc
    realBeta a (b + 1) = realBeta (b + 1) a := (realBeta_symm ha (by linarith)).symm
    _ = b / (b + a) * realBeta b a := realBeta_add_one_right hb ha
    _ = b / (a + b) * realBeta a b := by rw [add_comm b a, realBeta_symm hb ha]

lemma continuousOn_kappaSym (q : ℝ) : ContinuousOn (kappaSym q) (Ioo (0 : ℝ) 1) := by
  apply continuousOn_of_forall_continuousAt
  intro x hx
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have hxp : x ≠ 0 ∨ 0 ≤ q := Or.inl hx0.ne'
  have h1p : 1 - x ≠ 0 ∨ 0 ≤ q := Or.inl (by positivity)
  have hprod : x * (1 - x) ≠ 0 ∨ 0 ≤ (-5 / 2 : ℝ) := Or.inl (mul_ne_zero hx0.ne' (by positivity))
  unfold kappaSym kappaNum
  fun_prop

lemma q_log_le_one_of_near_one {q x : ℝ} (hq : 1 / 2 < q)
    (ha : 1 - 1 / (2 * q) ≤ x) (hx : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    |q * Real.log x| ≤ 1 := by
  rw [abs_mul, abs_of_pos (by linarith : 0 < q)]
  calc
    q * |Real.log x| ≤ q * (2 * (1 - x)) :=
      mul_le_mul_of_nonneg_left (abs_log_le_two_sub hx hx1) (by positivity)
    _ ≤ q * (2 * (1 / (2 * q))) := by
      gcongr
      linarith
    _ = 1 := by field_simp

lemma intervalIntegrable_kappaSym_half_right {q : ℝ} (hq : 3 / 2 < q) :
    IntervalIntegrable (kappaSym q) volume (1 - 1 / (2 * q)) 1 := by
  let a := 1 - 1 / (2 * q)
  have hq0 : 0 < q := by linarith
  have ha : 1 / 2 ≤ a := by
    dsimp [a]
    have : 1 / (2 * q) ≤ 1 / 2 := by
      apply (div_le_iff₀ (by positivity)).2
      nlinarith
    linarith
  have ha1 : a < 1 := by
    dsimp [a]
    have : 0 < 1 / (2 * q) := by positivity
    linarith
  have hC : IntervalIntegrable (fun x =>
      (4 * q ^ 2 + 2 * |q|) * ((x * (1 - x)) ^ (-5 / 2 : ℝ) * (1 - x) ^ 2)) volume a 1 :=
    ((integrable_nu_iff (fun x => (1 - x) ^ 2)).1 integrable_sq_nu).const_mul _ |>.mono_set
      (by rw [uIcc_of_le (by linarith : a ≤ 1), uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
          exact Icc_subset_Icc ha le_rfl)
  have hrem : IntervalIntegrable
      (fun x => (x * (1 - x)) ^ (-5 / 2 : ℝ) * (x ^ q - 1 + q * (1 - x))) volume a 1 := by
    apply hC.mono_fun
    · fun_prop
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
    rw [uIoc_of_le (by linarith : a ≤ 1)] at hx
    have hx0 : 1 / 2 ≤ x := ha.trans hx.1.le
    have hx1 : x ≤ 1 := hx.2
    have hw : 0 ≤ (x * (1 - x)) ^ (-5 / 2 : ℝ) := by
      apply Real.rpow_nonneg
      have : 0 < x := by linarith
      positivity
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg hw]
    rw [abs_of_nonneg (by positivity : 0 ≤ 4 * q ^ 2 + 2 * |q|),
      abs_of_nonneg (sq_nonneg (1 - x))]
    calc
      (x * (1 - x)) ^ (-5 / 2 : ℝ) * |x ^ q - 1 + q * (1 - x)| ≤
          (x * (1 - x)) ^ (-5 / 2 : ℝ) *
            ((4 * q ^ 2 + 2 * |q|) * (1 - x) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (abs_psi_remainder_general hx0 hx1
            (q_log_le_one_of_near_one (by linarith) hx.1.le hx0 hx1)) hw
      _ = (4 * q ^ 2 + 2 * |q|) *
          ((x * (1 - x)) ^ (-5 / 2 : ℝ) * (1 - x) ^ 2) := by ring
  have htail : IntervalIntegrable
      (fun x => (x * (1 - x)) ^ (-5 / 2 : ℝ) * (1 - x) ^ q) volume a 1 :=
    (intervalIntegrable_weighted_tail hq).mono_set
      (by rw [uIcc_of_le (by linarith : a ≤ 1), uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
          exact Icc_subset_Icc ha le_rfl)
  have hsq : IntervalIntegrable
      (fun x => q * ((x * (1 - x)) ^ (-5 / 2 : ℝ) * (1 - x) ^ 2)) volume a 1 :=
    ((integrable_nu_iff (fun x => (1 - x) ^ 2)).1 integrable_sq_nu).const_mul q |>.mono_set
      (by rw [uIcc_of_le (by linarith : a ≤ 1), uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
          exact Icc_subset_Icc ha le_rfl)
  have hadd := (hrem.add htail).sub hsq
  apply hadd.congr_ae
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  unfold kappaSym kappaNum
  ring

lemma intervalIntegrable_kappaSym_half {q : ℝ} (hq : 3 / 2 < q) :
    IntervalIntegrable (kappaSym q) volume (1 / 2) 1 := by
  have hinv : 1 / (2 * q) ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith
  have ha : (1 / 2 : ℝ) ≤ 1 - 1 / (2 * q) := by linarith
  have ha1 : 1 - 1 / (2 * q) < (1 : ℝ) := by
    have : 0 < 1 / (2 * q) := by positivity
    linarith
  have hright := intervalIntegrable_kappaSym_half_right hq
  have hleft : IntervalIntegrable (kappaSym q) volume (1 / 2) (1 - 1 / (2 * q)) := by
    have hc : ContinuousOn (kappaSym q) (uIcc (1 / 2 : ℝ) (1 - 1 / (2 * q))) := by
      apply (continuousOn_kappaSym q).mono
      intro x hx
      rw [uIcc_of_le (by linarith : (1 / 2 : ℝ) ≤ 1 - 1 / (2 * q))] at hx
      exact ⟨by linarith [hx.1], by linarith [hx.2, ha1]⟩
    exact hc.intervalIntegrable
  exact hleft.trans hright

lemma intervalIntegrable_kappaSym {q : ℝ} (hq : 3 / 2 < q) :
    IntervalIntegrable (kappaSym q) volume 0 1 := by
  have hr := intervalIntegrable_kappaSym_half hq
  have hl0 := hr.comp_sub_left 1
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (1 : ℝ) - 1 = 0 by norm_num] at hl0
  have hl0' : IntervalIntegrable (fun x => kappaSym q (1 - x)) volume 0 (1 / 2) := hl0.symm
  have hl : IntervalIntegrable (kappaSym q) volume 0 (1 / 2) := by
    apply hl0'.congr_ae
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
    exact kappaSym_symm q x
  exact hl.trans hr

noncomputable def kappaZ (x : ℝ) : ℝ := x * (1 - x)
noncomputable def kappaT0 (x : ℝ) : ℝ := 2 * x - 1
noncomputable def kappaN (x : ℝ) : ℝ := 1 + 8 * kappaZ x
noncomputable def kappaH (q x : ℝ) : ℝ := x ^ (q - 1) - (1 - x) ^ (q - 1) - kappaT0 x
noncomputable def kappaH' (q x : ℝ) : ℝ :=
  (q - 1) * (x ^ (q - 2) + (1 - x) ^ (q - 2)) - 2
noncomputable def kappaT (q x : ℝ) : ℝ := kappaT0 x * kappaH q x * kappaN x
noncomputable def kappaT' (q x : ℝ) : ℝ :=
  2 * kappaH q x * kappaN x + kappaT0 x * kappaH' q x * kappaN x -
    8 * (kappaT0 x) ^ 2 * kappaH q x
noncomputable def kappaW0 (x : ℝ) : ℝ :=
  kappaT0 x * kappaN x / (3 / 2 * (kappaZ x * √(kappaZ x)))
noncomputable def kappaW1 (x : ℝ) : ℝ := 2 * kappaT0 x / √(kappaZ x)

lemma rpow_neg_three_halves {z : ℝ} (hz : 0 < z) :
    z ^ (-3 / 2 : ℝ) = (z * √z)⁻¹ := by
  rw [show -3 / 2 = -(1 + 1 / 2 : ℝ) by norm_num, Real.rpow_neg hz.le,
    Real.rpow_add hz]
  simp only [Real.rpow_one, Real.sqrt_eq_rpow]

lemma hasDerivAt_kappaZ (x : ℝ) : HasDerivAt kappaZ (-kappaT0 x) x := by
  unfold kappaZ kappaT0
  convert (hasDerivAt_id x).mul ((hasDerivAt_const x 1).sub (hasDerivAt_id x)) using 1
  · funext y
    rfl
  · simp only [id_eq, Pi.sub_apply]
    ring

lemma hasDerivAt_kappaT0 (x : ℝ) : HasDerivAt kappaT0 2 x := by
  unfold kappaT0
  simpa using (hasDerivAt_const x 2).mul (hasDerivAt_id x) |>.sub_const 1

lemma hasDerivAt_kappaN (x : ℝ) : HasDerivAt kappaN (-8 * kappaT0 x) x := by
  have h := (hasDerivAt_const x 1).add ((hasDerivAt_kappaZ x).const_mul 8)
  unfold kappaN
  convert h using 1 ; ring

lemma hasDerivAt_kappaNum {q x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    HasDerivAt (kappaNum q) (q * kappaH q x) x := by
  have h₁ : HasDerivAt (fun x : ℝ => x ^ q) (q * x ^ (q - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hbase := (hasDerivAt_const x 1).sub (hasDerivAt_id x)
  have h₂ : HasDerivAt (fun x : ℝ => (1 - x) ^ q) (-q * (1 - x) ^ (q - 1)) x := by
    have hc := (Real.hasDerivAt_rpow_const (x := 1 - x) (p := q)
      (Or.inl (by linarith : 1 - x ≠ 0))).comp x hbase
    convert hc using 1
    · funext y
      simp
    · ring
  unfold kappaNum kappaH
  convert (h₁.add h₂).sub_const 1 |>.add
    (((hasDerivAt_const x q).mul (hasDerivAt_id x)).mul ((hasDerivAt_const x 1).sub
      (hasDerivAt_id x))) using 1
  · funext y
    simp only [id_eq, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  · simp only [id_eq, kappaT0, Pi.sub_apply, Pi.mul_apply]
    ring

lemma hasDerivAt_kappaH {q x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    HasDerivAt (kappaH q) (kappaH' q x) x := by
  have h₁ : HasDerivAt (fun x : ℝ => x ^ (q - 1)) ((q - 1) * x ^ (q - 2)) x := by
    convert Real.hasDerivAt_rpow_const (x := x) (p := q - 1) (Or.inl hx.ne') using 1 ; ring
  have hbase := (hasDerivAt_const x 1).sub (hasDerivAt_id x)
  have h₂ : HasDerivAt (fun x : ℝ => (1 - x) ^ (q - 1))
      (-(q - 1) * (1 - x) ^ (q - 2)) x := by
    have hc := (Real.hasDerivAt_rpow_const (x := 1 - x) (p := q - 1)
      (Or.inl (by linarith : 1 - x ≠ 0))).comp x hbase
    convert hc using 1
    · funext y
      simp
    · ring
  have h := (h₁.sub h₂).sub (hasDerivAt_kappaT0 x)
  unfold kappaH kappaH'
  convert h using 1 ; ring

lemma hasDerivAt_kappaT {q x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    HasDerivAt (kappaT q) (kappaT' q x) x := by
  have h := ((hasDerivAt_kappaT0 x).mul (hasDerivAt_kappaH (q := q) hx hx1)).mul
    (hasDerivAt_kappaN x)
  unfold kappaT kappaT'
  convert h using 1
  simp only [Pi.mul_apply]
  ring

lemma hasDerivAt_kappaW0 {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    HasDerivAt kappaW0 ((kappaZ x) ^ (-5 / 2 : ℝ)) x := by
  have hz : 0 < kappaZ x := mul_pos hx (by linarith)
  have hs : √(kappaZ x) ≠ 0 := (Real.sqrt_pos.2 hz).ne'
  have hsqrt := (hasDerivAt_kappaZ x).sqrt hz.ne'
  have hnum := (hasDerivAt_kappaT0 x).mul (hasDerivAt_kappaN x)
  have hden := (hasDerivAt_kappaZ x).mul hsqrt |>.const_mul (3 / 2)
  have h := hnum.div hden (mul_ne_zero (by norm_num) (mul_ne_zero hz.ne' hs))
  unfold kappaW0
  convert h using 1
  rw [rpow_neg_five_halves hz]
  have hz' := hasDerivAt_kappaZ x
  simp only [kappaZ, kappaN, kappaT0, Pi.mul_apply] at *
  have hsquare := Real.sq_sqrt hz.le
  field_simp [hz.ne', hs]
  ring_nf at hsquare ⊢
  rw [hsquare]
  ring

lemma hasDerivAt_kappaW1 {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    HasDerivAt kappaW1 ((kappaZ x) ^ (-3 / 2 : ℝ)) x := by
  have hz : 0 < kappaZ x := mul_pos hx (by linarith)
  have hs : √(kappaZ x) ≠ 0 := (Real.sqrt_pos.2 hz).ne'
  have hsqrt := (hasDerivAt_kappaZ x).sqrt hz.ne'
  have h := ((hasDerivAt_kappaT0 x).const_mul 2).div hsqrt hs
  unfold kappaW1
  convert h using 1
  rw [rpow_neg_three_halves hz]
  have hz' := hasDerivAt_kappaZ x
  simp only [kappaZ, kappaT0] at *
  have hsquare := Real.sq_sqrt hz.le
  field_simp [hz.ne', hs]
  ring_nf at hsquare ⊢
  rw [hsquare]
  ring

lemma first_correction_identity (q x : ℝ) (hz : 0 < kappaZ x) :
    q * kappaH q x * kappaW0 x = 2 * q / 3 * (kappaT q x * kappaZ x ^ (-3 / 2 : ℝ)) := by
  rw [rpow_neg_three_halves hz]
  unfold kappaW0 kappaT kappaZ
  field_simp

end PlanarMapsGrowthFragmentations.K2
