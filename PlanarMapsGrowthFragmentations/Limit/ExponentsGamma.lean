/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.ExponentsKappaIntegral

/-!
# Gamma evaluation of the symmetric `κ` integral

A polynomial decomposition reduces the symmetric numerator to real Beta integrals.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology intervalIntegral
open scoped ENNReal NNReal Topology

namespace PlanarMapsGrowthFragmentations.K2

/-- The polynomial part of the numerator supported at the left endpoint. -/
noncomputable def kappaF (q x : ℝ) : ℝ :=
  x ^ (q - 2) * ((q - 1) + (4 * q + 2) * x - (36 * q + 24) * x ^ 2 +
    (64 * q + 80) * x ^ 3 - (32 * q + 64) * x ^ 4)

/-- The remaining symmetric polynomial in `Z = x(1-x)`. -/
noncomputable def kappaG (x : ℝ) : ℝ :=
  4 - 80 * kappaZ x + 256 * kappaZ x ^ 2

lemma rpow_pred_two_mul {x q : ℝ} (hx : 0 < x) :
    x ^ (q - 1) = x ^ (q - 2) * x := by
  calc
    x ^ (q - 1) = x ^ ((q - 2) + 1) := by congr 1; ring
    _ = x ^ (q - 2) * x ^ (1 : ℝ) := Real.rpow_add hx _ _
    _ = x ^ (q - 2) * x := by rw [Real.rpow_one]

/-- The decomposition of `T0 · T'` into two reflected powers and a polynomial in `Z`. -/
lemma kappaT0_mul_kappaT' {q x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    kappaT0 x * kappaT' q x = kappaF q x + kappaF q (1 - x) + kappaG x := by
  have hx1' : 0 < 1 - x := by linarith
  unfold kappaT' kappaH kappaH' kappaN kappaF kappaG kappaT0 kappaZ
  rw [rpow_pred_two_mul hx, rpow_pred_two_mul hx1']
  ring

lemma realBeta_eq_interval (a b : ℝ) :
    realBeta a b = ∫ x in (0 : ℝ)..1, x ^ (a - 1) * (1 - x) ^ (b - 1) := by
  rw [realBeta, intervalIntegral.integral_of_le zero_le_one]

lemma realBeta_half : realBeta (1 / 2) (1 / 2) = Real.pi := by
  rw [realBeta_eq_gamma (by norm_num) (by norm_num)]
  norm_num [Real.Gamma_one_half_eq]
  exact Real.mul_self_sqrt Real.pi_pos.le

lemma realBeta_three_halves : realBeta (3 / 2) (3 / 2) = Real.pi / 8 := by
  rw [realBeta_eq_gamma (by norm_num) (by norm_num)]
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  norm_num [Real.Gamma_one_half_eq]
  nlinarith [Real.sq_sqrt Real.pi_pos.le]

lemma realBeta_five_halves : realBeta (5 / 2) (5 / 2) = 3 * Real.pi / 128 := by
  rw [realBeta_eq_gamma (by norm_num) (by norm_num)]
  rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  norm_num [Real.Gamma_one_half_eq]
  nlinarith [Real.sq_sqrt Real.pi_pos.le]


lemma kappaZ_rpow_div_sqrt {x r : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    kappaZ x ^ r / √(kappaZ x) = x ^ (r - 1 / 2) * (1 - x) ^ (r - 1 / 2) := by
  have hx1' : 0 < 1 - x := by linarith
  have hZ := kappaZ_pos hx hx1
  rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hZ.le, ← Real.rpow_add hZ]
  unfold kappaZ
  rw [Real.mul_rpow hx.le hx1'.le]
  congr 1

lemma kappaG_div_sqrt {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    kappaG x / √(kappaZ x) =
      4 * (x ^ ((1 / 2 : ℝ) - 1) * (1 - x) ^ ((1 / 2 : ℝ) - 1)) -
        80 * (x ^ ((3 / 2 : ℝ) - 1) * (1 - x) ^ ((3 / 2 : ℝ) - 1)) +
        256 * (x ^ ((5 / 2 : ℝ) - 1) * (1 - x) ^ ((5 / 2 : ℝ) - 1)) := by
  have h0 := kappaZ_rpow_div_sqrt (r := 0) hx hx1
  have h1 := kappaZ_rpow_div_sqrt (r := 1) hx hx1
  have h2 := kappaZ_rpow_div_sqrt (r := 2) hx hx1
  simp only [Real.rpow_zero, Real.rpow_one, Real.rpow_two] at h0 h1 h2
  unfold kappaG
  calc
    (4 - 80 * kappaZ x + 256 * kappaZ x ^ 2) / √(kappaZ x) =
        4 * (kappaZ x ^ (0 : ℝ) / √(kappaZ x)) -
          80 * (kappaZ x ^ (1 : ℝ) / √(kappaZ x)) +
          256 * (kappaZ x ^ (2 : ℝ) / √(kappaZ x)) := by
      simp only [Real.rpow_zero, Real.rpow_one, Real.rpow_two]
      ring
    _ = _ := by
      simp only [Real.rpow_zero, Real.rpow_one, Real.rpow_two]
      rw [h0, h1, h2]
      norm_num

lemma intervalIntegrable_kappaG_div_sqrt :
    IntervalIntegrable (fun x => kappaG x / √(kappaZ x)) volume 0 1 := by
  have h0 := realBeta_intervalIntegrable (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
  have h1 := realBeta_intervalIntegrable (a := 3 / 2) (b := 3 / 2) (by norm_num) (by norm_num)
  have h2 := realBeta_intervalIntegrable (a := 5 / 2) (b := 5 / 2) (by norm_num) (by norm_num)
  apply ((h0.const_mul 4).sub (h1.const_mul 80) |>.add (h2.const_mul 256)).congr_ae
  filter_upwards [ae_restrict_mem measurableSet_uIoc,
    ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (1 : ℝ))] with x hx hxne
  rw [uIoc_of_le zero_le_one] at hx
  exact (kappaG_div_sqrt hx.1 (lt_of_le_of_ne hx.2 hxne)).symm

/-- The polynomial in `Z` has zero integral against `Z^(-1/2)`. -/
lemma integral_kappaG_div_sqrt :
    ∫ x in (0 : ℝ)..1, kappaG x / √(kappaZ x) = 0 := by
  have h0 := realBeta_intervalIntegrable (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
  have h1 := realBeta_intervalIntegrable (a := 3 / 2) (b := 3 / 2) (by norm_num) (by norm_num)
  have h2 := realBeta_intervalIntegrable (a := 5 / 2) (b := 5 / 2) (by norm_num) (by norm_num)
  calc
    (∫ x in (0 : ℝ)..1, kappaG x / √(kappaZ x)) =
        ∫ x in (0 : ℝ)..1, 4 * (x ^ (1 / 2 - 1 : ℝ) * (1 - x) ^ (1 / 2 - 1 : ℝ)) -
          80 * (x ^ (3 / 2 - 1 : ℝ) * (1 - x) ^ (3 / 2 - 1 : ℝ)) +
          256 * (x ^ (5 / 2 - 1 : ℝ) * (1 - x) ^ (5 / 2 - 1 : ℝ)) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [(volume : Measure ℝ).ae_ne (1 : ℝ)] with x hxne
      intro hx
      rw [uIoc_of_le zero_le_one] at hx
      exact kappaG_div_sqrt hx.1 (lt_of_le_of_ne hx.2 hxne)
    _ = 4 * realBeta (1 / 2) (1 / 2) - 80 * realBeta (3 / 2) (3 / 2) +
        256 * realBeta (5 / 2) (5 / 2) := by
      rw [intervalIntegral.integral_add ((h0.const_mul 4).sub (h1.const_mul 80))
        (h2.const_mul 256), intervalIntegral.integral_sub (h0.const_mul 4)
        (h1.const_mul 80), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        ← realBeta_eq_interval, ← realBeta_eq_interval, ← realBeta_eq_interval]
    _ = 0 := by rw [realBeta_half, realBeta_three_halves, realBeta_five_halves]; ring


/-- The `i`-th Beta-density term in the decomposition of `F`. -/
noncomputable def kappaFTerm (q : ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  x ^ (q - 3 / 2 + (i : ℝ) - 1) * (1 - x) ^ (1 / 2 - 1 : ℝ)

lemma kappaFTerm_intervalIntegrable {q : ℝ} (hq : 3 / 2 < q) (i : ℕ) :
    IntervalIntegrable (kappaFTerm q i) volume 0 1 := by
  apply realBeta_intervalIntegrable
  · positivity
  · norm_num

lemma integral_kappaFTerm (q : ℝ) (i : ℕ) :
    ∫ x in (0 : ℝ)..1, kappaFTerm q i x = realBeta (q - 3 / 2 + (i : ℝ)) (1 / 2) := by
  rw [realBeta_eq_interval]
  rfl

lemma rpow_nat_div_sqrt {q x : ℝ} (i : ℕ) (hx : 0 < x) (hx1 : x < 1) :
    x ^ (q - 2) * x ^ i / √(kappaZ x) = kappaFTerm q i x := by
  have h := kappaZ_rpow_div_sqrt (r := 0) hx hx1
  simp only [Real.rpow_zero] at h
  rw [← Real.rpow_natCast x i]
  unfold kappaFTerm
  calc
    x ^ (q - 2) * x ^ (i : ℝ) / √(kappaZ x) =
        x ^ (q - 2) * x ^ (i : ℝ) * (1 / √(kappaZ x)) := by ring
    _ = x ^ (q - 2) * x ^ (i : ℝ) *
        (x ^ (0 - 1 / 2) * (1 - x) ^ (0 - 1 / 2)) :=
      congrArg (fun z : ℝ => x ^ (q - 2) * x ^ (i : ℝ) * z) h
    _ = _ := by
      rw [show q - 3 / 2 + (i : ℝ) - 1 = (q - 2) + (i : ℝ) + (0 - 1 / 2) by ring,
        show (1 / 2 : ℝ) - 1 = 0 - 1 / 2 by ring, Real.rpow_add hx, Real.rpow_add hx]
      ring

lemma kappaF_div_sqrt {q x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    kappaF q x / √(kappaZ x) =
      (q - 1) * kappaFTerm q 0 x + (4 * q + 2) * kappaFTerm q 1 x -
        (36 * q + 24) * kappaFTerm q 2 x + (64 * q + 80) * kappaFTerm q 3 x -
        (32 * q + 64) * kappaFTerm q 4 x := by
  have h0 := rpow_nat_div_sqrt (q := q) 0 hx hx1
  have h1 := rpow_nat_div_sqrt (q := q) 1 hx hx1
  have h2 := rpow_nat_div_sqrt (q := q) 2 hx hx1
  have h3 := rpow_nat_div_sqrt (q := q) 3 hx hx1
  have h4 := rpow_nat_div_sqrt (q := q) 4 hx hx1
  unfold kappaF
  linear_combination (q - 1) * h0 + (4 * q + 2) * h1 -
    (36 * q + 24) * h2 + (64 * q + 80) * h3 - (32 * q + 64) * h4

lemma intervalIntegrable_kappaF_div_sqrt {q : ℝ} (hq : 3 / 2 < q) :
    IntervalIntegrable (fun x => kappaF q x / √(kappaZ x)) volume 0 1 := by
  have h0 := (kappaFTerm_intervalIntegrable hq 0).const_mul (q - 1)
  have h1 := (kappaFTerm_intervalIntegrable hq 1).const_mul (4 * q + 2)
  have h2 := (kappaFTerm_intervalIntegrable hq 2).const_mul (36 * q + 24)
  have h3 := (kappaFTerm_intervalIntegrable hq 3).const_mul (64 * q + 80)
  have h4 := (kappaFTerm_intervalIntegrable hq 4).const_mul (32 * q + 64)
  apply ((((h0.add h1).sub h2).add h3).sub h4).congr_ae
  filter_upwards [ae_restrict_mem measurableSet_uIoc,
    ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (1 : ℝ))] with x hx hxne
  rw [uIoc_of_le zero_le_one] at hx
  exact (kappaF_div_sqrt hx.1 (lt_of_le_of_ne hx.2 hxne)).symm


/-- The integral of the left power part is one rational multiple of the base Beta value. -/
lemma integral_kappaF_div_sqrt {q : ℝ} (hq : 3 / 2 < q) :
    ∫ x in (0 : ℝ)..1, kappaF q x / √(kappaZ x) =
      (q - 2) * (q - 3) / q * realBeta (q - 3 / 2) (1 / 2) := by
  have h0 := (kappaFTerm_intervalIntegrable hq 0).const_mul (q - 1)
  have h1 := (kappaFTerm_intervalIntegrable hq 1).const_mul (4 * q + 2)
  have h2 := (kappaFTerm_intervalIntegrable hq 2).const_mul (36 * q + 24)
  have h3 := (kappaFTerm_intervalIntegrable hq 3).const_mul (64 * q + 80)
  have h4 := (kappaFTerm_intervalIntegrable hq 4).const_mul (32 * q + 64)
  calc
    (∫ x in (0 : ℝ)..1, kappaF q x / √(kappaZ x)) =
        ∫ x in (0 : ℝ)..1, (q - 1) * kappaFTerm q 0 x +
          (4 * q + 2) * kappaFTerm q 1 x - (36 * q + 24) * kappaFTerm q 2 x +
          (64 * q + 80) * kappaFTerm q 3 x - (32 * q + 64) * kappaFTerm q 4 x := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [(volume : Measure ℝ).ae_ne (1 : ℝ)] with x hxne
      intro hx
      rw [uIoc_of_le zero_le_one] at hx
      exact kappaF_div_sqrt hx.1 (lt_of_le_of_ne hx.2 hxne)
    _ = (q - 1) * realBeta (q - 3 / 2 + (0 : ℕ)) (1 / 2) +
        (4 * q + 2) * realBeta (q - 3 / 2 + (1 : ℕ)) (1 / 2) -
        (36 * q + 24) * realBeta (q - 3 / 2 + (2 : ℕ)) (1 / 2) +
        (64 * q + 80) * realBeta (q - 3 / 2 + (3 : ℕ)) (1 / 2) -
        (32 * q + 64) * realBeta (q - 3 / 2 + (4 : ℕ)) (1 / 2) := by
      rw [intervalIntegral.integral_sub (((h0.add h1).sub h2).add h3) h4,
        intervalIntegral.integral_add ((h0.add h1).sub h2) h3,
        intervalIntegral.integral_sub (h0.add h1) h2,
        intervalIntegral.integral_add h0 h1,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_kappaFTerm, integral_kappaFTerm,
        integral_kappaFTerm, integral_kappaFTerm, integral_kappaFTerm]
    _ = (q - 2) * (q - 3) / q * realBeta (q - 3 / 2) (1 / 2) := by
      have e1 : realBeta (q - 3 / 2 + (1 : ℕ)) (1 / 2) =
          (q - 3 / 2) / (q - 1) * realBeta (q - 3 / 2) (1 / 2) := by
        norm_num only [Nat.cast_one]
        convert realBeta_add_one_right (a := q - 3 / 2) (b := 1 / 2)
          (by linarith) (by norm_num) using 1
        ring_nf
      have e2 : realBeta (q - 3 / 2 + (2 : ℕ)) (1 / 2) =
          (q - 1 / 2) / q * realBeta (q - 3 / 2 + (1 : ℕ)) (1 / 2) := by
        norm_num only [Nat.cast_ofNat, Nat.cast_one]
        convert realBeta_add_one_right (a := q - 3 / 2 + 1) (b := 1 / 2)
          (by linarith) (by norm_num) using 1 <;> ring_nf
      have e3 : realBeta (q - 3 / 2 + (3 : ℕ)) (1 / 2) =
          (q + 1 / 2) / (q + 1) * realBeta (q - 3 / 2 + (2 : ℕ)) (1 / 2) := by
        norm_num only [Nat.cast_ofNat]
        convert realBeta_add_one_right (a := q - 3 / 2 + 2) (b := 1 / 2)
          (by linarith) (by norm_num) using 1 <;> ring_nf
      have e4 : realBeta (q - 3 / 2 + (4 : ℕ)) (1 / 2) =
          (q + 3 / 2) / (q + 2) * realBeta (q - 3 / 2 + (3 : ℕ)) (1 / 2) := by
        norm_num only [Nat.cast_ofNat]
        convert realBeta_add_one_right (a := q - 3 / 2 + 3) (b := 1 / 2)
          (by linarith) (by norm_num) using 1 <;> ring_nf
      rw [e4, e3, e2, e1]
      norm_num only [Nat.cast_zero, add_zero]
      have hq0 : q ≠ 0 := by linarith
      have hq1 : q - 1 ≠ 0 := by linarith
      have hqp1 : q + 1 ≠ 0 := by linarith
      have hqp2 : q + 2 ≠ 0 := by linarith
      field_simp [hq0, hq1, hqp1, hqp2]
      ring

lemma intervalIntegrable_kappaF_reflect_div_sqrt {q : ℝ} (hq : 3 / 2 < q) :
    IntervalIntegrable (fun x => kappaF q (1 - x) / √(kappaZ x)) volume 0 1 := by
  have h := ((intervalIntegrable_kappaF_div_sqrt hq).comp_sub_left 1).symm
  norm_num only [sub_zero, sub_self] at h
  apply h.congr_ae
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  rw [kappaZ_symm]

lemma integral_kappaF_reflect_div_sqrt (q : ℝ) :
    ∫ x in (0 : ℝ)..1, kappaF q (1 - x) / √(kappaZ x) =
      ∫ x in (0 : ℝ)..1, kappaF q x / √(kappaZ x) := by
  calc
    (∫ x in (0 : ℝ)..1, kappaF q (1 - x) / √(kappaZ x)) =
        ∫ x in (0 : ℝ)..1, (fun y => kappaF q y / √(kappaZ y)) (1 - x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp only
      rw [kappaZ_symm]
    _ = _ := by
      simpa only [sub_zero, sub_self] using
        (intervalIntegral.integral_comp_sub_left
          (fun y => kappaF q y / √(kappaZ y)) (a := (0 : ℝ)) (b := 1) 1)


lemma integral_kappaC2_eq_beta {q : ℝ} (hq : 3 / 2 < q) :
    ∫ x in (0 : ℝ)..1, 4 * q / 3 * (kappaT0 x * kappaT' q x / √(kappaZ x)) =
      8 * q / 3 * ((q - 2) * (q - 3) / q * realBeta (q - 3 / 2) (1 / 2)) := by
  have hF := intervalIntegrable_kappaF_div_sqrt hq
  have hFr := intervalIntegrable_kappaF_reflect_div_sqrt hq
  have hG := intervalIntegrable_kappaG_div_sqrt
  calc
    (∫ x in (0 : ℝ)..1, 4 * q / 3 * (kappaT0 x * kappaT' q x / √(kappaZ x))) =
        ∫ x in (0 : ℝ)..1, 4 * q / 3 * (kappaF q x / √(kappaZ x) +
          kappaF q (1 - x) / √(kappaZ x) + kappaG x / √(kappaZ x)) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [(volume : Measure ℝ).ae_ne (0 : ℝ),
        (volume : Measure ℝ).ae_ne (1 : ℝ)] with x hx0 hx1
      intro hx
      rw [uIoc_of_le zero_le_one] at hx
      have hx0' : 0 < x := hx.1
      have hx1' : x < 1 := lt_of_le_of_ne hx.2 hx1
      rw [kappaT0_mul_kappaT' hx0' hx1']
      ring
    _ = 4 * q / 3 * ((∫ x in (0 : ℝ)..1, kappaF q x / √(kappaZ x)) +
        (∫ x in (0 : ℝ)..1, kappaF q (1 - x) / √(kappaZ x)) +
        ∫ x in (0 : ℝ)..1, kappaG x / √(kappaZ x)) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hF.add hFr) hG,
        intervalIntegral.integral_add hF hFr]
    _ = 8 * q / 3 * (∫ x in (0 : ℝ)..1, kappaF q x / √(kappaZ x)) := by
      rw [integral_kappaF_reflect_div_sqrt, integral_kappaG_div_sqrt]
      ring
    _ = _ := by rw [integral_kappaF_div_sqrt hq]

lemma one_div_Gamma_shift {q : ℝ} (hq : 3 / 2 < q) :
    (q - 2) * (q - 3) / Real.Gamma (q - 1) = 1 / Real.Gamma (q - 3) := by
  by_cases hq2 : q = 2
  · subst q
    have hzero : Real.Gamma ((2 : ℝ) - 3) = 0 := by
      convert Real.Gamma_neg_nat_eq_zero 1 using 1
      norm_num
    rw [hzero]
    norm_num
  by_cases hq3 : q = 3
  · subst q
    norm_num [Real.Gamma_zero]
  have h3 := Real.Gamma_add_one (s := q - 3) (by intro h; exact hq3 (by linarith))
  have h2 := Real.Gamma_add_one (s := q - 2) (by intro h; exact hq2 (by linarith))
  rw [show q - 3 + 1 = q - 2 by ring] at h3
  rw [show q - 2 + 1 = q - 1 by ring] at h2
  have hg : Real.Gamma (q - 3) ≠ 0 := by
    apply Real.Gamma_ne_zero
    intro m hm
    have hm1 : m ≤ 1 := by
      by_contra h
      have hm2 : 2 ≤ m := by omega
      have hm2' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      nlinarith
    interval_cases m
    · norm_num at hm
      exact hq3 (by linarith)
    · norm_num at hm
      exact hq2 (by linarith)
  rw [h2, h3]
  field_simp [hg, hq2, hq3]

/-- The symmetric numerator has the closed Gamma evaluation from the determination of `κ`. -/
lemma integral_kappaSym_eq_gamma {q : ℝ} (hq : 3 / 2 < q) :
    ∫ x in (0 : ℝ)..1, kappaSym q x =
      8 / 3 * √Real.pi * Real.Gamma (q - 3 / 2) / Real.Gamma (q - 3) := by
  rw [integral_kappaSym_eq_C2 hq, integral_kappaC2_eq_beta hq,
    realBeta_eq_gamma (by linarith) (by norm_num),
    show q - 3 / 2 + 1 / 2 = q - 1 by ring, Real.Gamma_one_half_eq]
  have hq0 : q ≠ 0 := by linarith
  have hg1 : Real.Gamma (q - 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  calc
    8 * q / 3 * ((q - 2) * (q - 3) / q *
        (Real.Gamma (q - 3 / 2) * √Real.pi / Real.Gamma (q - 1))) =
        8 / 3 * √Real.pi * Real.Gamma (q - 3 / 2) *
          ((q - 2) * (q - 3) / Real.Gamma (q - 1)) := by
      field_simp [hq0, hg1]
    _ = _ := by rw [one_div_Gamma_shift hq]; ring

end PlanarMapsGrowthFragmentations.K2
