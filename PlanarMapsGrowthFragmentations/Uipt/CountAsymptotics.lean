/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Enumeration
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.Positivity

/-!
# Fixed-perimeter triangulation count asymptotics

The Stirling estimates for the even and odd subsequences are adapted from the pinned
`PercolationLooptrees.Proofs.Shared.Enumeration` module.
-/

@[expose] public section

open Filter Topology Asymptotics
open scoped Real Nat

namespace PlanarMapsGrowthFragmentations
namespace UIPT

private noncomputable def rc : ℝ := 1 / Real.sqrt 432

private lemma nat_mul_atTop (a : ℕ) (ha : 0 < a) :
    Tendsto (fun k : ℕ => a * k) atTop atTop :=
  tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k ha) tendsto_id

private lemma nat_mul_add_atTop (a b : ℕ) (ha : 0 < a) :
    Tendsto (fun k : ℕ => a * k + b) atTop atTop :=
  tendsto_atTop_mono (fun k => Nat.le_add_right (a * k) b) (nat_mul_atTop a ha)

private lemma linear_ratio (a b : ℕ) (ha : 0 < a) :
    Tendsto (fun k : ℕ => ((a * k + b : ℕ) : ℝ) / (a * k : ℝ)) atTop (𝓝 1) := by
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  convert tendsto_add_mul_div_add_mul_atTop_nhds (b : ℝ) 0 (a : ℝ) haR using 1
  · ext k
    push_cast
    ring
  · rw [div_self haR]

private lemma linear_isEquivalent (a b : ℕ) (ha : 0 < a) :
    IsEquivalent atTop (fun k : ℕ => ((a * k + b : ℕ) : ℝ))
      (fun k : ℕ => (a * k : ℝ)) :=
  isEquivalent_of_tendsto_one (linear_ratio a b ha)

private lemma sqrt_shift_isEquivalent (a b : ℕ) (ha : 0 < a) :
    IsEquivalent atTop
      (fun k : ℕ => Real.sqrt (2 * ((a * k + b : ℕ) : ℝ) * Real.pi))
      (fun k : ℕ => Real.sqrt (2 * Real.pi * (a * k : ℝ))) := by
  have hlin := linear_isEquivalent a b ha
  have hmul : IsEquivalent atTop
      (fun k : ℕ => 2 * ((a * k + b : ℕ) : ℝ) * Real.pi)
      (fun k : ℕ => 2 * Real.pi * (a * k : ℝ)) := by
    convert (IsEquivalent.refl (u := fun _ : ℕ => (2 * Real.pi : ℝ))).mul hlin using 1
    ext k
    simp only [Pi.mul_apply]
    ring
  convert hmul.rpow (fun k => by positivity : ∀ k : ℕ, 0 ≤ 2 * Real.pi * (a * k : ℝ))
    (r := 1 / 2) using 1 <;> ext k <;> simp [Real.sqrt_eq_rpow]

private lemma pow_shift_ratio (a b : ℕ) (ha : 0 < a) :
    Tendsto (fun k : ℕ =>
      (((a * k + b : ℕ) : ℝ) / Real.exp 1) ^ (a * k + b) /
        (((a * k : ℝ) / Real.exp 1) ^ (a * k) * (a * k : ℝ) ^ b))
      atTop (𝓝 1) := by
  have hmul : Tendsto (fun k : ℕ => a * k) atTop atTop := nat_mul_atTop a ha
  have hfirst : Tendsto (fun k : ℕ =>
      (1 + (b : ℝ) / (a * k : ℝ)) ^ (a * k)) atTop (𝓝 (Real.exp b)) := by
    simpa only [Function.comp_def, Nat.cast_mul] using
      (Real.tendsto_one_add_div_pow_exp (b : ℝ)).comp hmul
  have hsecond : Tendsto (fun k : ℕ =>
      (((a * k + b : ℕ) : ℝ) / (a * k : ℝ)) ^ b) atTop (𝓝 1) := by
    simpa using (linear_ratio a b ha).pow b
  have hlim := (hfirst.mul hsecond).div_const (Real.exp 1 ^ b)
  have hlim' : Tendsto (fun k : ℕ =>
      (1 + (b : ℝ) / (a * k : ℝ)) ^ (a * k) *
        (((a * k + b : ℕ) : ℝ) / (a * k : ℝ)) ^ b / Real.exp 1 ^ b)
      atTop (𝓝 1) := by
    convert hlim using 1
    rw [mul_one, ← Real.exp_nat_mul, mul_one, div_self (Real.exp_ne_zero _)]
  apply hlim'.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hkR : (0 : ℝ) < a * k := by positivity
  have haR : (a : ℝ) ≠ 0 := by positivity
  have hkR0 : (k : ℝ) ≠ 0 := by positivity
  have hbase : 1 + (b : ℝ) / (a * k : ℝ) =
      ((a * k + b : ℕ) : ℝ) / (a * k : ℝ) := by
    push_cast
    field_simp [hkR.ne']
  rw [hbase, pow_add]
  simp only [div_pow]
  field_simp [haR, hkR0, hkR.ne', Real.exp_ne_zero]

private lemma factorial_shift_isEquivalent (a b : ℕ) (ha : 0 < a) :
    IsEquivalent atTop (fun k : ℕ => ((a * k + b).factorial : ℝ))
      (fun k : ℕ => Real.sqrt (2 * Real.pi * (a * k : ℝ)) *
        ((a * k : ℝ) / Real.exp 1) ^ (a * k) * (a * k : ℝ) ^ b) := by
  have hstirling := Stirling.factorial_isEquivalent_stirling.comp_tendsto
    (nat_mul_add_atTop a b ha)
  have hpow : IsEquivalent atTop
      (fun k : ℕ => (((a * k + b : ℕ) : ℝ) / Real.exp 1) ^ (a * k + b))
      (fun k : ℕ => ((a * k : ℝ) / Real.exp 1) ^ (a * k) * (a * k : ℝ) ^ b) :=
    isEquivalent_of_tendsto_one (pow_shift_ratio a b ha)
  have hmul := (sqrt_shift_isEquivalent a b ha).mul hpow
  convert hstirling.trans hmul using 1
  · ext k
    rfl
  · ext k
    simp only [Pi.mul_apply]
    ring


private lemma doubleFactorial_even_isEquivalent (a b : ℕ) (ha : 0 < a) :
    IsEquivalent atTop (fun k : ℕ => ((2 * (a * k + b)).doubleFactorial : ℝ))
      (fun k : ℕ => Real.sqrt (2 * Real.pi * (a * k : ℝ)) *
        (2 * (a * k : ℝ) / Real.exp 1) ^ (a * k) * (2 * (a * k : ℝ)) ^ b) := by
  have h := (IsEquivalent.refl (u := fun k : ℕ => (2 : ℝ) ^ (a * k + b))).mul
    (factorial_shift_isEquivalent a b ha)
  convert h using 1
  · ext k
    simp only [Nat.doubleFactorial_two_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Pi.mul_apply]
  · ext k
    simp only [Pi.mul_apply]
    have h₁ : (2 * (a * k : ℝ) / Real.exp 1) ^ (a * k) =
        2 ^ (a * k) * ((a * k : ℝ) / Real.exp 1) ^ (a * k) := by
      rw [show 2 * (a * k : ℝ) / Real.exp 1 =
        2 * ((a * k : ℝ) / Real.exp 1) by ring, mul_pow]
    rw [h₁, show (2 * (a * k : ℝ)) ^ b = 2 ^ b * (a * k : ℝ) ^ b by rw [mul_pow],
      pow_add]
    ring

private lemma doubleFactorial_two_mul_add_one_cast (n : ℕ) :
    (Nat.doubleFactorial (2 * n + 1) : ℝ) =
      ((2 * n + 1).factorial : ℝ) / (2 ^ n * n.factorial : ℕ) := by
  apply (eq_div_iff (by positivity)).mpr
  exact_mod_cast (congrArg (Nat.doubleFactorial (2 * n + 1) * ·)
    (Nat.doubleFactorial_two_mul n)).symm.trans
      (Nat.factorial_eq_mul_doubleFactorial (2 * n)).symm

private lemma doubleFactorial_odd_isEquivalent (a b : ℕ) (ha : 0 < a) :
    IsEquivalent atTop (fun k : ℕ => ((2 * (a * k + b) + 1).doubleFactorial : ℝ))
      (fun k : ℕ => Real.sqrt 2 * (2 * (a * k : ℝ) / Real.exp 1) ^ (a * k) *
        (2 * (a * k : ℝ)) ^ (b + 1)) := by
  have hnum := factorial_shift_isEquivalent (2 * a) (2 * b + 1) (by omega)
  have hden := doubleFactorial_even_isEquivalent a b ha
  have h := hnum.div hden
  refine (h.congr_left ?_).congr_right ?_
  · filter_upwards [] with k
    simp only [Pi.div_apply, doubleFactorial_two_mul_add_one_cast,
      Nat.doubleFactorial_two_mul]
    rw [show (2 * a * k + (2 * b + 1) : ℕ) = 2 * (a * k + b) + 1 by ring]
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have hkR : (0 : ℝ) < a * k := by positivity
    have hsqrt : Real.sqrt (2 * Real.pi * (2 * a * k : ℝ)) =
        Real.sqrt 2 * Real.sqrt (2 * Real.pi * (a * k : ℝ)) := by
      rw [show 2 * Real.pi * (2 * a * k : ℝ) =
        2 * (2 * Real.pi * (a * k : ℝ)) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [Pi.div_apply]
    push_cast
    rw [hsqrt, show (2 * a * k : ℕ) = a * k + a * k by ring, pow_add,
      show (2 * b + 1 : ℕ) = b + (b + 1) by ring, pow_add]
    have hs : Real.sqrt (2 * Real.pi * (a * k : ℝ)) ≠ 0 := by positivity
    have hy : (2 * (a * k : ℝ) / Real.exp 1) ^ (a * k) ≠ 0 := by positivity
    have hz : (2 * (a * k : ℝ)) ^ b ≠ 0 := by positivity
    field_simp [hs, hy, hz]


private noncomputable def realCoeff (n p : ℕ) : ℝ :=
  ((4 ^ (n - 1) * (2 * p + 3 * n - 5).doubleFactorial * p * (2 * p).choose p : ℕ) : ℝ) /
    ((n.factorial * (2 * p + n - 1).doubleFactorial : ℕ) : ℝ)

private lemma C_eq_choose (p : ℕ) :
    C p = (3 : ℝ) ^ ((p : ℤ) - 2) * p * ((2 * p).choose p : ℝ) /
      (4 * Real.sqrt (2 * Real.pi)) := by
  have hchoose : ((2 * p).choose p : ℝ) =
      (2 * p).factorial / (p.factorial * p.factorial : ℕ) := by
    rw [Nat.cast_choose ℝ (show p ≤ 2 * p by omega), show 2 * p - p = p by omega]
    simp only [Nat.cast_mul]
  rw [C, hchoose]
  have hf : (p.factorial : ℝ) ≠ 0 := by positivity
  have hs : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  field_simp [hf, hs]
  push_cast
  ring

private lemma rc_inv_pos : 0 < rc⁻¹ := by
  unfold rc
  positivity

private lemma rc_inv_sq : rc⁻¹ ^ 2 = 432 := by
  rw [show rc⁻¹ = Real.sqrt 432 by simp [rc], Real.sq_sqrt (by norm_num)]

private lemma sqrt_432 : Real.sqrt 432 = 12 * Real.sqrt 3 := by
  rw [show (432 : ℝ) = 12 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)]

private lemma sqrt_two_pi_nat_mul (a k : ℕ) :
    Real.sqrt (2 * Real.pi * (a * k : ℝ)) =
      Real.sqrt (2 * a * Real.pi) * Real.sqrt k := by
  rw [show 2 * Real.pi * (a * k : ℝ) = (2 * a * Real.pi) * k by ring,
    Real.sqrt_mul (by positivity)]

private lemma sqrt_four_pi : Real.sqrt (2 * 2 * Real.pi) = 2 * Real.sqrt Real.pi := by
  rw [show 2 * 2 * Real.pi = 2 ^ 2 * Real.pi by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)]

private lemma sqrt_six_pi : Real.sqrt (2 * 3 * Real.pi) =
    Real.sqrt 2 * Real.sqrt 3 * Real.sqrt Real.pi := by
  rw [show 2 * 3 * Real.pi = 2 * (3 * Real.pi) by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  ring

private lemma rpow_neg_five_half {x : ℝ} (hx : 0 < x) :
    x ^ (-(5 / 2 : ℝ)) = 1 / (x ^ 2 * Real.sqrt x) := by
  rw [show -(5 / 2 : ℝ) = -(2 + 1 / 2) by norm_num, Real.rpow_neg hx.le,
    Real.rpow_add hx]
  simp only [Real.sqrt_eq_rpow, one_div]
  rw [Real.rpow_two]

private lemma two_rpow_neg_five_half : (2 : ℝ) ^ (-(5 / 2 : ℝ)) =
    1 / (4 * Real.sqrt 2) := by
  rw [rpow_neg_five_half (by norm_num : (0 : ℝ) < 2)]
  norm_num

private noncomputable def approx (p e k : ℕ) : ℝ :=
  C p * (2 : ℝ) ^ (-(5 / 2 : ℝ)) * (k : ℝ) ^ (-(5 / 2 : ℝ)) * rc⁻¹ ^ (2 * k + e)

private lemma approx_isEquivalent (p e : ℕ) :
    IsEquivalent atTop (approx p e) (fun k : ℕ =>
      C p * (((2 * k + e : ℕ) : ℝ) ^ (-(5 / 2 : ℝ))) * rc⁻¹ ^ (2 * k + e)) := by
  have hlin := (linear_isEquivalent 2 e (by norm_num)).rpow
    (fun k => by positivity : ∀ k : ℕ, 0 ≤ (2 * k : ℝ)) (r := -(5 / 2 : ℝ))
  have h := ((IsEquivalent.refl (u := fun _ : ℕ => C p)).mul hlin).mul
    (IsEquivalent.refl (u := fun k : ℕ => rc⁻¹ ^ (2 * k + e)))
  convert h.symm using 1
  ext k
  change C p * (2 : ℝ) ^ (-(5 / 2 : ℝ)) * (k : ℝ) ^ (-(5 / 2 : ℝ)) *
    rc⁻¹ ^ (2 * k + e) = C p * (2 * (k : ℝ)) ^ (-(5 / 2 : ℝ)) * rc⁻¹ ^ (2 * k + e)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ (k : ℝ))]
  ring

private lemma realCoeff_even_isEquivalent (p : ℕ) :
    IsEquivalent atTop (fun k : ℕ => realCoeff (2 * k + 2) p) (approx p 2) := by
  have htop := doubleFactorial_odd_isEquivalent 3 p (by norm_num)
  have hbottom := doubleFactorial_odd_isEquivalent 1 p (by norm_num)
  have hfact := factorial_shift_isEquivalent 2 2 (by norm_num)
  have hnum := (IsEquivalent.refl (u := fun k : ℕ =>
    ((4 ^ (2 * k + 1) * p * (2 * p).choose p : ℕ) : ℝ))).mul htop
  have h := hnum.div (hfact.mul hbottom)
  refine (h.congr_left ?_).congr_right ?_
  · filter_upwards [] with k
    simp only [Pi.div_apply, Pi.mul_apply, realCoeff]
    rw [show (2 * k + 2) - 1 = 2 * k + 1 by omega,
      show 2 * p + 3 * (2 * k + 2) - 5 = 2 * (3 * k + p) + 1 by omega,
      show 2 * p + (2 * k + 2) - 1 = 2 * (1 * k + p) + 1 by omega]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have hsqrtk : Real.sqrt (2 * Real.pi * (2 * (k : ℕ) : ℝ)) =
        2 * Real.sqrt Real.pi * Real.sqrt k := by
      rw [show 2 * Real.pi * (2 * (k : ℝ)) = (2 * 2 * Real.pi) * k by ring,
        Real.sqrt_mul (by positivity), sqrt_four_pi]
    simp only [Pi.div_apply, Pi.mul_apply, approx, C_eq_choose, two_rpow_neg_five_half,
      rpow_neg_five_half hkR]
    simp only [Nat.cast_ofNat, Nat.cast_one, one_mul]
    rw [hsqrtk]
    push_cast
    rw [show rc⁻¹ ^ (2 * k + 2) = 432 ^ k * 432 by
      rw [pow_add, pow_mul, rc_inv_sq]]
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    have hsp : Real.sqrt Real.pi ≠ 0 := by positivity
    have hsk : Real.sqrt k ≠ 0 := by positivity
    have hpow : (2 * (k : ℝ) / Real.exp 1) ^ (2 * k) ≠ 0 := by positivity
    have hpow' : (2 * (k : ℝ) / Real.exp 1) ^ k ≠ 0 := by positivity
    rw [show (2 * (3 * (k : ℝ)) / Real.exp 1) ^ (3 * k) =
      (2 * (3 * (k : ℝ)) / Real.exp 1) ^ (2 * k) * (2 * (3 * (k : ℝ)) / Real.exp 1) ^ k by
        rw [← pow_add]; congr 1; omega]
    rw [show (2 * (3 * (k : ℝ)) / Real.exp 1) ^ (2 * k) =
      3 ^ (2 * k) * (2 * (k : ℝ) / Real.exp 1) ^ (2 * k) by
        rw [show 2 * (3 * (k : ℝ)) / Real.exp 1 = 3 * (2 * (k : ℝ) / Real.exp 1) by ring,
          mul_pow]]
    rw [show (2 * (3 * (k : ℝ)) / Real.exp 1) ^ k =
      3 ^ k * (2 * (k : ℝ) / Real.exp 1) ^ k by
        rw [show 2 * (3 * (k : ℝ)) / Real.exp 1 = 3 * (2 * (k : ℝ) / Real.exp 1) by ring,
          mul_pow]]
    rw [show (4 : ℝ) ^ (2 * k + 1) = 4 * 16 ^ k by
      rw [pow_add, pow_mul]; norm_num; ring]
    have hgrowth : (16 : ℝ) ^ k * 3 ^ (2 * k) * 3 ^ k = 432 ^ k := by
      rw [pow_mul, ← mul_pow, ← mul_pow]
      norm_num
    rw [← hgrowth]
    have hthree : (3 : ℝ) ^ ((p : ℤ) - 2) = 3 ^ p / 9 := by
      simp [zpow_sub₀, zpow_natCast]
      norm_num
    rw [hthree, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [hs2, hsp, hsk, hpow, hpow', rc_inv_pos.ne']
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [pow_succ, mul_pow]
    ring


private lemma realCoeff_odd_isEquivalent (p : ℕ) (hp : 1 ≤ p) :
    IsEquivalent atTop (fun k : ℕ => realCoeff (2 * k + 1) p) (approx p 1) := by
  have htop := doubleFactorial_even_isEquivalent 3 (p - 1) (by norm_num)
  have hbottom := doubleFactorial_even_isEquivalent 1 p (by norm_num)
  have hfact := factorial_shift_isEquivalent 2 1 (by norm_num)
  have hnum := (IsEquivalent.refl (u := fun k : ℕ =>
    ((4 ^ (2 * k) * p * (2 * p).choose p : ℕ) : ℝ))).mul htop
  have h := hnum.div (hfact.mul hbottom)
  refine (h.congr_left ?_).congr_right ?_
  · filter_upwards [] with k
    simp only [Pi.div_apply, Pi.mul_apply, realCoeff]
    rw [show (2 * k + 1) - 1 = 2 * k by omega,
      show 2 * p + 3 * (2 * k + 1) - 5 = 2 * (3 * k + (p - 1)) by omega,
      show 2 * p + (2 * k + 1) - 1 = 2 * (1 * k + p) by omega]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have hsqrt2k : Real.sqrt (2 * Real.pi * (2 * (k : ℕ) : ℝ)) =
        2 * Real.sqrt Real.pi * Real.sqrt k := by
      rw [show 2 * Real.pi * (2 * (k : ℝ)) = (2 * 2 * Real.pi) * k by ring,
        Real.sqrt_mul (by positivity), sqrt_four_pi]
    have hsqrt3k : Real.sqrt (2 * Real.pi * (3 * (k : ℕ) : ℝ)) =
        Real.sqrt 2 * Real.sqrt 3 * Real.sqrt Real.pi * Real.sqrt k := by
      rw [show 2 * Real.pi * (3 * (k : ℝ)) = (2 * 3 * Real.pi) * k by ring,
        Real.sqrt_mul (by positivity), sqrt_six_pi]
    have hsqrt1k : Real.sqrt (2 * Real.pi * (k : ℝ)) =
        Real.sqrt (2 * Real.pi) * Real.sqrt k := by
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    simp only [Pi.div_apply, Pi.mul_apply, approx, C_eq_choose, two_rpow_neg_five_half,
      rpow_neg_five_half hkR]
    simp only [Nat.cast_ofNat, Nat.cast_one, one_mul]
    rw [hsqrt2k, hsqrt3k, hsqrt1k]
    push_cast
    rw [show rc⁻¹ ^ (2 * k + 1) = 432 ^ k * rc⁻¹ by
      rw [pow_add, pow_mul, rc_inv_sq, pow_one]]
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    have hs3 : Real.sqrt 3 ≠ 0 := by positivity
    have hsp : Real.sqrt Real.pi ≠ 0 := by positivity
    have hsk : Real.sqrt k ≠ 0 := by positivity
    have hpow : (2 * (k : ℝ) / Real.exp 1) ^ (2 * k) ≠ 0 := by positivity
    have hpow' : (2 * (k : ℝ) / Real.exp 1) ^ k ≠ 0 := by positivity
    rw [show (2 * (3 * (k : ℝ)) / Real.exp 1) ^ (3 * k) =
      (2 * (3 * (k : ℝ)) / Real.exp 1) ^ (2 * k) * (2 * (3 * (k : ℝ)) / Real.exp 1) ^ k by
        rw [← pow_add]; congr 1; omega]
    rw [show (2 * (3 * (k : ℝ)) / Real.exp 1) ^ (2 * k) =
      3 ^ (2 * k) * (2 * (k : ℝ) / Real.exp 1) ^ (2 * k) by
        rw [show 2 * (3 * (k : ℝ)) / Real.exp 1 = 3 * (2 * (k : ℝ) / Real.exp 1) by ring,
          mul_pow]]
    rw [show (2 * (3 * (k : ℝ)) / Real.exp 1) ^ k =
      3 ^ k * (2 * (k : ℝ) / Real.exp 1) ^ k by
        rw [show 2 * (3 * (k : ℝ)) / Real.exp 1 = 3 * (2 * (k : ℝ) / Real.exp 1) by ring,
          mul_pow]]
    rw [show (4 : ℝ) ^ (2 * k) = 16 ^ k by rw [pow_mul]; norm_num]
    have hgrowth : (16 : ℝ) ^ k * 3 ^ (2 * k) * 3 ^ k = 432 ^ k := by
      rw [pow_mul, ← mul_pow, ← mul_pow]
      norm_num
    rw [← hgrowth]
    have hthree : (3 : ℝ) ^ ((p : ℤ) - 2) = 3 ^ p / 9 := by
      simp [zpow_sub₀, zpow_natCast]
      norm_num
    have hrcp : rc⁻¹ = 12 * Real.sqrt 3 := by
      rw [show rc⁻¹ = Real.sqrt 432 by simp [rc], sqrt_432]
    rw [hthree, hrcp, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (3 : ℝ) ^ p = 3 ^ (p - 1) * 3 by rw [← pow_succ]; congr 1; omega]
    field_simp [hs2, hs3, hsp, hsk, hpow, hpow', rc_inv_pos.ne']
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [pow_succ, mul_pow]
    rw [show (k : ℝ) ^ p = k ^ (p - 1) * k by rw [← pow_succ]; congr 1; omega,
      show (2 : ℝ) ^ p = 2 ^ (p - 1) * 2 by rw [← pow_succ]; congr 1; omega]
    ring


private lemma C_pos {p : ℕ} (hp : 1 ≤ p) : 0 < C p := by
  unfold C
  positivity

private lemma approx_target_pos {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    0 < C p * (n : ℝ) ^ (-(5 / 2 : ℝ)) * rc⁻¹ ^ n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact mul_pos (mul_pos (C_pos hp) (Real.rpow_pos_of_pos hnR _)) (pow_pos rc_inv_pos _)

private lemma realCoeff_isEquivalent (p : ℕ) (hp : 1 ≤ p) :
    IsEquivalent atTop (fun n : ℕ => realCoeff n p)
      (fun n : ℕ => C p * (n : ℝ) ^ (-(5 / 2 : ℝ)) * rc⁻¹ ^ n) := by
  have he := (realCoeff_even_isEquivalent p).trans (approx_isEquivalent p 2)
  have ho := (realCoeff_odd_isEquivalent p hp).trans (approx_isEquivalent p 1)
  have he' : Tendsto ((fun k : ℕ => realCoeff (2 * k + 2) p) /
      (fun k : ℕ => C p * ((2 * k + 2 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) * rc⁻¹ ^ (2 * k + 2)))
      atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (Filter.Eventually.of_forall fun k =>
      (approx_target_pos (n := 2 * k + 2) (by omega) hp).ne')).mp he
  have ho' : Tendsto ((fun k : ℕ => realCoeff (2 * k + 1) p) /
      (fun k : ℕ => C p * ((2 * k + 1 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) * rc⁻¹ ^ (2 * k + 1)))
      atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (Filter.Eventually.of_forall fun k =>
      (approx_target_pos (n := 2 * k + 1) (by omega) hp).ne')).mp ho
  apply isEquivalent_of_tendsto_one
  rw [Metric.tendsto_nhds] at he' ho' ⊢
  intro ε hε
  obtain ⟨Ke, hKe⟩ := eventually_atTop.1 (he' ε hε)
  obtain ⟨Ko, hKo⟩ := eventually_atTop.1 (ho' ε hε)
  refine eventually_atTop.2 ⟨max (2 * Ke + 2) (2 * Ko + 1), ?_⟩
  intro n hn
  have hrepr := Nat.div_add_mod n 2
  rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
  · let k := n / 2 - 1
    have hnk : n = 2 * k + 2 := by dsimp [k]; omega
    rw [hnk]
    exact hKe k (by omega)
  · let k := n / 2
    have hnk : n = 2 * k + 1 := by dsimp [k]; omega
    rw [hnk]
    exact hKo k (by omega)


private theorem census_eq_realCoeff {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    ((triangulations n p).ncard : ℝ) = realCoeff n p := by
  have hchoose := Nat.choose_mul_factorial_mul_factorial (n := 2 * p) (k := p) (by omega)
  rw [show 2 * p - p = p by omega] at hchoose
  have h := Enumeration.main n p hp (by intro h; cases h; omega)
  rw [← hchoose, show 4 ^ n = 4 ^ (n - 1) * 4 by
    rw [← pow_succ, show n - 1 + 1 = n by omega]] at h
  have h' : (n ! * (2 * p + n - 1)‼) * (triangulations n p).ncard =
      4 ^ (n - 1) * (2 * p + 3 * n - 5)‼ * p * (2 * p).choose p := by
    apply Nat.eq_of_mul_eq_mul_left (n := 4 * p ! ^ 2) (by positivity)
    calc
      _ = 4 * p ! ^ 2 * n ! * (2 * p + n - 1)‼ * (triangulations n p).ncard := by ring
      _ = _ := h.trans (by ring)
  unfold realCoeff
  apply (eq_div_iff (by positivity)).mpr
  rw [mul_comm]
  exact_mod_cast h'

/-- At each positive perimeter, the dart-map census has the fixed-perimeter Stirling asymptotic. -/
theorem count_isEquivalent (p : ℕ) (hp : 1 ≤ p) :
    IsEquivalent atTop (fun n : ℕ => ((triangulations n p).ncard : ℝ))
      (fun n : ℕ => C p * (12 * Real.sqrt 3) ^ n * (n : ℝ) ^ (-(5 / 2 : ℝ))) := by
  have h := (realCoeff_isEquivalent p hp).congr_left
    (Filter.eventually_ge_atTop 1 |>.mono fun _ hn => (census_eq_realCoeff hn hp).symm)
  simpa only [rc, one_div, inv_inv, sqrt_432, mul_right_comm] using h

private lemma tendsto_nat_sub_atTop (c : ℕ) : Tendsto (fun N : ℕ => N - c) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  exact eventually_atTop.2 ⟨b + c, fun a ha => by omega⟩

private lemma tendsto_approx_ratio (c p : ℕ) (_hp : 1 ≤ p) :
    Tendsto (fun N : ℕ =>
      (C p * ((N - c : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) * rc⁻¹ ^ (N - c)) /
        (C 1 * (N : ℝ) ^ (-(5 / 2 : ℝ)) * rc⁻¹ ^ N))
      atTop (𝓝 (rc ^ c * C p / C 1)) := by
  have hlin : Tendsto (fun N : ℕ => ((N - c : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_natCast_div_add_atTop (-(c : ℝ))).inv₀ one_ne_zero
    have h' : Tendsto (fun x : ℕ => ((x : ℝ) / ((x : ℝ) + -(c : ℝ)))⁻¹)
        atTop (𝓝 1) := by simpa only [inv_one] using h
    apply h'.congr'
    filter_upwards [eventually_ge_atTop (max 1 c)] with N hN
    have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
    have hNc : c ≤ N := le_trans (le_max_right _ _) hN
    have hNR : (N : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_sub hNc]
    field_simp [hNR]
    ring
  have hlinEq : IsEquivalent atTop (fun N : ℕ => ((N - c : ℕ) : ℝ))
      (fun N : ℕ => (N : ℝ)) := isEquivalent_of_tendsto_one hlin
  have hpow : Tendsto (fun N : ℕ => ((N - c : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) /
      (N : ℝ) ^ (-(5 / 2 : ℝ))) atTop (𝓝 1) := by
    have h := hlinEq.rpow (fun N => by positivity : ∀ N : ℕ, 0 ≤ (N : ℝ))
      (r := -(5 / 2 : ℝ))
    have h0 := (isEquivalent_iff_tendsto_one (l := atTop (α := ℕ))
      (eventually_gt_atTop 0 |>.mono fun N hN =>
        (Real.rpow_pos_of_pos (by exact_mod_cast hN : (0 : ℝ) < N) _).ne')).mp h
    convert h0 using 1
  have hR : ∀ᶠ N in atTop, rc⁻¹ ^ (N - c) / rc⁻¹ ^ N = rc ^ c := by
    filter_upwards [eventually_ge_atTop c] with N hN
    rw [show N = N - c + c by omega, pow_add]
    rw [show N - c + c - c = N - c by omega]
    have hrc : rc ^ c = (rc⁻¹ ^ c)⁻¹ := by simp only [inv_pow, inv_inv]
    rw [hrc]
    have hA : rc⁻¹ ^ (N - c) ≠ 0 := pow_ne_zero _ rc_inv_pos.ne'
    have hB : rc⁻¹ ^ c ≠ 0 := pow_ne_zero _ rc_inv_pos.ne'
    simpa only [one_div] using div_mul_cancel_left₀ hA (rc⁻¹ ^ c)
  have hprod := ((tendsto_const_nhds (x := C p / C 1)).mul hpow).mul
    (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hR))
  have hprod' : Tendsto (fun N : ℕ => (C p / C 1) *
      (((N - c : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) / (N : ℝ) ^ (-(5 / 2 : ℝ))) *
      (rc⁻¹ ^ (N - c) / rc⁻¹ ^ N)) atTop (𝓝 (rc ^ c * C p / C 1)) := by
    convert hprod using 1
    ring_nf
  apply hprod'.congr'
  filter_upwards [eventually_ge_atTop (max 1 c)] with N hN
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hNc : c ≤ N := le_trans (le_max_right _ _) hN
  have hden := (approx_target_pos (n := N) hN1 (p := 1) (by omega)).ne'
  have hC := (C_pos (p := 1) (by omega)).ne'
  have hpow' := (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N) : (0 : ℝ) < N)
    (-(5 / 2 : ℝ))).ne'
  have hR' := (pow_pos rc_inv_pos N).ne'
  field_simp [hden, hC, hpow', hR']


/-- The ratio of fixed-perimeter counts with a constant volume shift converges to the factor
used for conditioning successive discoveries. -/
theorem tendsto_count_ratio (c p : ℕ) (hp : 1 ≤ p) :
    Tendsto (fun n : ℕ => ((triangulations n p).ncard : ℝ) /
      (triangulations (n + c) 1).ncard) atTop (𝓝 (criticalWeight ^ c * C p / C 1)) := by
  have asymp (p : ℕ) (hp : 1 ≤ p) :
      IsEquivalent atTop (fun n => ((triangulations n p).ncard : ℝ))
        (fun n => C p * (n : ℝ) ^ (-(5 / 2 : ℝ)) * rc⁻¹ ^ n) := by
    simpa only [rc, one_div, inv_inv, sqrt_432, mul_right_comm] using count_isEquivalent p hp
  have h := ((asymp p hp).comp_tendsto (tendsto_nat_sub_atTop c)).div (asymp 1 le_rfl)
  have ht := (h.symm.tendsto_nhds (tendsto_approx_ratio c p hp)).comp
    (tendsto_atTop_mono (fun n => Nat.le_add_right n c) tendsto_id)
  simpa only [Pi.div_apply, Function.comp_def, Nat.add_sub_cancel,
    show rc = criticalWeight from by rw [rc, sqrt_432, criticalWeight]] using ht


end UIPT
end PlanarMapsGrowthFragmentations
