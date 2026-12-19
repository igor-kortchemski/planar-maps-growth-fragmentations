/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Statements.Discrete
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Data.Nat.Choose.Central

/-!
# The closed partition function and its asymptotics

The main statement `PartitionFunction` is used only as an explicit hypothesis. All computations are
first carried out for `zClosed`.
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations

open Filter Topology Asymptotics
open scoped Nat Real

/-- The closed form in `PartitionFunction`, with its exceptional value at perimeter one. -/
noncomputable def zClosed (p : ℕ) : ℝ :=
  if p = 1 then (2 - √3) / 4 else 6 ^ p * (2 * p - 5)‼ / (8 * √3 * p !)

namespace K1Weights

private lemma sqrtThree_pos : 0 < √3 := by positivity
private lemma sqrtThree_ne : √3 ≠ 0 := sqrtThree_pos.ne'
private lemma sqrtPi_ne : √Real.pi ≠ 0 := by positivity

@[simp] lemma zClosed_one : zClosed 1 = (2 - √3) / 4 := by simp [zClosed]

lemma zClosed_of_two_le {p : ℕ} (hp : 2 ≤ p) :
    zClosed p = 6 ^ p * (2 * p - 5)‼ / (8 * √3 * p !) := by
  simp [zClosed, show p ≠ 1 by omega]

lemma zClosed_two : zClosed 2 = 3 * √3 / 4 := by
  rw [zClosed_of_two_le (by norm_num)]
  norm_num [Nat.doubleFactorial, Nat.factorial]
  field_simp [sqrtThree_ne]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- The closed coefficients are strictly positive at every positive perimeter. -/
lemma zClosed_pos {p : ℕ} (hp : 1 ≤ p) : 0 < zClosed p := by
  by_cases h : p = 1
  · subst p
    rw [zClosed_one]
    have hs : √3 < 2 := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq]; positivity]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  · rw [zClosed_of_two_le (by omega)]
    positivity

lemma zClosed_ne_zero {p : ℕ} (hp : 1 ≤ p) : zClosed p ≠ 0 := (zClosed_pos hp).ne'

/-- Cross-multiplied ratio recurrence for the closed coefficients. -/
lemma zClosed_succ_mul {p : ℕ} (hp : 2 ≤ p) :
    zClosed (p + 1) * (p + 1 : ℝ) = 6 * (2 * p - 3 : ℝ) * zClosed p := by
  rw [zClosed_of_two_le (by omega), zClosed_of_two_le hp]
  rw [show 2 * (p + 1) - 5 = 2 * p - 3 by omega,
    show 2 * p - 3 = (2 * p - 4) + 1 by omega, Nat.doubleFactorial_add_one,
    show 2 * p - 4 - 1 = 2 * p - 5 by omega, Nat.factorial, pow_succ]
  push_cast
  have h4 : ((2 * p - 4 : ℕ) : ℝ) = (p : ℝ) * 2 - 4 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [h4]
  field_simp [sqrtThree_ne]
  ring

lemma zClosed_ratio {p : ℕ} (hp : 2 ≤ p) :
    zClosed (p + 1) / zClosed p = 6 * (2 * p - 3 : ℝ) / (p + 1 : ℝ) := by
  rw [div_eq_div_iff (zClosed_ne_zero (by omega)) (by positivity)]
  nlinarith [zClosed_succ_mul hp]

lemma zClosed_two_div_one : zClosed 2 / zClosed 1 = 9 + 6 * √3 := by
  rw [zClosed_two, zClosed_one]
  have hs : (2 - √3) ≠ 0 := by
    have : √3 < 2 := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq]; positivity]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  field_simp [sqrtThree_ne, hs]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- Transfer of the closed formula from a proof of `PartitionFunction`. -/
lemma z_eq_zClosed (hZ : PartitionFunction) {p : ℕ} (hp : 1 ≤ p) : Z p = zClosed p := by
  by_cases h : p = 1
  · simpa [h] using hZ.2.1
  · simpa [zClosed, h] using hZ.2.2 p (by omega)

lemma Z_pos (hZ : PartitionFunction) {p : ℕ} (hp : 1 ≤ p) : 0 < Z p := by
  rw [z_eq_zClosed hZ hp]
  exact zClosed_pos hp

lemma Z_ne_zero (hZ : PartitionFunction) {p : ℕ} (hp : 1 ≤ p) : Z p ≠ 0 :=
  (Z_pos hZ hp).ne'

lemma Z_ratio (hZ : PartitionFunction) {p : ℕ} (hp : 2 ≤ p) :
    Z (p + 1) / Z p = 6 * (2 * p - 3 : ℝ) / (p + 1 : ℝ) := by
  rw [z_eq_zClosed hZ (by omega), z_eq_zClosed hZ (by omega)]
  exact zClosed_ratio hp

lemma Z_two_div_one (hZ : PartitionFunction) : Z 2 / Z 1 = 9 + 6 * √3 := by
  rw [z_eq_zClosed hZ (by norm_num), z_eq_zClosed hZ (by norm_num)]
  exact zClosed_two_div_one


lemma C_pos {p : ℕ} (hp : 1 ≤ p) : 0 < C p := by
  unfold C
  positivity

lemma C_ne_zero {p : ℕ} (hp : 1 ≤ p) : C p ≠ 0 := (C_pos hp).ne'

lemma C_one : C 1 = 1 / (6 * √(2 * Real.pi)) := by
  unfold C
  norm_num [Nat.factorial]
  have hpi : √(2 * Real.pi) ≠ 0 := by positivity
  field_simp [hpi]
  ring

lemma C_two : C 2 = 3 / √(2 * Real.pi) := by
  unfold C
  norm_num [Nat.factorial]
  have hpi : √(2 * Real.pi) ≠ 0 := by positivity
  field_simp [hpi]
  ring

/-- Cross-multiplied recurrence for the asymptotic enumeration constants. -/
lemma C_succ_mul {p : ℕ} (hp : 2 ≤ p) :
    C (p + 1) * (p : ℝ) = 6 * (2 * p + 1 : ℝ) * C p := by
  unfold C
  rw [show ((p + 1 : ℕ) : ℤ) - 2 = ((p : ℤ) - 2) + 1 by push_cast; ring,
    zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)]
  rw [show 2 * (p + 1) = (2 * p + 1) + 1 by omega, Nat.factorial, Nat.factorial]
  rw [show p + 1 = (p + 1 : ℕ) by rfl, Nat.factorial]
  push_cast
  have hf : (p ! : ℝ) ≠ 0 := by positivity
  have hpi : √(2 * Real.pi) ≠ 0 := by positivity
  field_simp [hf, hpi]
  ring

private lemma zClosed_add_two (n : ℕ) :
    zClosed (n + 2) = 3 ^ (n + 2) * Nat.centralBinom n /
      (2 * √3 * (n + 2 : ℝ) * (n + 1 : ℝ)) := by
  rw [zClosed_of_two_le (by omega)]
  have hD : ((2 * n) ! : ℝ) =
      2 ^ n * (n ! : ℝ) * ((2 * n - 1)‼ : ℝ) := by
    calc
      ((2 * n) ! : ℝ) = (((2 * n)‼ * (2 * n - 1)‼ : ℕ) : ℝ) := by
        by_cases hn0 : n = 0
        · subst n
          norm_num [Nat.doubleFactorial]
        · have h := Nat.factorial_eq_mul_doubleFactorial (2 * n - 1)
          rw [show 2 * n - 1 + 1 = 2 * n by omega] at h
          exact_mod_cast h
      _ = 2 ^ n * (n ! : ℝ) * ((2 * n - 1)‼ : ℝ) := by
        rw [Nat.doubleFactorial_two_mul]
        push_cast
        ring
  have hF : ((2 * n) ! : ℝ) =
      (Nat.centralBinom n : ℝ) * (n ! : ℝ) * (n ! : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
    rw [show 2 * n - n = n by omega] at h
    exact_mod_cast h.symm
  rw [show 2 * (n + 2) - 5 = 2 * n - 1 by omega,
    show n + 2 = (n + 1) + 1 by omega, Nat.factorial, Nat.factorial]
  have hn : (n ! : ℝ) ≠ 0 := by positivity
  have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hcancel : ((2 * n - 1)‼ : ℝ) =
      (Nat.centralBinom n : ℝ) * n ! / 2 ^ n := by
    apply (mul_left_cancel₀ (mul_ne_zero hpow hn))
    calc
      (2 : ℝ) ^ n * n ! * (2 * n - 1)‼ = ((2 * n) ! : ℝ) := hD.symm
      _ = (Nat.centralBinom n : ℝ) * n ! * n ! := hF
      _ = (2 : ℝ) ^ n * n ! * ((Nat.centralBinom n : ℝ) * n ! / 2 ^ n) := by
        field_simp
  rw [hcancel]
  push_cast
  rw [show (6 : ℝ) ^ (n + 1 + 1) = 2 ^ (n + 1 + 1) * 3 ^ (n + 1 + 1) by rw [← mul_pow]; norm_num]
  field_simp [sqrtThree_ne, hn, hpow]
  ring

private lemma tendsto_ratio_two_add_one :
    Tendsto (fun n : ℕ => ((n : ℝ) + 2) / (2 * n + 1)) atTop (𝓝 (1 / 2)) := by
  have hden : Tendsto (fun n : ℕ => 2 * (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hinv := hden.inv_tendsto_atTop
  have h : Tendsto (fun n : ℕ => (1 / 2 : ℝ) +
      3 / 2 * (2 * (n : ℝ) + 1)⁻¹) atTop (𝓝 (1 / 2 + 3 / 2 * 0)) :=
    (tendsto_const_nhds (x := (1 / 2 : ℝ))).add (hinv.const_mul (3 / 2 : ℝ))
  convert h using 1
  · ext n
    field_simp [(by positivity : (2 * (n : ℝ) + 1) ≠ 0)]
    ring
  · norm_num

private lemma tendsto_ratio_one_add_one :
    Tendsto (fun n : ℕ => ((n : ℝ) + 2) / (n + 1)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  convert h using 1
  · ext n
    field_simp [(by positivity : ((n : ℝ) + 1) ≠ 0)]
    ring
  · norm_num

private noncomputable def wallisScaled (n : ℕ) : ℝ :=
  Nat.centralBinom n / 4 ^ n * √((n : ℝ) + 2)

private lemma centralBinom_sq (n : ℕ) :
    ((Nat.centralBinom n : ℝ) / 4 ^ n) ^ 2 =
      1 / ((2 * n + 1 : ℝ) * Real.Wallis.W n) := by
  rw [Real.Wallis.W_eq_factorial_ratio]
  have hF : ((2 * n) ! : ℝ) =
      (Nat.centralBinom n : ℝ) * (n ! : ℝ) * (n ! : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
    rw [show 2 * n - n = n by omega] at h
    exact_mod_cast h.symm
  rw [hF]
  have hpow : (2 : ℝ) ^ (4 * n) = (4 ^ n) ^ 2 := by
    calc
      (2 : ℝ) ^ (4 * n) = (2 ^ 4) ^ n := pow_mul _ _ _
      _ = (4 ^ 2) ^ n := by norm_num
      _ = 4 ^ (2 * n) := (pow_mul _ _ _).symm
      _ = 4 ^ (n * 2) := by rw [Nat.mul_comm]
      _ = (4 ^ n) ^ 2 := pow_mul _ _ _
  rw [hpow]
  have hc : (Nat.centralBinom n : ℝ) ≠ 0 := by
    exact_mod_cast Nat.centralBinom_ne_zero n
  have hn : (n ! : ℝ) ≠ 0 := by positivity
  have hp : (4 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hc, hn, hp]

private lemma wallisScaled_eq (n : ℕ) :
    wallisScaled n = √(((n : ℝ) + 2) / ((2 * n + 1 : ℝ) * Real.Wallis.W n)) := by
  have hW := Real.Wallis.W_pos n
  have hs : (((n : ℝ) + 2) / ((2 * n + 1 : ℝ) * Real.Wallis.W n)) =
      wallisScaled n * wallisScaled n := by
    rw [show ((n : ℝ) + 2) / ((2 * n + 1 : ℝ) * Real.Wallis.W n) =
        ((n : ℝ) + 2) * (1 / ((2 * n + 1 : ℝ) * Real.Wallis.W n)) by ring]
    rw [← centralBinom_sq]
    calc
      ((n : ℝ) + 2) * ((Nat.centralBinom n : ℝ) / 4 ^ n) ^ 2 =
          ((Nat.centralBinom n : ℝ) / 4 ^ n) ^ 2 * (√((n : ℝ) + 2)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        ring
      _ = wallisScaled n * wallisScaled n := by
        simp only [wallisScaled]
        ring
  have hnonneg : 0 ≤ wallisScaled n := by
    unfold wallisScaled
    positivity
  rw [hs]
  simpa [pow_two] using (Real.sqrt_sq hnonneg).symm

private lemma tendsto_wallisScaled :
    Tendsto wallisScaled atTop (𝓝 (1 / √Real.pi)) := by
  have hq : Tendsto (fun n : ℕ => ((n : ℝ) + 2) /
      ((2 * n + 1 : ℝ) * Real.Wallis.W n)) atTop (𝓝 (1 / Real.pi)) := by
    have h := tendsto_ratio_two_add_one.div Real.Wallis.tendsto_W_nhds_pi_div_two
      (by positivity : Real.pi / 2 ≠ 0)
    convert h using 1
    · ext n
      simp only [Pi.div_apply, div_eq_mul_inv, mul_inv_rev]
      ring
    · field_simp [Real.pi_ne_zero]
  have hs := hq.sqrt
  have heq : √(1 / Real.pi) = 1 / √Real.pi := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_one]
  rw [← heq]
  apply hs.congr'
  filter_upwards [] with n
  exact (wallisScaled_eq n).symm

private lemma tendsto_zClosed_scaled_shift (n : ℕ) :
    zClosed (n + 2) / 12 ^ (n + 2) * ((n + 2 : ℕ) : ℝ) ^ (5 / 2 : ℝ) =
      (1 / (32 * √3)) * wallisScaled n * (((n : ℝ) + 2) / (n + 1)) := by
  rw [zClosed_add_two]
  simp only [wallisScaled, Nat.cast_add, Nat.cast_ofNat]
  rw [show (5 / 2 : ℝ) = 1 / 2 + 2 by norm_num,
    Real.rpow_add (by positivity), ← Real.sqrt_eq_rpow]
  rw [show (((n : ℝ) + 2) ^ (2 : ℝ)) = ((n : ℝ) + 2) ^ (2 : ℕ) by
    exact Real.rpow_natCast _ 2]
  rw [show (12 : ℝ) ^ (n + 2) = 4 ^ (n + 2) * 3 ^ (n + 2) by rw [← mul_pow]; norm_num]
  rw [show (4 : ℝ) ^ (n + 2) = 16 * 4 ^ n by rw [pow_add]; norm_num; ring]
  have hc : (Nat.centralBinom n : ℝ) ≠ 0 := by
    exact_mod_cast Nat.centralBinom_ne_zero n
  have hp : (4 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [sqrtThree_ne, hc, hp]
  ring_nf

/-- The exact partition-function equivalent, with the normalization used in the brief. -/
theorem tendsto_zClosed_scaled :
    Tendsto (fun p : ℕ => zClosed p / 12 ^ p * (p : ℝ) ^ (5 / 2 : ℝ)) atTop
      (𝓝 (1 / (32 * √(3 * Real.pi)))) := by
  have hroot : √(3 * Real.pi) = √3 * √Real.pi := Real.sqrt_mul (by norm_num) _
  have h := ((tendsto_wallisScaled.mul tendsto_ratio_one_add_one).const_mul
    (1 / (32 * √3)))
  have heq : (1 / (32 * √3)) * (1 / √Real.pi * 1) =
      1 / (32 * √(3 * Real.pi)) := by
    rw [hroot]
    field_simp [sqrtThree_ne, sqrtPi_ne, Real.pi_ne_zero]
  rw [← heq]
  apply (Filter.tendsto_add_atTop_iff_nat 2).1
  apply h.congr'
  filter_upwards [] with n
  simpa [mul_assoc] using (tendsto_zClosed_scaled_shift n).symm

lemma tendsto_Z_scaled (hZ : PartitionFunction) :
    Tendsto (fun p : ℕ => Z p / 12 ^ p * (p : ℝ) ^ (5 / 2 : ℝ)) atTop
      (𝓝 (1 / (32 * √(3 * Real.pi)))) := by
  apply tendsto_zClosed_scaled.congr'
  filter_upwards [eventually_ge_atTop 1] with p hp
  rw [z_eq_zClosed hZ hp]

end K1Weights
end PlanarMapsGrowthFragmentations
