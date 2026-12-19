/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Dyadic scales for first-moment amplification

A volume threshold of at least one implies that the corresponding radius is large
enough to round down and the threshold's fourth root can be rounded up.
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations
namespace StageB
namespace Amplification

theorem floor_twice_le (x : ℝ) (hx : 0 ≤ x) : 2 * ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := by
  apply (Nat.le_floor_iff (by positivity)).mpr
  push_cast
  linarith [Nat.floor_le hx]

theorem fourth_root_pow {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

theorem dyadic_scale_bounds {e w x q C₀ : ℝ} (he : 0 < e) (he₁ : e ≤ 1) (hw : 0 < w)
    (hx : 0 < x) (hq : 1 ≤ q) (hC : 1 ≤ C₀) (hsmall : x ≤ e / (8 * C₀))
    (hactive : 1 ≤ (x * w / q ^ 2) ^ (4 : ℕ)) :
    let r := ⌊e * w / (2 * q)⌋₊
    let s := ⌈x * w / q ^ 2⌉₊
    0 < (r : ℝ) ∧ 1 ≤ s ∧ C₀ * (s : ℝ) ≤ r ∧ (r : ℝ) ≤ w ∧
      (x * w / q ^ 2) ^ (4 : ℕ) ≤ (s : ℝ) ^ (4 : ℕ) ∧
      (s : ℝ) / r ≤ (8 / e) * x / q ∧
      1 + w ^ (4 : ℕ) / (r : ℝ) ^ (4 : ℕ) ≤ (1 + (4 / e) ^ (4 : ℕ)) * q ^ (4 : ℕ) := by
  let t := x * w / q ^ 2
  let y := e * w / (2 * q)
  let r := ⌊y⌋₊
  let s := ⌈t⌉₊
  have hq₀ : 0 < q := by linarith
  have ht₀ : 0 ≤ t := by dsimp [t]; positivity
  have ht : 1 ≤ t := by
    apply le_of_not_gt
    intro ht'
    have h := pow_lt_pow_left₀ ht' ht₀ (by decide : (4 : ℕ) ≠ 0)
    norm_num at h
    exact h.not_ge hactive
  have hxs : 8 * C₀ * x ≤ e := by
    have := (le_div_iff₀ (by positivity : 0 < 8 * C₀)).mp hsmall
    linarith
  have hq2 : q ≤ q ^ (2 : ℕ) := by nlinarith
  have htw : t ≤ x * w / q := div_le_div_of_nonneg_left (by positivity) hq₀ hq2
  have htw' : 1 * q ≤ x * w := (le_div_iff₀ hq₀).mp (ht.trans htw)
  have hew : 4 * (2 * q) ≤ e * w := by
    have h1 := mul_le_mul_of_nonneg_right hxs hw.le
    have h2 := mul_le_mul_of_nonneg_right htw' (by positivity : 0 ≤ 8 * C₀)
    calc
      4 * (2 * q) ≤ (8 * C₀) * (1 * q) := by nlinarith
      _ ≤ e * w := by nlinarith only [h1, h2]
  have hy : 4 ≤ y := (le_div_iff₀ (by positivity : 0 < 2 * q)).mpr hew
  have hy₀ : 0 ≤ y := by linarith
  have hfloor := Nat.lt_floor_add_one y
  have hrₗ : y / 2 ≤ (r : ℝ) := by change y < (r : ℝ) + 1 at hfloor; linarith
  have hr₀ : 0 < (r : ℝ) := by linarith
  have hyw : y ≤ w := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * q)).mpr
    calc
      e * w ≤ 1 * w := mul_le_mul_of_nonneg_right he₁ hw.le
      _ ≤ w * (2 * q) := by nlinarith
  have hrs : (s : ℝ) ≤ 2 * t := by
    have hh := Nat.ceil_lt_add_one ht₀
    change (s : ℝ) < t + 1 at hh
    linarith
  have hts : t ≤ (s : ℝ) := Nat.le_ceil t
  have hscale : y / 2 = e * w / (4 * q) := by dsimp [y]; ring
  have hrₗ' : e * w / (4 * q) ≤ (r : ℝ) := hscale ▸ hrₗ
  have hratio : (s : ℝ) / r ≤ (8 / e) * x / q := by
    calc
      (s : ℝ) / r ≤ (2 * t) / (e * w / (4 * q)) :=
        div_le_div₀ (by positivity) hrs (by positivity) hrₗ'
      _ = _ := by dsimp [t]; field_simp; ring
  have hCs : C₀ * (s : ℝ) ≤ r := by
    have h1 : (8 / e) * x ≤ 1 / C₀ := by
      apply (le_div_iff₀ (by positivity : 0 < C₀)).mpr
      calc
        (8 / e) * x * C₀ = (8 * C₀ * x) / e := by ring
        _ ≤ 1 := (div_le_one he).mpr hxs
    have h2 : (s : ℝ) / r ≤ 1 / C₀ :=
      hratio.trans ((div_le_self (by positivity) hq).trans h1)
    have h3 := (div_le_iff₀ hr₀).mp h2
    have h4 : (s : ℝ) ≤ (r : ℝ) / C₀ := by simpa [div_eq_mul_inv, mul_comm] using h3
    simpa [mul_comm] using (le_div_iff₀ (by positivity : 0 < C₀)).mp h4
  have hwr : w / r ≤ (4 / e) * q := by
    calc
      w / r ≤ w / (e * w / (4 * q)) := div_le_div_of_nonneg_left hw.le (by positivity) hrₗ'
      _ = _ := by field_simp
  have hq4 : 1 ≤ q ^ (4 : ℕ) := one_le_pow₀ hq
  refine ⟨hr₀, ?_, hCs, (Nat.floor_le hy₀).trans hyw, pow_le_pow_left₀ ht₀ hts _, hratio, ?_⟩
  · exact_mod_cast ht.trans hts
  rw [← div_pow, add_mul, one_mul, ← mul_pow]
  exact add_le_add hq4 (pow_le_pow_left₀ (by positivity) hwr _)

theorem dyadic_moment_ratio {a D K P Q w x q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hw : 0 < w) (hx : 0 < x) (hq : 0 < q) :
    K * w ^ (4 : ℕ) * (P * q ^ (4 : ℕ)) ^ a * (Q * x / q) ^ D /
        ((x * w / (2 * q) ^ (2 : ℕ)) ^ (4 : ℕ)) =
      (256 * K * P ^ a * Q ^ D) * x ^ (D - 4) * q ^ (8 + 4 * a - D) := by
  have h8 : q ^ (8 + 4 * a - D) = (q ^ (8 : ℕ)) * (q ^ (4 : ℕ)) ^ a / q ^ D := by
    have h4 : q ^ (4 * a) = (q ^ (4 : ℕ)) ^ a := by
      simpa using Real.rpow_natCast_mul hq.le 4 a
    rw [Real.rpow_sub hq, Real.rpow_add hq, h4]
    norm_num
  have hx4 : x ^ (D - 4) = x ^ D / x ^ (4 : ℕ) := by
    rw [Real.rpow_sub hx]
    norm_num
  rw [h8, hx4, Real.mul_rpow hP.le (by positivity),
    Real.div_rpow (by positivity) hq.le, Real.mul_rpow hQ.le hx.le]
  field_simp
  ring

end Amplification
end StageB
end PlanarMapsGrowthFragmentations
