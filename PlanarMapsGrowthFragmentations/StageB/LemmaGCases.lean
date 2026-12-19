/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uniform analytic bounds for the three stopping cases of the monogon lower tail
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations
namespace StageB.LemmaG

private theorem exp_neg_mul_le_inv_rpow {c : ℝ} (hc : 0 < c) (D : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 1 ≤ t → Real.exp (-c * t) ≤ K * t⁻¹ ^ D := by
  let k := ⌈D⌉₊
  refine ⟨(k.factorial : ℝ) / c ^ k, by positivity, fun t ht => ?_⟩
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hD : D ≤ (k : ℝ) := Nat.le_ceil D
  have hk : 0 < (k.factorial : ℝ) := by positivity
  have h := Real.pow_div_factorial_le_exp (x := c * t) (by positivity) k
  have h₁ : t ^ D ≤ t ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht hD
  have h₂ : c ^ k / (k.factorial : ℝ) * t ^ D ≤ Real.exp (c * t) := by
    calc
      _ ≤ c ^ k / (k.factorial : ℝ) * t ^ k := by gcongr
      _ = (c * t) ^ k / (k.factorial : ℝ) := by rw [mul_pow]; ring
      _ ≤ _ := h
  have h₃ : 0 < c ^ k / (k.factorial : ℝ) * t ^ D := by positivity
  have h₄ := inv_anti₀ h₃ h₂
  rw [← Real.exp_neg, mul_inv, inv_div, ← Real.inv_rpow ht₀.le] at h₄
  simpa only [neg_mul] using h₄

/-- The exponentially small terms from the layer and mean barriers each beat every fixed power
of the ratio of the two radii. -/
theorem barrier_term {c b : ℝ} (hc : 0 < c) (hb : 0 < b) (D : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (r s : ℝ), 0 < s → s ≤ r →
      Real.exp (-c * (r / s) ^ b) ≤ K * (s / r) ^ D := by
  obtain ⟨K, hK, h⟩ := exp_neg_mul_le_inv_rpow hc (D / b)
  refine ⟨K, hK, fun r s hs hrs => ?_⟩
  have ht : 1 ≤ r / s := (one_le_div hs).mpr hrs
  have ht₀ : 0 ≤ r / s := zero_le_one.trans ht
  have hp : 1 ≤ (r / s) ^ b := Real.one_le_rpow ht hb.le
  have hh := h _ hp
  rwa [← Real.inv_rpow ht₀, ← Real.rpow_mul (inv_nonneg.mpr ht₀),
    show b * (D / b) = D by field_simp, inv_div] at hh

/-- The first macroscopic hole and the unexposed reservoir absorb seven powers of the radius
ratio in the bound obtained after conditioning on exact volume. -/
theorem reservoir_term {v r s m : ℝ} (hv : 0 < v) (hr : 0 < r) (hs : 0 < s)
    (hm : r * s ≤ m) (D : ℝ) :
    v ^ (5 / 2 : ℝ) * (s / r) ^ (D + 7) / (m ^ 3 * s ^ 4) ≤
      (v / r ^ 4) ^ (5 / 2 : ℝ) * (s / r) ^ D := by
  have he (x : ℝ) : x ^ (7 : ℝ) = x ^ (7 : ℕ) := Real.rpow_natCast x 7
  have hrpow : (r ^ 4) ^ (5 / 2 : ℝ) = r ^ (10 : ℕ) := by
    rw [← Real.rpow_natCast_mul hr.le 4, show (↑(4 : ℕ) : ℝ) * (5 / 2) = 10 by norm_num]
    exact Real.rpow_natCast r 10
  calc
    _ ≤ v ^ (5 / 2 : ℝ) * (s / r) ^ (D + 7) / ((r * s) ^ 3 * s ^ 4) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      gcongr
    _ = _ := by
      rw [Real.rpow_add (by positivity : 0 < s / r), he, Real.div_rpow hv.le (by positivity), hrpow]
      field_simp

/-- The layer, mean-barrier and large-hole estimates combine at the root-ball scale. -/
theorem three_case_terms {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {B₁ B₂ B₃ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃) (D : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (v r s m : ℝ), 0 < v → 0 < s → s ≤ r → r * s ≤ m →
      B₁ * Real.exp (-c₁ * (r / s) ^ (1 / 2 : ℝ)) +
          B₂ * Real.exp (-c₂ * (r / s) ^ (2 : ℝ)) +
          B₃ * (v ^ (5 / 2 : ℝ) * (s / r) ^ (D + 7) / (m ^ 3 * s ^ 4)) ≤
        K * (1 + v / r ^ 4) ^ (5 / 2 : ℝ) * (s / r) ^ D := by
  obtain ⟨K₁, hK₁, h₁⟩ := barrier_term hc₁ (by norm_num : 0 < (1 / 2 : ℝ)) D
  obtain ⟨K₂, hK₂, h₂⟩ := barrier_term hc₂ (by norm_num : 0 < (2 : ℝ)) D
  refine ⟨B₁ * K₁ + B₂ * K₂ + B₃ + 1, by positivity, fun v r s m hv hs hrs hm => ?_⟩
  have hr := hs.trans_le hrs
  let w := (1 + v / r ^ 4) ^ (5 / 2 : ℝ)
  let t := (s / r) ^ D
  have hw : 1 ≤ w := Real.one_le_rpow (by linarith [div_nonneg hv.le (by positivity :
    0 ≤ r ^ 4)]) (by norm_num)
  have hvw : (v / r ^ 4) ^ (5 / 2 : ℝ) ≤ w := by
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  calc
    _ ≤ B₁ * (K₁ * t) + B₂ * (K₂ * t) + B₃ * ((v / r ^ 4) ^ (5 / 2 : ℝ) * t) := by
      gcongr
      · exact h₁ r s hs hrs
      · exact h₂ r s hs hrs
      · exact reservoir_term hv hr hs hm D
    _ ≤ B₁ * (K₁ * (w * t)) + B₂ * (K₂ * (w * t)) + B₃ * (w * t) := by
      have hwt : t ≤ w * t := by simpa using mul_le_mul_of_nonneg_right hw ht
      gcongr
    _ = (B₁ * K₁ + B₂ * K₂ + B₃) * w * t := by ring
    _ ≤ _ := by
      have hw₀ : 0 ≤ w := zero_le_one.trans hw
      change _ ≤ (B₁ * K₁ + B₂ * K₂ + B₃ + 1) * w * t
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hw₀) ht

end StageB.LemmaG
end PlanarMapsGrowthFragmentations
