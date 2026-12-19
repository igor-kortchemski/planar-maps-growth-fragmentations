/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Weights.Bounds

/-!
# Uniform weight and splitting estimates for the perimeter drift
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations

open scoped Real

namespace K1Weights

/-- The volume weight multiplied by the square root of the perimeter. -/
noncomputable def driftWeight (m : ℕ) : ℝ := √(m : ℝ) * volumeWeight m

/-- The drift weight is uniformly comparable to the power (m^{5/2}). -/
theorem weight_bounds :
    ∃ c0 : ℝ, 0 < c0 ∧ ∃ C0 : ℝ, 0 < C0 ∧ ∀ m : ℕ, 1 ≤ m →
      c0 * m ^ 2 * √(m : ℝ) ≤ driftWeight m ∧
        driftWeight m ≤ C0 * m ^ 2 * √(m : ℝ) := by
  refine ⟨1 / 6, by norm_num, 3, by norm_num, fun m hm => ?_⟩
  obtain ⟨hl, hu⟩ := volumeWeight_comparison hm
  unfold driftWeight
  rw [mul_comm (√(m : ℝ))]
  exact ⟨mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg _),
    mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg _)⟩

/-- The partition function after cancellation of its exponential and power factors. -/
noncomputable def scaledPartition (p : ℕ) : ℝ := Z p / 12 ^ p * (p : ℝ) ^ (5 / 2 : ℝ)

private lemma partition_factor (p : ℕ) (hp : 1 ≤ p) :
    Z p = 12 ^ p * scaledPartition p / (p : ℝ) ^ (5 / 2 : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  unfold scaledPartition
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hp0 _)]

private lemma scaledPartition_bounds (hZ : PartitionFunction) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, 1 ≤ p →
      c ≤ scaledPartition p ∧ scaledPartition p ≤ C := by
  obtain ⟨c, hc, C, hC, h⟩ := Z_bounds hZ
  refine ⟨c, hc, C, hC, fun p hp => ?_⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have he : (0 : ℝ) < 12 ^ p / (p : ℝ) ^ (5 / 2 : ℝ) :=
    div_pos (by positivity) (Real.rpow_pos_of_pos hp0 _)
  obtain ⟨hl, hu⟩ := h p hp
  rw [partition_factor p hp, Real.rpow_neg hp0.le] at hl hu
  rw [div_eq_mul_inv] at he
  constructor
  · apply (mul_le_mul_iff_right₀ he).mp
    convert hl using 1 <;> ring
  · apply (mul_le_mul_iff_right₀ he).mp
    convert hu using 1 <;> ring

/-- The split probability in terms of the smaller and larger child perimeters. -/
lemma bSplit_scaled {m k : ℕ} (hm : 1 ≤ m) (hk : k < m) :
    bSplit m k =
      (12 * (scaledPartition (k + 1) * scaledPartition (m - k) / scaledPartition m)) *
        (((m : ℝ) / (max (k + 1) (m - k) : ℕ)) ^ (5 / 2 : ℝ) *
          (min (k + 1) (m - k) : ℕ) ^ (-(5 / 2) : ℝ)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hi : (0 : ℝ) < (↑(k + 1) : ℝ) := by positivity
  have hj : (0 : ℝ) < (↑(m - k) : ℝ) := by exact_mod_cast (show 0 < m - k by omega)
  have hs : k + 1 + (m - k) = m + 1 := by omega
  unfold bSplit
  rw [partition_factor (k + 1) (by omega), partition_factor (m - k) (by omega),
    partition_factor m hm]
  have hprod : (12 : ℝ) ^ (k + 1) * 12 ^ (m - k) = 12 ^ m * 12 := by
    rw [← pow_add, hs, pow_succ]
  rw [div_mul_div_comm, ← mul_mul_mul_comm (12 ^ (k + 1)), hprod]
  by_cases h : k + 1 ≤ m - k
  · rw [max_eq_right h, min_eq_left h, Real.div_rpow hm0.le hj.le, Real.rpow_neg hi.le]
    by_cases hz : scaledPartition m = 0
    · simp [hz]
    · field_simp [ne_of_gt (Real.rpow_pos_of_pos hm0 _),
        ne_of_gt (Real.rpow_pos_of_pos hi _), ne_of_gt (Real.rpow_pos_of_pos hj _), hz]
  · have h' : m - k ≤ k + 1 := by omega
    rw [max_eq_left h', min_eq_right h', Real.div_rpow hm0.le hi.le, Real.rpow_neg hj.le]
    by_cases hz : scaledPartition m = 0
    · simp [hz]
    · field_simp [ne_of_gt (Real.rpow_pos_of_pos hm0 _),
        ne_of_gt (Real.rpow_pos_of_pos hi _), ne_of_gt (Real.rpow_pos_of_pos hj _), hz]

/-- Uniform two-sided bounds in terms of the smaller child perimeter. -/
lemma split_bounds (hZ : PartitionFunction) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ∀ k : ℕ, k < m →
      c * (min (k + 1) (m - k) : ℕ) ^ (-(5 / 2) : ℝ) ≤ bSplit m k ∧
      bSplit m k ≤ C * (min (k + 1) (m - k) : ℕ) ^ (-(5 / 2) : ℝ) := by
  obtain ⟨c, hc, C, hC, h⟩ := scaledPartition_bounds hZ
  refine ⟨12 * (c * c / C), by positivity, 12 * (C * C / c) * 2 ^ (5 / 2 : ℝ),
    by positivity, fun m hm k hk => ?_⟩
  obtain ⟨hi, hi'⟩ := h (k + 1) (by omega)
  obtain ⟨hj, hj'⟩ := h (m - k) (by omega)
  obtain ⟨hm₁, hm₂⟩ := h m hm
  have hp : 0 < scaledPartition m := hc.trans_le hm₁
  have hnum : c * c ≤ scaledPartition (k + 1) * scaledPartition (m - k) :=
    mul_le_mul hi hj hc.le (hc.le.trans hi)
  have hnum' : scaledPartition (k + 1) * scaledPartition (m - k) ≤ C * C :=
    mul_le_mul hi' hj' (hc.le.trans hj) hC.le
  have hlo := div_le_div_of_nonneg_left (mul_nonneg hc.le hc.le) hp hm₂
  have hhi := div_le_div_of_nonneg_left (mul_nonneg hC.le hC.le) hc hm₁
  have ha := mul_le_mul_of_nonneg_left
    (hlo.trans (div_le_div_of_nonneg_right hnum hp.le)) (by norm_num : (0 : ℝ) ≤ 12)
  have hb := mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right hnum' hp.le).trans hhi) (by norm_num : (0 : ℝ) ≤ 12)
  have hmax : max (k + 1) (m - k) ≤ m := max_le (by omega) (by omega)
  have hmax₂ : m ≤ 2 * max (k + 1) (m - k) := by
    have := le_max_left (k + 1) (m - k)
    have := le_max_right (k + 1) (m - k)
    omega
  have hpos : (0 : ℝ) < (max (k + 1) (m - k) : ℕ) := by
    exact_mod_cast (show 0 < max (k + 1) (m - k) by omega)
  have hr₁ : 1 ≤ (m : ℝ) / (max (k + 1) (m - k) : ℕ) :=
    (one_le_div hpos).mpr (by exact_mod_cast hmax)
  have hr₂ : (m : ℝ) / (max (k + 1) (m - k) : ℕ) ≤ 2 :=
    (div_le_iff₀ hpos).mpr (by exact_mod_cast hmax₂)
  have hr₀ := zero_le_one.trans hr₁
  have hrl := Real.rpow_le_rpow zero_le_one hr₁ (by norm_num : (0 : ℝ) ≤ 5 / 2)
  have hru := Real.rpow_le_rpow hr₀ hr₂ (by norm_num : (0 : ℝ) ≤ 5 / 2)
  rw [Real.one_rpow] at hrl
  rw [bSplit_scaled hm hk, ← mul_assoc]
  constructor
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa only [mul_one] using
      mul_le_mul ha hrl zero_le_one (le_trans (by positivity) ha)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul hb hru (zero_le_one.trans hrl) (by positivity)) (by positivity)

/-- Each ordered split is bounded by the inverse (5/2) power of the smaller perimeter. -/
theorem split_bound (hZ : PartitionFunction) :
    ∃ C2 : ℝ, 0 < C2 ∧ ∀ m : ℕ, 1 ≤ m → ∀ k : ℕ, k < m →
      bSplit m k ≤ C2 * (min (k + 1) (m - k) : ℕ) ^ (-(5 / 2) : ℝ) := by
  obtain ⟨c, _, C, hC, h⟩ := split_bounds hZ
  exact ⟨C, hC, fun m hm k hk => (h m hm k hk).2⟩

end K1Weights
end PlanarMapsGrowthFragmentations
