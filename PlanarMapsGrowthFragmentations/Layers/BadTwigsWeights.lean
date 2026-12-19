/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Weights.Comparisons
public import PlanarMapsGrowthFragmentations.Weights.Kernels

/-!
# Weights for the bad-twig supermartingale

Lemma B3.1 uses `volumeWeight` for good twigs and the perimeter times this weight for bad twigs.
This file records the exact one-step inequalities and the elementary comparisons used there.
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations
namespace BadTwigs

open Finset
open scoped Real

/-- The cubic weight `U(m) = m g(m)` of Lemma B3.1. -/
noncomputable def uWeight (m : ℕ) : ℝ := m * volumeWeight m

/-- The bad-twig weight is strictly positive on actual perimeters. -/
theorem uWeight_pos {m : ℕ} (hm : 1 ≤ m) : 0 < uWeight m := by
  exact mul_pos (by exact_mod_cast (show 0 < m by omega)) (K1Weights.volumeWeight_pos hm)

/-- The bad-twig weight is nonnegative on actual perimeters. -/
theorem uWeight_nonneg {m : ℕ} (hm : 1 ≤ m) : 0 ≤ uWeight m := (uWeight_pos hm).le

/-- The good-twig weight supermartingale identity, before multiplication by `ε p`. -/
theorem volumeWeight_supermean (hZ : PartitionFunction) {m : ℕ} (hm : 1 ≤ m) :
    bNew m * volumeWeight (m + 1) +
      ∑ k ∈ range m, bSplit m k * (volumeWeight (k + 1) + volumeWeight (m - k)) ≤
        volumeWeight m := by
  have h := K1Weights.volumeWeight_mean hZ hm
  have hb := K1Weights.bNew_nonneg hZ hm
  nlinarith

/-- The exact one-step balance identity for `U`, obtained from the proved cycle-weight identity. -/
theorem uWeight_mean (hZ : PartitionFunction) {m : ℕ} (hm : 1 ≤ m) :
    bNew m * uWeight (m + 1) +
      ∑ k ∈ range m, bSplit m k * (uWeight (k + 1) + uWeight (m - k)) = uWeight m := by
  have hc := K1Weights.cycleWeight_mean hZ hm
  have he (q : ℕ) (hq : 1 ≤ q) :
      cycleWeight q = √6 / (3 * √Real.pi) * uWeight q := by
    rw [K1Weights.cycleWeight_eq_sqrt hZ hq]
    rfl
  rw [he m hm] at hc
  have hk : √6 / (3 * √Real.pi) ≠ 0 := by positivity
  apply (mul_left_cancel₀ hk)
  calc
    √6 / (3 * √Real.pi) *
        (bNew m * uWeight (m + 1) +
          ∑ k ∈ range m, bSplit m k * (uWeight (k + 1) + uWeight (m - k))) =
        bNew m * cycleWeight (m + 1) +
          ∑ k ∈ range m, bSplit m k * (cycleWeight (k + 1) + cycleWeight (m - k)) := by
      rw [mul_add, Finset.mul_sum, he (m + 1) (by omega)]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro k hk
        have hkm : k < m := Finset.mem_range.mp hk
        rw [he (k + 1) (by omega), he (m - k) (by omega)]
        ring
    _ = √6 / (3 * √Real.pi) * uWeight m := hc

/-- A newly bad daughter of birth perimeter at most `ε p` has `U(s) ≤ ε p g(s)`. -/
theorem uWeight_le_of_le {ε : ℝ} {p s : ℕ} (hs : 1 ≤ s)
    (hsp : (s : ℝ) ≤ ε * p) : uWeight s ≤ ε * p * volumeWeight s := by
  exact mul_le_mul_of_nonneg_right hsp (K1Weights.volumeWeight_pos hs).le

/-- The cubic lower comparison for `U`, with an explicit absolute constant. -/
theorem cubic_le_uWeight {m : ℕ} (hm : 1 ≤ m) :
    (1 / 6 : ℝ) * (m : ℝ) ^ 3 ≤ uWeight m := by
  obtain ⟨h, -⟩ := K1Weights.volumeWeight_comparison hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  calc
    (1 / 6 : ℝ) * (m : ℝ) ^ 3 = m * ((1 / 6 : ℝ) * m ^ 2) := by ring
    _ ≤ m * volumeWeight m := mul_le_mul_of_nonneg_left h hm0
    _ = uWeight m := rfl

/-- The quadratic upper comparison for `g`, with an explicit absolute constant. -/
theorem volumeWeight_le_cubic_mul {ε : ℝ} {p : ℕ} (hp : 1 ≤ p) (hε : 0 ≤ ε) :
    ε * p * volumeWeight p ≤ 3 * ε * (p : ℝ) ^ 3 := by
  obtain ⟨-, h⟩ := K1Weights.volumeWeight_comparison hp
  have hεp : 0 ≤ ε * (p : ℝ) := mul_nonneg hε (Nat.cast_nonneg p)
  calc
    ε * p * volumeWeight p ≤ ε * p * (3 * (p : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left h hεp
    _ = 3 * ε * (p : ℝ) ^ 3 := by ring

end BadTwigs
end PlanarMapsGrowthFragmentations
