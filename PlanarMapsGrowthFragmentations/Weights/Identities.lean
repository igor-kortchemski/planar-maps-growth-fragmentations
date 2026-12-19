/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Weights.Coefficients

/-!
# One-step peeling identities

Vandermonde convolution for generalized binomial coefficients evaluates the finite split sums.
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations

open Finset
open scoped Nat Real

namespace K1Weights

private lemma sqrtThree_ne'' : √3 ≠ 0 := by positivity

private lemma split_sum_decomposition (a : ℕ → ℝ) {m : ℕ} (hm : 3 ≤ m) :
    (∑ k ∈ range m, a (k + 1) * a (m - k)) =
      2 * a 1 * a m + ∑ k ∈ range (m - 2), a (k + 2) * a (m - 1 - k) := by
  have h₁ := sum_range_succ' (fun k => a (k + 1) * a (m - k)) (m - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h₁
  have h₂ := sum_range_succ (fun k => a (k + 2) * a (m - 1 - k)) (m - 2)
  have hr : m - 2 + 1 = m - 1 := by omega
  rw [hr] at h₂
  have ht : (∑ k ∈ range (m - 1), a (k + 1 + 1) * a (m - (k + 1))) =
      ∑ k ∈ range (m - 1), a (k + 2) * a (m - 1 - k) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [show k + 1 + 1 = k + 2 by omega, show m - (k + 1) = m - 1 - k by omega]
  rw [h₁, ht, h₂]
  simp only [show m - 1 - (m - 2) = 1 by omega, show m - 2 + 2 = m by omega,
    Nat.sub_zero, Nat.zero_add]
  ring

private lemma full_sum_decomposition (a : ℕ → ℝ) {m : ℕ} (hm : 3 ≤ m) :
    (∑ k ∈ range (m + 2), a k * a (m + 1 - k)) =
      2 * a 0 * a (m + 1) + 2 * a 1 * a m +
        ∑ k ∈ range (m - 2), a (k + 2) * a (m - 1 - k) := by
  have h₁ := sum_range_succ' (fun k => a k * a (m + 1 - k)) (m + 1)
  have h₂ := sum_range_succ (fun k => a (k + 1) * a (m + 1 - (k + 1))) m
  have ht : (∑ k ∈ range m, a (k + 1) * a (m + 1 - (k + 1))) =
      ∑ k ∈ range m, a (k + 1) * a (m - k) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [show m + 1 - (k + 1) = m - k by omega]
  rw [h₁, h₂, ht]
  simp only [Nat.sub_self, Nat.sub_zero]
  rw [split_sum_decomposition a hm]
  ring

private lemma signed_choose_convolution {m : ℕ} (hm : 3 ≤ m) :
    (∑ k ∈ range (m + 2), d k * d (m + 1 - k)) = 0 := by
  have hv := Ring.add_choose_eq (r := (3 / 2 : ℝ)) (s := (3 / 2 : ℝ))
    (m + 1) (Commute.all _ _)
  rw [show (3 / 2 : ℝ) + 3 / 2 = (3 : ℕ) by norm_num, Ring.choose_natCast,
    Nat.choose_eq_zero_of_lt (by omega : 3 < m + 1)] at hv
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => Ring.choose (3 / 2 : ℝ) i * Ring.choose (3 / 2 : ℝ) j) (m + 1)] at hv
  calc
    (∑ k ∈ range (m + 2), d k * d (m + 1 - k)) =
        (-1 : ℝ) ^ (m + 1) *
          ∑ k ∈ range (m + 2), Ring.choose (3 / 2 : ℝ) k *
            Ring.choose (3 / 2 : ℝ) (m + 1 - k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hkm : k ≤ m + 1 := by simp only [mem_range] at hk; omega
      simp only [d]
      calc
        (-1 : ℝ) ^ k * Ring.choose (3 / 2 : ℝ) k *
            ((-1 : ℝ) ^ (m + 1 - k) * Ring.choose (3 / 2 : ℝ) (m + 1 - k)) =
            ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (m + 1 - k)) *
              (Ring.choose (3 / 2 : ℝ) k * Ring.choose (3 / 2 : ℝ) (m + 1 - k)) := by
          ring
        _ = (-1 : ℝ) ^ (m + 1) *
              (Ring.choose (3 / 2 : ℝ) k * Ring.choose (3 / 2 : ℝ) (m + 1 - k)) := by
          rw [← pow_add, show k + (m + 1 - k) = m + 1 by omega]
    _ = 0 := by rw [← hv]; simp

private lemma qCoeff_convolution {m : ℕ} (hm : 3 ≤ m) :
    (∑ k ∈ range m, qCoeff (k + 1) * qCoeff (m - k)) =
      d m / (12 * (24 * √3)) - 2 * d (m + 1) / (24 * √3) ^ 2 := by
  have hd0 := signed_choose_convolution hm
  rw [full_sum_decomposition d hm, d_zero] at hd0
  have htail : (∑ k ∈ range (m - 2), qCoeff (k + 2) * qCoeff (m - 1 - k)) =
      ∑ k ∈ range (m - 2), d (k + 2) * d (m - 1 - k) / (24 * √3) ^ 2 := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k < m - 2 := mem_range.mp hk
    rw [qCoeff_eq_d (by omega : 2 ≤ k + 2), qCoeff_eq_d (by omega : 2 ≤ m - 1 - k)]
    ring
  rw [split_sum_decomposition qCoeff hm, htail, ← Finset.sum_div,
    qCoeff_eq_d (show 2 ≤ m by omega)]
  have hone := qCoeff_one_sub_d
  linear_combination hd0 / (24 * √3) ^ 2 +
    (2 * d m) / (24 * √3) * hone

/-- The coefficient form of the probability normalization for \(m\geq3\). -/
lemma qCoeff_normalized {m : ℕ} (hm : 3 ≤ m) :
    qCoeff m = qCoeff (m + 1) / √3 +
      12 * ∑ k ∈ range m, qCoeff (k + 1) * qCoeff (m - k) := by
  rw [qCoeff_convolution hm, qCoeff_eq_d (show 2 ≤ m by omega),
    qCoeff_eq_d (show 2 ≤ m + 1 by omega)]
  field_simp [sqrtThree_ne'']
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

end K1Weights
end PlanarMapsGrowthFragmentations
