/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Weights.Identities

/-!
# Weighted Vandermonde convolutions

This file evaluates the two ordered split sums attached to `g` and to `m * g(m)`.
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations

open Finset
open scoped Nat Real

namespace K1Weights

private lemma sqrtThree_ne₃ : √3 ≠ 0 := by positivity

noncomputable def cross (a b : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ range m, a (k + 1) * b (m - k)

private lemma cross_decomposition (a b : ℕ → ℝ) {m : ℕ} (hm : 3 ≤ m) :
    cross a b m = a 1 * b m + a m * b 1 +
      ∑ k ∈ range (m - 2), a (k + 2) * b (m - 1 - k) := by
  have h₁ := sum_range_succ' (fun k => a (k + 1) * b (m - k)) (m - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h₁
  have h₂ := sum_range_succ (fun k => a (k + 2) * b (m - 1 - k)) (m - 2)
  have hr : m - 2 + 1 = m - 1 := by omega
  rw [hr] at h₂
  have ht : (∑ k ∈ range (m - 1), a (k + 1 + 1) * b (m - (k + 1))) =
      ∑ k ∈ range (m - 1), a (k + 2) * b (m - 1 - k) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [show k + 1 + 1 = k + 2 by omega, show m - (k + 1) = m - 1 - k by omega]
  rw [cross, h₁, ht, h₂]
  simp only [show m - 1 - (m - 2) = 1 by omega, show m - 2 + 2 = m by omega,
    Nat.sub_zero, Nat.zero_add]
  ring

private lemma full_cross_decomposition (a b : ℕ → ℝ) {m : ℕ} (hm : 3 ≤ m) :
    (∑ k ∈ range (m + 2), a k * b (m + 1 - k)) =
      a 0 * b (m + 1) + a 1 * b m + a m * b 1 + a (m + 1) * b 0 +
        ∑ k ∈ range (m - 2), a (k + 2) * b (m - 1 - k) := by
  have h₁ := sum_range_succ' (fun k => a k * b (m + 1 - k)) (m + 1)
  have h₂ := sum_range_succ (fun k => a (k + 1) * b (m + 1 - (k + 1))) m
  have ht : (∑ k ∈ range m, a (k + 1) * b (m + 1 - (k + 1))) =
      ∑ k ∈ range m, a (k + 1) * b (m - k) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [show m + 1 - (k + 1) = m - k by omega]
  rw [h₁, h₂, ht]
  simp only [Nat.sub_self, Nat.sub_zero]
  have hs := cross_decomposition a b hm
  rw [cross] at hs
  rw [hs]
  ring

private lemma signed_ed_convolution {N : ℕ} (hN : 2 ≤ N) :
    (∑ k ∈ range (N + 1), e k * d (N - k)) = 0 := by
  have hv := Ring.add_choose_eq (r := (-(1 / 2) : ℝ)) (s := (3 / 2 : ℝ))
    N (Commute.all _ _)
  rw [show -(1 / 2 : ℝ) + 3 / 2 = (1 : ℕ) by norm_num, Ring.choose_natCast,
    Nat.choose_eq_zero_of_lt (by omega : 1 < N)] at hv
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => Ring.choose (-(1 / 2) : ℝ) i * Ring.choose (3 / 2 : ℝ) j) N] at hv
  calc
    (∑ k ∈ range (N + 1), e k * d (N - k)) =
        (-1 : ℝ) ^ N * ∑ k ∈ range (N + 1),
          Ring.choose (-(1 / 2) : ℝ) k * Ring.choose (3 / 2 : ℝ) (N - k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hkN : k ≤ N := by simp only [mem_range] at hk; omega
      simp only [e, d]
      calc
        (-1 : ℝ) ^ k * Ring.choose (-(1 / 2) : ℝ) k *
            ((-1 : ℝ) ^ (N - k) * Ring.choose (3 / 2 : ℝ) (N - k)) =
            ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (N - k)) *
              (Ring.choose (-(1 / 2) : ℝ) k * Ring.choose (3 / 2 : ℝ) (N - k)) := by
          ring
        _ = (-1 : ℝ) ^ N *
              (Ring.choose (-(1 / 2) : ℝ) k * Ring.choose (3 / 2 : ℝ) (N - k)) := by
          rw [← pow_add, show k + (N - k) = N by omega]
    _ = 0 := by rw [← hv]; simp

private noncomputable def f (p : ℕ) : ℝ :=
  (-1 : ℝ) ^ p * Ring.choose (-(3 / 2) : ℝ) p

private lemma e_weight (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * e (k + 1) = f k / 2 := by
  have h := Ring.choose_smul_choose (-(1 / 2) : ℝ) (n := k + 1) (k := 1) (by omega)
  simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right] at h
  simp only [e, f, pow_succ]
  push_cast at h ⊢
  norm_num at h ⊢
  linear_combination -(-1 : ℝ) ^ k * h

private lemma signed_fd_convolution {N : ℕ} (hN : 1 ≤ N) :
    (∑ k ∈ range (N + 1), f k * d (N - k)) = 0 := by
  have hv := Ring.add_choose_eq (r := (-(3 / 2) : ℝ)) (s := (3 / 2 : ℝ))
    N (Commute.all _ _)
  rw [show -(3 / 2 : ℝ) + 3 / 2 = (0 : ℕ) by norm_num, Ring.choose_natCast,
    Nat.choose_eq_zero_of_lt (by omega : 0 < N)] at hv
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => Ring.choose (-(3 / 2) : ℝ) i * Ring.choose (3 / 2 : ℝ) j) N] at hv
  calc
    (∑ k ∈ range (N + 1), f k * d (N - k)) =
        (-1 : ℝ) ^ N * ∑ k ∈ range (N + 1),
          Ring.choose (-(3 / 2) : ℝ) k * Ring.choose (3 / 2 : ℝ) (N - k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hkN : k ≤ N := by simp only [mem_range] at hk; omega
      simp only [f, d]
      calc
        (-1 : ℝ) ^ k * Ring.choose (-(3 / 2) : ℝ) k *
            ((-1 : ℝ) ^ (N - k) * Ring.choose (3 / 2 : ℝ) (N - k)) =
            ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (N - k)) *
              (Ring.choose (-(3 / 2) : ℝ) k * Ring.choose (3 / 2 : ℝ) (N - k)) := by
          ring
        _ = (-1 : ℝ) ^ N *
              (Ring.choose (-(3 / 2) : ℝ) k * Ring.choose (3 / 2 : ℝ) (N - k)) := by
          rw [← pow_add, show k + (N - k) = N by omega]
    _ = 0 := by rw [← hv]; simp

private lemma weighted_ed_convolution {N : ℕ} (hN : 2 ≤ N) :
    (∑ k ∈ range (N + 1), (k : ℝ) * e k * d (N - k)) = 0 := by
  have h := signed_fd_convolution (N := N - 1) (by omega)
  have h₁ := sum_range_succ' (fun k => (k : ℝ) * e k * d (N - k)) N
  rw [h₁]
  simp only [Nat.cast_zero, zero_mul]
  have ht : (∑ k ∈ range N, ((k + 1 : ℕ) : ℝ) * e (k + 1) * d (N - (k + 1))) =
      (1 / 2 : ℝ) * ∑ k ∈ range N, f k * d (N - 1 - k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [e_weight]
    have hNk : N - (k + 1) = N - 1 - k := by omega
    rw [hNk]
    ring
  rw [ht]
  have hN' : N - 1 + 1 = N := by omega
  rw [hN'] at h
  rw [h]
  ring

private lemma weighted_de_convolution {N : ℕ} (hN : 2 ≤ N) :
    (∑ k ∈ range (N + 1), d k * (((N - k : ℕ) : ℝ) * e (N - k))) = 0 := by
  have h := weighted_ed_convolution hN
  rw [← h]
  rw [← Finset.sum_range_reflect (fun k => d k * (((N - k : ℕ) : ℝ) * e (N - k))) (N + 1)]
  apply Finset.sum_congr rfl
  intro k hk
  have hkN : k ≤ N := by simp only [mem_range] at hk; omega
  rw [show N + 1 - 1 - k = N - k by omega, show N - (N - k) = k by omega]
  ring

/-- `qCoeff * volumeWeight` is the minus-one-half coefficient, with no exceptional index. -/
lemma qCoeff_volume_eq_e {p : ℕ} (hp : 1 ≤ p) :
    qCoeff p * volumeWeight p = e p / (24 * √3) := by
  have h := uCoeff_eq_e hp
  have hpp : (0 : ℝ) < p := by positivity
  unfold uCoeff at h
  have hp' : (p : ℝ) ≠ 0 := hpp.ne'
  calc
    qCoeff p * volumeWeight p = (qCoeff p * (p * volumeWeight p)) / p := by
      field_simp
    _ = (p * e p / (24 * √3)) / p := by rw [h]
    _ = e p / (24 * √3) := by field_simp

private lemma tail_volume_q {m : ℕ} (hm : 3 ≤ m) :
    (∑ k ∈ range (m - 2), (qCoeff (k + 2) * volumeWeight (k + 2)) * qCoeff (m - 1 - k)) =
      ∑ k ∈ range (m - 2), (e (k + 2) / (24 * √3)) * (d (m - 1 - k) / (24 * √3)) := by
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k < m - 2 := mem_range.mp hk
  rw [qCoeff_volume_eq_e (by omega), qCoeff_eq_d (show 2 ≤ m - 1 - k by omega)]

private lemma tail_q_volume {m : ℕ} (hm : 3 ≤ m) :
    (∑ k ∈ range (m - 2), qCoeff (k + 2) * (qCoeff (m - 1 - k) * volumeWeight (m - 1 - k))) =
      ∑ k ∈ range (m - 2), (d (k + 2) / (24 * √3)) * (e (m - 1 - k) / (24 * √3)) := by
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k < m - 2 := mem_range.mp hk
  rw [qCoeff_eq_d (show 2 ≤ k + 2 by omega), qCoeff_volume_eq_e (by omega)]

private lemma tail_u_q {m : ℕ} (hm : 3 ≤ m) :
    (∑ k ∈ range (m - 2), uCoeff (k + 2) * qCoeff (m - 1 - k)) =
      ∑ k ∈ range (m - 2), ((k + 2 : ℕ) : ℝ) * e (k + 2) / (24 * √3) *
        (d (m - 1 - k) / (24 * √3)) := by
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k < m - 2 := mem_range.mp hk
  rw [uCoeff_eq_e (by omega), qCoeff_eq_d (show 2 ≤ m - 1 - k by omega)]

private lemma tail_q_u {m : ℕ} (hm : 3 ≤ m) :
    (∑ k ∈ range (m - 2), qCoeff (k + 2) * uCoeff (m - 1 - k)) =
      ∑ k ∈ range (m - 2), (d (k + 2) / (24 * √3)) *
        (((m - 1 - k : ℕ) : ℝ) * e (m - 1 - k) / (24 * √3)) := by
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k < m - 2 := mem_range.mp hk
  rw [qCoeff_eq_d (show 2 ≤ k + 2 by omega), uCoeff_eq_e (by omega)]

private lemma volume_split {m : ℕ} (hm : 3 ≤ m) :
    cross (fun p => qCoeff p * volumeWeight p) qCoeff m +
      cross qCoeff (fun p => qCoeff p * volumeWeight p) m =
      -2 * d (m + 1) / (24 * √3) ^ 2 - 2 * e (m + 1) / (24 * √3) ^ 2 +
        2 * (qCoeff 1 - d 1 / (24 * √3)) * e m / (24 * √3) := by
  have he := signed_ed_convolution (N := m + 1) (by omega)
  have hde : (∑ k ∈ range (m + 2), d k * e (m + 1 - k)) = 0 := by
    calc
      (∑ k ∈ range (m + 2), d k * e (m + 1 - k)) =
          ∑ k ∈ range (m + 2), e k * d (m + 1 - k) := by
        rw [← Finset.sum_range_reflect (fun k => d k * e (m + 1 - k)) (m + 2)]
        apply Finset.sum_congr rfl
        intro k hk
        have hkN : k ≤ m + 1 := by simp only [mem_range] at hk; omega
        rw [show m + 2 - 1 - k = m + 1 - k by omega,
          show m + 1 - (m + 1 - k) = k by omega]
        ring
      _ = 0 := he
  rw [full_cross_decomposition e d hm] at he
  rw [full_cross_decomposition d e hm] at hde
  rw [cross_decomposition, cross_decomposition]
  rw [tail_volume_q hm, tail_q_volume hm]
  rw [qCoeff_volume_eq_e (show 1 ≤ 1 by norm_num), qCoeff_volume_eq_e (show 1 ≤ m by omega)]
  rw [qCoeff_eq_d (show 2 ≤ m by omega)]
  rw [d_zero, e_zero] at he hde
  simp_rw [div_mul_div_comm]
  rw [← Finset.sum_div, ← Finset.sum_div]
  have hone := qCoeff_one_sub_d
  have hq : qCoeff 1 = d 1 / (24 * √3) + 1 / 24 := by linarith
  rw [hq]
  linear_combination he / (24 * √3) ^ 2 + hde / (24 * √3) ^ 2
  all_goals omega

private lemma cubic_split {m : ℕ} (hm : 3 ≤ m) :
    cross uCoeff qCoeff m + cross qCoeff uCoeff m =
      -2 * (m + 1 : ℝ) * e (m + 1) / (24 * √3) ^ 2 +
        2 * (m : ℝ) * (qCoeff 1 - d 1 / (24 * √3)) * e m / (24 * √3) := by
  have h₁ := weighted_ed_convolution (N := m + 1) (by omega)
  have h₂ := weighted_de_convolution (N := m + 1) (by omega)
  rw [full_cross_decomposition (fun k => (k : ℝ) * e k) d hm] at h₁
  rw [full_cross_decomposition d (fun k => (k : ℝ) * e k) hm] at h₂
  rw [cross_decomposition, cross_decomposition]
  rw [tail_u_q hm, tail_q_u hm]
  rw [uCoeff_eq_e (show 1 ≤ 1 by norm_num), uCoeff_eq_e (show 1 ≤ m by omega)]
  rw [qCoeff_eq_d (show 2 ≤ m by omega)]
  rw [d_zero, e_zero] at h₁ h₂
  simp_rw [div_mul_div_comm]
  rw [← Finset.sum_div, ← Finset.sum_div]
  have hone := qCoeff_one_sub_d
  have hq : qCoeff 1 = d 1 / (24 * √3) + 1 / 24 := by linarith
  rw [hq]
  push_cast at h₁ h₂ ⊢
  linear_combination h₁ / (24 * √3) ^ 2 + h₂ / (24 * √3) ^ 2
  all_goals omega

/-- Coefficient form of the volume one-step identity, for \(m\geq3\). -/
lemma qCoeff_volume_normalized {m : ℕ} (hm : 3 ≤ m) :
    qCoeff m * volumeWeight m =
      (qCoeff (m + 1) * volumeWeight (m + 1) + qCoeff (m + 1)) / √3 +
        12 * (cross (fun p => qCoeff p * volumeWeight p) qCoeff m +
          cross qCoeff (fun p => qCoeff p * volumeWeight p) m) := by
  rw [volume_split hm, qCoeff_volume_eq_e (show 1 ≤ m by omega),
    qCoeff_volume_eq_e (show 1 ≤ m + 1 by omega), qCoeff_eq_d (show 2 ≤ m + 1 by omega)]
  rw [qCoeff_one_sub_d]
  field_simp [sqrtThree_ne₃]
  ring

/-- Coefficient form of the `m * g(m)` conservation law, for \(m\geq3\). -/
lemma uCoeff_normalized {m : ℕ} (hm : 3 ≤ m) :
    uCoeff m = uCoeff (m + 1) / √3 + 12 * (cross uCoeff qCoeff m + cross qCoeff uCoeff m) := by
  rw [cubic_split hm, uCoeff_eq_e (show 1 ≤ m by omega),
    uCoeff_eq_e (show 1 ≤ m + 1 by omega), qCoeff_one_sub_d]
  push_cast
  field_simp [sqrtThree_ne₃]
  ring

end K1Weights
end PlanarMapsGrowthFragmentations
