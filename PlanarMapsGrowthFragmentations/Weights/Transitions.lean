/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Weights.Convolutions

/-!
# The one-step identities of peeling

The generic identities are transferred from coefficient convolutions for perimeters at least three.
The two small perimeters are checked directly.
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations

open Finset
open scoped Real

namespace K1Weights

private lemma sqrtThree_ne₄ : √3 ≠ 0 := by positivity

private lemma q_bNew (hZ : PartitionFunction) {m : ℕ} (hm : 1 ≤ m) :
    qCoeff m * bNew m = qCoeff (m + 1) / √3 := by
  rw [bNew, z_eq_zClosed hZ (by omega), z_eq_zClosed hZ (by omega)]
  unfold qCoeff criticalWeight
  rw [pow_succ]
  field_simp [zClosed_ne_zero (by omega), sqrtThree_ne₄]

private lemma q_bSplit (hZ : PartitionFunction) {m k : ℕ} (hm : 1 ≤ m) (hk : k < m) :
    qCoeff m * bSplit m k = 12 * (qCoeff (k + 1) * qCoeff (m - k)) := by
  have hij : k + 1 + (m - k) = m + 1 := by omega
  rw [bSplit, z_eq_zClosed hZ (by omega), z_eq_zClosed hZ (by omega),
    z_eq_zClosed hZ (by omega)]
  unfold qCoeff
  calc
    zClosed m / 12 ^ m * (zClosed (k + 1) * zClosed (m - k) / zClosed m) =
        zClosed (k + 1) * zClosed (m - k) / 12 ^ m := by
      field_simp [zClosed_ne_zero (by omega)]
    _ = 12 * (zClosed (k + 1) / 12 ^ (k + 1) * (zClosed (m - k) / 12 ^ (m - k))) := by
      rw [div_mul_div_comm, ← pow_add, hij, pow_succ]
      field_simp

private lemma peelMean_q (hZ : PartitionFunction) (w : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    qCoeff m * (bNew m * w (m + 1) +
      ∑ k ∈ range m, bSplit m k * (w (k + 1) + w (m - k))) =
      qCoeff (m + 1) * w (m + 1) / √3 +
        12 * (cross (fun p => qCoeff p * w p) qCoeff m +
          cross qCoeff (fun p => qCoeff p * w p) m) := by
  rw [mul_add, Finset.mul_sum]
  calc
    qCoeff m * (bNew m * w (m + 1)) +
        ∑ x ∈ range m, qCoeff m * (bSplit m x * (w (x + 1) + w (m - x))) =
        qCoeff m * bNew m * w (m + 1) +
          ∑ x ∈ range m, 12 * (qCoeff (x + 1) * qCoeff (m - x)) *
            (w (x + 1) + w (m - x)) := by
      simp only [mul_assoc]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      rw [← mul_assoc, q_bSplit hZ hm (mem_range.mp hk)]
      ring
    _ = qCoeff (m + 1) * w (m + 1) / √3 +
          12 * ∑ k ∈ range m, (qCoeff (k + 1) * qCoeff (m - k) *
            (w (k + 1) + w (m - k))) := by
      rw [q_bNew hZ hm, Finset.mul_sum]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro k hk
        ring
    _ = _ := by
      unfold cross
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      ring

private lemma probability_three (hZ : PartitionFunction) {m : ℕ} (hm : 3 ≤ m) :
    bNew m + ∑ k ∈ range m, bSplit m k + (if m = 2 then bClose else 0) = 1 := by
  have hm1 : 1 ≤ m := by omega
  have hq : qCoeff m ≠ 0 := qCoeff_ne_zero hm1
  apply (mul_left_cancel₀ hq)
  calc
    qCoeff m * (bNew m + ∑ k ∈ range m, bSplit m k + (if m = 2 then bClose else 0)) =
        qCoeff m * bNew m + ∑ k ∈ range m, qCoeff m * bSplit m k := by
      simp only [show m ≠ 2 by omega, ↓reduceIte, add_zero, mul_add, Finset.mul_sum]
    _ = qCoeff (m + 1) / √3 +
          12 * ∑ k ∈ range m, qCoeff (k + 1) * qCoeff (m - k) := by
      rw [q_bNew hZ hm1]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [q_bSplit hZ hm1 (mem_range.mp hk)]
    _ = qCoeff m := (qCoeff_normalized hm).symm
    _ = qCoeff m * 1 := by ring

private lemma cross_cycle_left (hZ : PartitionFunction) (m : ℕ) :
    cross (fun p => qCoeff p * cycleWeight p) qCoeff m =
      (√6 / (3 * √Real.pi)) * cross uCoeff qCoeff m := by
  unfold cross
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  change qCoeff (k + 1) * cycleWeight (k + 1) * qCoeff (m - k) = _
  rw [cycleWeight_eq_sqrt hZ (show 1 ≤ k + 1 by omega)]
  unfold uCoeff
  ring

private lemma cross_cycle_right (hZ : PartitionFunction) (m : ℕ) :
    cross qCoeff (fun p => qCoeff p * cycleWeight p) m =
      (√6 / (3 * √Real.pi)) * cross qCoeff uCoeff m := by
  unfold cross
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  change qCoeff (k + 1) * (qCoeff (m - k) * cycleWeight (m - k)) = _
  rw [cycleWeight_eq_sqrt hZ (show 1 ≤ m - k by simp only [mem_range] at hk; omega)]
  unfold uCoeff
  ring

private lemma cubic_three (hZ : PartitionFunction) {m : ℕ} (hm : 3 ≤ m) :
    bNew m * cycleWeight (m + 1) +
      ∑ k ∈ range m, bSplit m k * (cycleWeight (k + 1) + cycleWeight (m - k)) =
        cycleWeight m := by
  have hm1 : 1 ≤ m := by omega
  have h := peelMean_q hZ cycleWeight (by omega)
  have hu := uCoeff_normalized hm
  have hq : qCoeff m ≠ 0 := qCoeff_ne_zero hm1
  have hf (p : ℕ) (hp : 1 ≤ p) :
      qCoeff p * cycleWeight p = (√6 / (3 * √Real.pi)) * uCoeff p := by
    rw [cycleWeight_eq_sqrt hZ hp]
    unfold uCoeff
    ring
  rw [cross_cycle_left hZ, cross_cycle_right hZ, hf (m + 1) (by omega)] at h
  apply (mul_left_cancel₀ hq)
  rw [h, hf m hm1, hu]
  ring

private lemma volume_three (hZ : PartitionFunction) {m : ℕ} (hm : 3 ≤ m) :
    bNew m * (1 + volumeWeight (m + 1)) +
      ∑ k ∈ range m, bSplit m k * (volumeWeight (k + 1) + volumeWeight (m - k)) =
        volumeWeight m := by
  have hm1 : 1 ≤ m := by omega
  have h := peelMean_q hZ volumeWeight (by omega)
  have hv := qCoeff_volume_normalized hm
  have hq : qCoeff m ≠ 0 := qCoeff_ne_zero hm1
  apply (mul_left_cancel₀ hq)
  calc
    qCoeff m * (bNew m * (1 + volumeWeight (m + 1)) +
        ∑ k ∈ range m, bSplit m k * (volumeWeight (k + 1) + volumeWeight (m - k))) =
        qCoeff m * bNew m + qCoeff m * (bNew m * volumeWeight (m + 1) +
          ∑ k ∈ range m, bSplit m k * (volumeWeight (k + 1) + volumeWeight (m - k))) := by
      ring
    _ = qCoeff (m + 1) / √3 + (qCoeff (m + 1) * volumeWeight (m + 1) / √3 +
          12 * (cross (fun p => qCoeff p * volumeWeight p) qCoeff m +
            cross qCoeff (fun p => qCoeff p * volumeWeight p) m)) := by
      rw [q_bNew hZ hm1, h]
    _ = (qCoeff (m + 1) * volumeWeight (m + 1) + qCoeff (m + 1)) / √3 +
          12 * (cross (fun p => qCoeff p * volumeWeight p) qCoeff m +
            cross qCoeff (fun p => qCoeff p * volumeWeight p) m) := by ring
    _ = qCoeff m * volumeWeight m := hv.symm


private lemma e_three : e 3 = 5 / 16 := by
  have h := esc 2
  rw [e_two] at h
  norm_num at h ⊢
  linarith

private lemma qCoeff_three : qCoeff 3 = 1 / (384 * √3) := by
  have hd : d 3 = 1 / 16 := by
    have h := dsc 2
    rw [d_two] at h
    norm_num at h ⊢
    linarith
  rw [qCoeff_eq_d (show 2 ≤ 3 by norm_num), hd]
  ring

private lemma uCoeff_three : uCoeff 3 = 5 / (128 * √3) := by
  rw [uCoeff_eq_e (show 1 ≤ 3 by norm_num), e_three]
  norm_num
  ring

private lemma uCoeff_normalized_one :
    uCoeff 1 = uCoeff 2 / √3 + 12 * (cross uCoeff qCoeff 1 + cross qCoeff uCoeff 1) := by
  norm_num [cross, Finset.sum_range_succ, qCoeff_one, qCoeff_two, uCoeff_one, uCoeff_two]
  field_simp [sqrtThree_ne₄]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

private lemma uCoeff_normalized_two :
    uCoeff 2 = uCoeff 3 / √3 + 12 * (cross uCoeff qCoeff 2 + cross qCoeff uCoeff 2) := by
  norm_num [cross, Finset.sum_range_succ, qCoeff_one, qCoeff_two, uCoeff_one, uCoeff_two,
    uCoeff_three]
  field_simp [sqrtThree_ne₄]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

private lemma qCoeff_volume_normalized_one :
    qCoeff 1 * volumeWeight 1 =
      (qCoeff 2 * volumeWeight 2 + qCoeff 2) / √3 +
        12 * (cross (fun p => qCoeff p * volumeWeight p) qCoeff 1 +
          cross qCoeff (fun p => qCoeff p * volumeWeight p) 1) := by
  norm_num [cross, Finset.sum_range_succ]
  rw [qCoeff_volume_eq_e (show 1 ≤ 1 by norm_num),
    qCoeff_volume_eq_e (show 1 ≤ 2 by norm_num), qCoeff_one, qCoeff_two]
  rw [e_one, e_two]
  field_simp [sqrtThree_ne₄]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

private lemma qCoeff_volume_normalized_two :
    qCoeff 2 * volumeWeight 2 =
      (qCoeff 3 * volumeWeight 3 + qCoeff 3) / √3 +
        12 * (cross (fun p => qCoeff p * volumeWeight p) qCoeff 2 +
          cross qCoeff (fun p => qCoeff p * volumeWeight p) 2) := by
  norm_num [cross, Finset.sum_range_succ]
  rw [qCoeff_volume_eq_e (show 1 ≤ 2 by norm_num),
    qCoeff_volume_eq_e (show 1 ≤ 3 by norm_num), qCoeff_volume_eq_e (show 1 ≤ 1 by norm_num)]
  rw [e_one, e_two, e_three, qCoeff_one, qCoeff_two, qCoeff_three]
  field_simp [sqrtThree_ne₄]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

private lemma q_bClose (hZ : PartitionFunction) : qCoeff 2 * bClose = 1 / 144 := by
  rw [bClose, z_eq_zClosed hZ (by norm_num)]
  rw [qCoeff, zClosed_two]
  norm_num
  field_simp [sqrtThree_ne₄]

private lemma probability_one (hZ : PartitionFunction) :
    bNew 1 + ∑ k ∈ range 1, bSplit 1 k + (if 1 = 2 then bClose else 0) = 1 := by
  have hq : qCoeff 1 ≠ 0 := qCoeff_ne_zero (by norm_num)
  apply (mul_left_cancel₀ hq)
  calc
    qCoeff 1 * (bNew 1 + ∑ k ∈ range 1, bSplit 1 k + (if 1 = 2 then bClose else 0)) =
        qCoeff 1 * bNew 1 + qCoeff 1 * bSplit 1 0 := by
      norm_num [Finset.sum_range_succ]
      ring
    _ = qCoeff 2 / √3 + 12 * (qCoeff 1 * qCoeff 1) := by
      rw [q_bNew hZ (by norm_num), q_bSplit hZ (by norm_num) (by norm_num)]
    _ = qCoeff 1 := by
      rw [qCoeff_one, qCoeff_two]
      field_simp [sqrtThree_ne₄]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    _ = qCoeff 1 * 1 := by ring

private lemma probability_two (hZ : PartitionFunction) :
    bNew 2 + ∑ k ∈ range 2, bSplit 2 k + (if 2 = 2 then bClose else 0) = 1 := by
  have hq : qCoeff 2 ≠ 0 := qCoeff_ne_zero (by norm_num)
  apply (mul_left_cancel₀ hq)
  calc
    qCoeff 2 * (bNew 2 + ∑ k ∈ range 2, bSplit 2 k + (if 2 = 2 then bClose else 0)) =
        qCoeff 2 * bNew 2 + (qCoeff 2 * bSplit 2 0 + qCoeff 2 * bSplit 2 1) +
          qCoeff 2 * bClose := by norm_num [Finset.sum_range_succ]; ring
    _ = qCoeff 3 / √3 + (12 * (qCoeff 1 * qCoeff 2) + 12 * (qCoeff 2 * qCoeff 1)) + 1 / 144 := by
      rw [q_bNew hZ (by norm_num), q_bSplit hZ (by norm_num) (by norm_num),
        q_bSplit hZ (by norm_num) (by norm_num), q_bClose hZ]
    _ = qCoeff 2 := by
      rw [qCoeff_one, qCoeff_two, qCoeff_three]
      field_simp [sqrtThree_ne₄]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    _ = qCoeff 2 * 1 := by ring

private lemma cubic_of_normalized (hZ : PartitionFunction) {m : ℕ} (hm : 1 ≤ m)
    (hu : uCoeff m = uCoeff (m + 1) / √3 +
      12 * (cross uCoeff qCoeff m + cross qCoeff uCoeff m)) :
    bNew m * cycleWeight (m + 1) +
      ∑ k ∈ range m, bSplit m k * (cycleWeight (k + 1) + cycleWeight (m - k)) =
        cycleWeight m := by
  have h := peelMean_q hZ cycleWeight hm
  have hq : qCoeff m ≠ 0 := qCoeff_ne_zero hm
  have hf (p : ℕ) (hp : 1 ≤ p) :
      qCoeff p * cycleWeight p = (√6 / (3 * √Real.pi)) * uCoeff p := by
    rw [cycleWeight_eq_sqrt hZ hp]
    unfold uCoeff
    ring
  rw [cross_cycle_left hZ, cross_cycle_right hZ, hf (m + 1) (by omega)] at h
  apply (mul_left_cancel₀ hq)
  rw [h, hf m hm, hu]
  ring

private lemma volume_of_normalized (hZ : PartitionFunction) {m : ℕ} (hm : 1 ≤ m)
    (hv : qCoeff m * volumeWeight m =
      (qCoeff (m + 1) * volumeWeight (m + 1) + qCoeff (m + 1)) / √3 +
        12 * (cross (fun p => qCoeff p * volumeWeight p) qCoeff m +
          cross qCoeff (fun p => qCoeff p * volumeWeight p) m)) :
    bNew m * (1 + volumeWeight (m + 1)) +
      ∑ k ∈ range m, bSplit m k * (volumeWeight (k + 1) + volumeWeight (m - k)) =
        volumeWeight m := by
  have h := peelMean_q hZ volumeWeight hm
  have hq : qCoeff m ≠ 0 := qCoeff_ne_zero hm
  apply (mul_left_cancel₀ hq)
  calc
    qCoeff m * (bNew m * (1 + volumeWeight (m + 1)) +
        ∑ k ∈ range m, bSplit m k * (volumeWeight (k + 1) + volumeWeight (m - k))) =
        qCoeff m * bNew m + qCoeff m * (bNew m * volumeWeight (m + 1) +
          ∑ k ∈ range m, bSplit m k * (volumeWeight (k + 1) + volumeWeight (m - k))) := by
      ring
    _ = qCoeff (m + 1) / √3 + (qCoeff (m + 1) * volumeWeight (m + 1) / √3 +
          12 * (cross (fun p => qCoeff p * volumeWeight p) qCoeff m +
            cross qCoeff (fun p => qCoeff p * volumeWeight p) m)) := by
      rw [q_bNew hZ hm, h]
    _ = (qCoeff (m + 1) * volumeWeight (m + 1) + qCoeff (m + 1)) / √3 +
          12 * (cross (fun p => qCoeff p * volumeWeight p) qCoeff m +
            cross qCoeff (fun p => qCoeff p * volumeWeight p) m) := by ring
    _ = qCoeff m * volumeWeight m := hv.symm

/-- One peeling step has total probability one. -/
theorem peeling_probabilities (hZ : PartitionFunction) {m : ℕ} (hm : 1 ≤ m) :
    bNew m + ∑ k ∈ range m, bSplit m k + (if m = 2 then bClose else 0) = 1 := by
  by_cases h1 : m = 1
  · subst m
    exact probability_one hZ
  by_cases h2 : m = 2
  · subst m
    exact probability_two hZ
  · exact probability_three hZ (by omega)

/-- The cubic perimeter weight is preserved in mean by one peeling step. -/
theorem cycleWeight_mean (hZ : PartitionFunction) {m : ℕ} (hm : 1 ≤ m) :
    bNew m * cycleWeight (m + 1) +
      ∑ k ∈ range m, bSplit m k * (cycleWeight (k + 1) + cycleWeight (m - k)) =
        cycleWeight m := by
  by_cases h1 : m = 1
  · subst m
    exact cubic_of_normalized hZ (by norm_num) uCoeff_normalized_one
  by_cases h2 : m = 2
  · subst m
    exact cubic_of_normalized hZ (by norm_num) uCoeff_normalized_two
  · exact cubic_of_normalized hZ (by omega) (uCoeff_normalized (by omega))

/-- The volume weight decreases by exactly the new inner-vertex contribution. -/
theorem volumeWeight_mean (hZ : PartitionFunction) {m : ℕ} (hm : 1 ≤ m) :
    bNew m * (1 + volumeWeight (m + 1)) +
      ∑ k ∈ range m, bSplit m k * (volumeWeight (k + 1) + volumeWeight (m - k)) =
        volumeWeight m := by
  by_cases h1 : m = 1
  · subst m
    exact volume_of_normalized hZ (by norm_num) qCoeff_volume_normalized_one
  by_cases h2 : m = 2
  · subst m
    exact volume_of_normalized hZ (by norm_num) qCoeff_volume_normalized_two
  · exact volume_of_normalized hZ (by omega) (qCoeff_volume_normalized (by omega))

end K1Weights
end PlanarMapsGrowthFragmentations
