/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.SpineOccupation

/-!
# Exact truncated moments of the perimeter walk

The missing mass and the first two truncated moments have closed forms in terms of
the partition coefficient at the cutoff.
-/

@[expose] public section

open scoped BigOperators Real

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

open K1Weights

/-- Missing mass when jumps of downward size at least the cutoff are discarded. -/
noncomputable def walkTail (t : ℕ) : ℝ := (4 / 3) * (t + 1 : ℝ) * spineDown t

private theorem down_eq_d {t : ℕ} (ht : 1 ≤ t) :
    spineDown t = d (t + 1) / (2 * √3) := by
  have he : spineDown t = 12 * qCoeff (t + 1) := by
    rw [spineDown, qCoeff, z_eq_zClosed partitionFunction (Nat.succ_pos t), pow_succ]
    ring
  rw [he, qCoeff_eq_d (by omega : 2 ≤ t + 1)]
  ring

theorem walkTail_pos (t : ℕ) : 0 < walkTail t := by
  have h := Z_pos partitionFunction (Nat.succ_pos t)
  unfold walkTail spineDown
  positivity

theorem walkTail_mass {t : ℕ} (ht : 1 ≤ t) :
    (1 / √3) + 2 * ∑ k ∈ Finset.range t, spineDown k = 1 - walkTail t := by
  have h := spine_killed_mass ht
  change _ - _ = walkTail t at h
  linarith

private theorem walkTail_one : walkTail 1 = 1 / (2 * √3) := by
  have hd : d 2 = 3 / 8 := by
    have h := dsc 1
    rw [d_one] at h
    norm_num at h
    linarith
  rw [walkTail, down_eq_d (by decide : 1 ≤ 1), hd]
  norm_num
  ring

/-- The tail satisfies a first-order recurrence at every positive cutoff. -/
theorem walkTail_succ_mul {t : ℕ} (ht : 1 ≤ t) :
    walkTail (t + 1) * (2 * ((t : ℝ) + 1)) = walkTail t * (2 * t - 1) := by
  rw [walkTail, walkTail, down_eq_d ht, down_eq_d (Nat.succ_pos t), Nat.cast_succ]
  have h := dsc (t + 1)
  push_cast at h
  linear_combination ((2 / 3 : ℝ) * ((t : ℝ) + 1) / √3) * h

private theorem walkTail_mul_eq {t : ℕ} :
    2 * spineDown t * ((t : ℝ) + 1) = (3 / 2) * walkTail t := by
  unfold walkTail
  ring

/-- The unnormalized first moment on steps with downward size strictly below the cutoff. -/
theorem walk_truncated_first {t : ℕ} (ht : 1 ≤ t) :
    (1 / √3) - 2 * ∑ k ∈ Finset.range t, (k : ℝ) * spineDown k =
      (3 * t - 1 : ℝ) * walkTail t := by
  induction t, ht using Nat.le_induction with
  | base =>
    rw [Finset.sum_range_one, walkTail_one]
    norm_num
    ring
  | succ t ht ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have h := walkTail_succ_mul ht
    have hm := walkTail_mul_eq (t := t)
    apply (mul_left_cancel₀ (show (t : ℝ) + 1 ≠ 0 by positivity))
    linear_combination ((t : ℝ) + 1) * ih - t * hm - ((3 * ((t : ℝ) + 1) - 1) / 2) * h

/-- The unnormalized second moment on steps with downward size strictly below the cutoff. -/
theorem walk_truncated_second {t : ℕ} (ht : 1 ≤ t) :
    (1 / √3) + 2 * ∑ k ∈ Finset.range t, (k : ℝ) ^ 2 * spineDown k =
      (3 * (t : ℝ) ^ 2 - 1) * walkTail t := by
  induction t, ht using Nat.le_induction with
  | base =>
    rw [Finset.sum_range_one, walkTail_one]
    norm_num
    ring
  | succ t ht ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have h := walkTail_succ_mul ht
    have hm := walkTail_mul_eq (t := t)
    apply (mul_left_cancel₀ (show (t : ℝ) + 1 ≠ 0 by positivity))
    linear_combination ((t : ℝ) + 1) * ih + (t : ℝ) ^ 2 * hm -
      ((3 * ((t : ℝ) + 1) ^ 2 - 1) / 2) * h

private theorem mul_walkTail_antitone {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    (q : ℝ) * walkTail q ≤ p * walkTail p := by
  induction q, hpq using Nat.le_induction with
  | base => exact le_rfl
  | succ q hq ih =>
    apply le_trans _ ih
    rw [Nat.cast_succ]
    have h := walkTail_succ_mul (hp.trans hq)
    linarith [(walkTail_pos q).le]

/-- At least half the discarded mass corresponds to jumps of sizes from p to 2p. -/
theorem walk_daughter_band_mass {p : ℕ} (hp : 1 ≤ p) :
    walkTail p / 2 ≤ 2 * ∑ k ∈ Finset.Ico p (2 * p + 1), spineDown k := by
  have hpq : p ≤ 2 * p + 1 := by omega
  have hm := Finset.sum_range_add_sum_Ico spineDown hpq
  have h₁ := walkTail_mass hp
  have h₂ := walkTail_mass (by omega : 1 ≤ 2 * p + 1)
  have he : 2 * ∑ k ∈ Finset.Ico p (2 * p + 1), spineDown k =
      walkTail p - walkTail (2 * p + 1) := by linarith
  rw [he]
  have h := mul_walkTail_antitone hp hpq
  push_cast at h
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have ht := (walkTail_pos (2 * p + 1)).le
  by_contra! hbad
  nlinarith [mul_pos hp' (show 0 < 2 * walkTail (2 * p + 1) - walkTail p by linarith)]

end Lemma25Node
end PlanarMapsGrowthFragmentations
