/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.Lemma25TrialsBounds
public import PlanarMapsGrowthFragmentations.StageB.Lemma25LargestChain
public import PlanarMapsGrowthFragmentations.Weights.Kernels

/-!
# Changing the walk weights to the marked locally largest kernel
-/

@[expose] public section

open scoped BigOperators Classical Real

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

/-- A trial with an explicitly prescribed set of successful downward jumps. -/
structure LargestTrial where
  live : ℕ → Prop
  cutoff : ℕ → ℕ
  target : ℕ → Prop
  winning : ℕ → Finset ℕ

namespace LargestTrial

variable (R : LargestTrial)

/-- The same trial with the weights of the independent walk. -/
noncomputable def walk : WalkTrial where
  live := R.live
  cutoff := R.cutoff
  terminal z := if R.target z then 1 else 0
  jumpSuccess z := 2 * ∑ k ∈ R.winning z, spineDown k

private theorem walk_live (z : ℕ) : R.walk.live z = R.live z := rfl
private theorem walk_cutoff (z : ℕ) : R.walk.cutoff z = R.cutoff z := rfl
private theorem walk_jumpSuccess (z : ℕ) :
    R.walk.jumpSuccess z = 2 * ∑ k ∈ R.winning z, spineDown k := rfl

/-- The trial with the actual marked Boltzmann transition weights. -/
noncomputable def success (R : LargestTrial) : ℕ → ℕ → ℝ
  | 0 => fun z => if R.live z then 0 else if R.target z then 1 else 0
  | n + 1 => fun z =>
    if R.live z then
      (∑ k ∈ R.winning z, markedKernel z (z - k, k + 1)) +
        (markedKernel z (z + 1, 0) * success R n (z + 1) +
          ∑ k ∈ Finset.range (R.cutoff z),
            markedKernel z (z - k, k + 1) * success R n (z - k))
    else if R.target z then 1 else 0

theorem success_nonneg (n z : ℕ) : 0 ≤ R.success n z := by
  induction n generalizing z with
  | zero =>
    simp only [success]
    split <;> (try split) <;> norm_num
  | succ n ih =>
    simp only [success]
    split
    · refine add_nonneg (Finset.sum_nonneg fun k _ => ?_) (add_nonneg ?_ ?_)
      · exact K1Weights.markedKernel_nonneg partitionFunction _ _
      · exact mul_nonneg (K1Weights.markedKernel_nonneg partitionFunction _ _) (ih _)
      · exact Finset.sum_nonneg fun k _ =>
          mul_nonneg (K1Weights.markedKernel_nonneg partitionFunction _ _) (ih _)
    · split <;> norm_num

/-- Multiplication by the initial partition weight cancels the denominators at
each continued step. A common lower bound for the terminal partition weights
then compares the two success weights. -/
theorem success_weight_ge {A : ℝ}
    (hterminal : ∀ z, 1 ≤ z → ¬ R.live z → R.target z → A ≤ largestPathWeight z)
    (hcontinue : ∀ z, 1 ≤ z → R.live z → ∀ k < R.cutoff z, k + 1 < z - k)
    (hwin : ∀ z, 1 ≤ z → R.live z → ∀ k ∈ R.winning z,
      k + 1 < z - k ∧ A ≤ largestPathWeight (z - k))
    (n z : ℕ) (hz : 1 ≤ z) :
    A * R.walk.success n z ≤ largestPathWeight z * R.success n z := by
  induction n generalizing z with
  | zero =>
    by_cases hl : R.live z
    · simp [WalkTrial.success, walk, success, hl]
    · by_cases ht : R.target z
      · simpa [WalkTrial.success, walk, success, hl, ht] using hterminal z hz hl ht
      · simp [WalkTrial.success, walk, success, hl, ht]
  | succ n ih =>
    by_cases hl : R.live z
    · simp only [WalkTrial.success, walk_live, walk_cutoff, walk_jumpSuccess, success,
        ite_eq_left hl, WalkTrial.continuation, mul_add, Finset.mul_sum]
      apply add_le_add
      · simp only [← mul_assoc]
        apply Finset.sum_le_sum
        intro k hk
        obtain ⟨hstrict, hlow⟩ := hwin z hz hl k hk
        rw [largest_markedKernel_split hstrict]
        calc
          _ = 2 * spineDown k * A := by ring
          _ ≤ 2 * spineDown k * largestPathWeight (z - k) :=
            mul_le_mul_of_nonneg_left hlow (mul_nonneg (by norm_num) (spineDown_nonneg k))
          _ = _ := by field_simp [(largestPathWeight_pos hz).ne']
      · apply add_le_add
        · rw [largest_markedKernel_grow hz]
          calc
            _ = (1 / √3) * (A * R.walk.success n (z + 1)) := by ring
            _ ≤ (1 / √3) * (largestPathWeight (z + 1) * R.success n (z + 1)) :=
              mul_le_mul_of_nonneg_left (ih _ (Nat.succ_pos z)) (by positivity)
            _ = _ := by field_simp [(largestPathWeight_pos hz).ne']
        · simp only [← mul_assoc]
          apply Finset.sum_le_sum
          intro k hk
          have hstrict := hcontinue z hz hl k (Finset.mem_range.mp hk)
          rw [largest_markedKernel_split hstrict]
          calc
            _ = (2 * spineDown k) * (A * R.walk.success n (z - k)) := by ring
            _ ≤ (2 * spineDown k) * (largestPathWeight (z - k) * R.success n (z - k)) :=
              mul_le_mul_of_nonneg_left (ih _ (by omega))
                (mul_nonneg (by norm_num) (spineDown_nonneg k))
            _ = _ := by field_simp [(largestPathWeight_pos hz).ne']
    · by_cases ht : R.target z
      · simpa [WalkTrial.success, walk, success, hl, ht] using hterminal z hz hl ht
      · simp [WalkTrial.success, walk, success, hl, ht]

end LargestTrial

/-- The two-sided estimate for the partition weight in the path likelihood. -/
theorem largestPathWeight_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z : ℕ, 1 ≤ z →
      c * (z : ℝ) ^ (-(5 / 2) : ℝ) ≤ largestPathWeight z ∧
        largestPathWeight z ≤ C * (z : ℝ) ^ (-(5 / 2) : ℝ) := by
  obtain ⟨c, hc, C, hC, hZ⟩ := K1Weights.Z_bounds partitionFunction
  refine ⟨c, C, hc, hC, fun z hz => ?_⟩
  obtain ⟨hl, hu⟩ := hZ z hz
  have hd : (0 : ℝ) < 12 ^ z := by positivity
  unfold largestPathWeight
  constructor
  · rw [le_div_iff₀ hd]
    exact (by ring : c * (z : ℝ) ^ (-(5 / 2) : ℝ) * 12 ^ z =
      c * 12 ^ z * (z : ℝ) ^ (-(5 / 2) : ℝ)).le.trans hl
  · rw [div_le_iff₀ hd]
    exact hu.trans_eq (by ring)

end Lemma25Node
end PlanarMapsGrowthFragmentations
