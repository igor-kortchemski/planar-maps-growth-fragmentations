/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.PSeries
public import PlanarMapsGrowthFragmentations.Weights.DriftBounds

/-!
# Small-split weights for Lemma 13

The first moment of the limiting ordered split weights is computed by telescoping the
closed partition-function recurrence.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators NNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma13Geometry

open K1Weights

/-- The probability of an oriented split of fixed omitted size in the infinite-perimeter
limit. -/
noncomputable def smallWeight (k : ℕ) : ℝ := Z (k + 1) / 12 ^ k

private theorem grow_exact (hZ : PartitionFunction) {m : ℕ} (hm : 2 ≤ m) :
    bNew m = (1 - 5 / ((m : ℝ) + 1) / 2) / √(3 : ℝ) := by
  rw [bNew, mul_div_assoc, Z_ratio hZ hm, criticalWeight]
  have hs : √(3 : ℝ) ≠ 0 := by positivity
  have hm' : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  field_simp
  ring

/-- The limiting probability of a creation is `1/√3`. -/
theorem tendsto_bNew (hZ : PartitionFunction) :
    Tendsto bNew atTop (𝓝 (1 / √(3 : ℝ))) := by
  have ht : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have hv := ((tendsto_const_nhds (x := (5 : ℝ))).div_atTop ht).div_const 2
  have hw := (hv.const_sub 1).div_const √(3 : ℝ)
  simp only [zero_div, sub_zero] at hw
  apply hw.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with m hm
  exact (grow_exact hZ hm).symm

private theorem ratio_pred (hZ : PartitionFunction) :
    Tendsto (fun m : ℕ => Z (m - 1) / Z m) atTop (𝓝 ((12 : ℝ)⁻¹)) := by
  have ht : Tendsto (fun m : ℕ => ((m - 1 : ℕ) : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ)
      (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1))
  have hv := (tendsto_const_nhds (x := (30 : ℝ))).div_atTop ht
  have hw := (hv.const_sub 12).inv₀ (by norm_num)
  rw [sub_zero] at hw
  apply hw.congr'
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with m hm
  have hpred : 2 ≤ m - 1 := by omega
  have he : m - 1 + 1 = m := by omega
  have hs := Z_ratio hZ hpred
  rw [he] at hs
  rw [← inv_div (a := Z m) (b := Z (m - 1)), hs]
  congr 1
  have hp : (0 : ℝ) < (↑(m - 1) : ℝ) + 1 := by positivity
  field_simp
  ring

private theorem ratio_fixed (hZ : PartitionFunction) (k : ℕ) :
    Tendsto (fun m : ℕ => Z (m - k) / Z m) atTop (𝓝 (((12 : ℝ) ^ k)⁻¹)) := by
  induction k with
  | zero =>
    simp only [Nat.sub_zero, pow_zero, inv_one]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    exact (div_self (Z_ne_zero hZ hm)).symm
  | succ k ih =>
    have ht := (ih.comp (tendsto_sub_atTop_nat 1)).mul (ratio_pred hZ)
    rw [← mul_inv, ← pow_succ] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with m hm
    simp only [Function.comp_apply]
    rw [div_mul_div_cancel₀ (Z_ne_zero hZ (show 1 ≤ m - 1 by omega))]
    congr 2
    omega

/-- For each fixed omitted size, the weight of the corresponding oriented split tends to its
infinite-perimeter value. -/
theorem tendsto_bSplit_fixed (hZ : PartitionFunction) (k : ℕ) :
    Tendsto (fun m : ℕ => bSplit m k) atTop (𝓝 (smallWeight k)) := by
  simpa only [bSplit, smallWeight, div_eq_mul_inv, mul_assoc] using
    (ratio_fixed hZ k).const_mul (Z (k + 1))

private noncomputable def remainder (k : ℕ) : ℝ :=
  (2 / 3) * ((k : ℝ) + 1) * (3 * k - 1) * smallWeight k

private theorem remainder_sub_succ (hZ : PartitionFunction) {k : ℕ} (hk : 1 ≤ k) :
    remainder k - remainder (k + 1) = (k : ℝ) * smallWeight k := by
  have hr := K1Weights.Z_ratio hZ (show 2 ≤ k + 1 by omega)
  have hz : Z (k + 1 + 1) =
      (6 * (2 * ((k : ℝ) + 1) - 3) / ((k : ℝ) + 1 + 1)) * Z (k + 1) := by
    rw [← div_eq_iff (Z_ne_zero hZ (by omega))]
    simpa only [Nat.cast_add, Nat.cast_one] using hr
  have hk' : (0 : ℝ) < (k : ℝ) + 1 + 1 := by positivity
  unfold remainder smallWeight
  rw [hz, pow_succ (12 : ℝ) k]
  push_cast
  field_simp
  ring

private theorem remainder_tendsto_zero (hZ : PartitionFunction) :
    Tendsto remainder atTop (𝓝 0) := by
  obtain ⟨_, _, C, hC, hbound⟩ := Z_bounds hZ
  have ht : Tendsto (fun k : ℕ => (36 * C) * ((k + 1 : ℕ) : ℝ) ^ (-(1 / 2) : ℝ))
      atTop (𝓝 0) := by
    have hu : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    simpa only [mul_zero, Function.comp_apply] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hu).const_mul (36 * C)
  apply squeeze_zero' _ _ ht
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    unfold remainder smallWeight
    exact mul_nonneg (mul_nonneg (by positivity) (by linarith))
      (div_nonneg (Z_pos hZ (by omega)).le (by positivity))
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hp : (0 : ℝ) < (↑(k + 1) : ℝ) := by positivity
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hw : smallWeight k ≤ (12 * C) * ((k + 1 : ℕ) : ℝ) ^ (-(5 / 2) : ℝ) := by
      unfold smallWeight
      apply (div_le_iff₀ (by positivity)).mpr
      refine (hbound (k + 1) (by omega)).2.trans_eq ?_
      rw [pow_succ]
      ring
    calc
      remainder k ≤ ((2 / 3) * ((k : ℝ) + 1) * (3 * k - 1)) *
          ((12 * C) * ((k + 1 : ℕ) : ℝ) ^ (-(5 / 2) : ℝ)) :=
        mul_le_mul_of_nonneg_left hw (mul_nonneg (by positivity) (by linarith))
      _ ≤ (3 * ((k + 1 : ℕ) : ℝ) ^ 2) *
          ((12 * C) * ((k + 1 : ℕ) : ℝ) ^ (-(5 / 2) : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        push_cast
        nlinarith
      _ = _ := by
        rw [← Real.rpow_natCast _ 2]
        calc
          _ = 36 * C * (((k + 1 : ℕ) : ℝ) ^ (↑(2 : ℕ) : ℝ) *
              ((k + 1 : ℕ) : ℝ) ^ (-(5 / 2) : ℝ)) := by ring
          _ = _ := by rw [← Real.rpow_add hp]; norm_num

/-- The first moment of the limiting ordered split weights is the height constant in
Lemma 13. -/
theorem hasSum_smallWeight_first (hZ : PartitionFunction) :
    HasSum (fun k : ℕ => (k : ℝ) * smallWeight k) (aTri : ℝ) := by
  have hsum : ∀ n : ℕ, ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * smallWeight (k + 1) =
      remainder 1 - remainder (n + 1) := by
    intro n
    rw [← Finset.sum_range_sub' (fun k => remainder (k + 1)) n]
    apply Finset.sum_congr rfl
    intro k _
    simpa only [Nat.cast_succ] using
      (remainder_sub_succ hZ (Nat.succ_pos k)).symm
  have hstart : remainder 1 = (aTri : ℝ) := by
    rw [remainder, smallWeight, z_eq_zClosed hZ (by omega), zClosed_two, aTri]
    push_cast
    change _ = 1 / (2 * √(3 : ℝ))
    have hs : √(3 : ℝ) ≠ 0 := by positivity
    norm_num
    field_simp
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul]
  have hp (i : ℕ) : 0 ≤ (((i + 1 : ℕ) : ℝ) * smallWeight (i + 1)) :=
    mul_nonneg (by positivity) (div_nonneg (Z_pos hZ (by omega)).le (by positivity))
  apply (hasSum_iff_tendsto_nat_of_nonneg hp _).mpr
  simp only [Nat.cast_add, Nat.cast_one, hsum, ← hstart]
  simpa only [sub_zero, Function.comp_apply] using
    ((remainder_tendsto_zero hZ).comp (tendsto_add_atTop_nat 1)).const_sub (remainder 1)

end Lemma13Geometry
end PlanarMapsGrowthFragmentations
