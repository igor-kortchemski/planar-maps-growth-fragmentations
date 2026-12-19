/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Results.PartitionFunction
public import PlanarMapsGrowthFragmentations.Weights.Transitions

/-!
# The one-step perimeter law with a marked child

Weighting each possible marked child by its cycle weight gives the transition operator of
the perimeter spine. The formula below retains both marks in an equal-perimeter split.
-/

@[expose] public section

open scoped BigOperators Real

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

/-- The positive-perimeter function in the spine's Doob transform. -/
noncomputable def spineWeight (z : ℕ) : ℝ := C z / 12 ^ z

/-- The untransformed mass of a downward step of size `k` in one orientation. -/
noncomputable def spineDown (k : ℕ) : ℝ := Z (k + 1) / 12 ^ k

theorem spineWeight_pos {z : ℕ} (hz : 1 ≤ z) : 0 < spineWeight z :=
  div_pos (K1Weights.C_pos hz) (by positivity)

theorem spineDown_nonneg (k : ℕ) : 0 ≤ spineDown k :=
  div_nonneg (K1Weights.Z_pos partitionFunction (Nat.succ_pos k)).le (by positivity)

/-- The weighted mass of a creation step, expressed using the untransformed walk. -/
theorem marked_grow_eq {z : ℕ} (hz : 1 ≤ z) :
    bNew z * cycleWeight (z + 1) / cycleWeight z =
      (1 / √3) * (spineWeight (z + 1) / spineWeight z) := by
  have hZ := (K1Weights.Z_pos partitionFunction hz).ne'
  have hZ' := (K1Weights.Z_pos partitionFunction (by omega : 1 ≤ z + 1)).ne'
  have hC := (K1Weights.C_pos hz).ne'
  have hs : √(3 : ℝ) ≠ 0 := by positivity
  unfold bNew criticalWeight cycleWeight spineWeight
  rw [pow_succ]
  field_simp

/-- The mass of a specified marked child in a split, expressed using the
untransformed walk. Here the marked child has perimeter `z - k`. -/
theorem marked_split_eq {z k : ℕ} (hk : k < z) :
    bSplit z k * cycleWeight (z - k) / cycleWeight z =
      spineDown k * (spineWeight (z - k) / spineWeight z) := by
  have hz : 1 ≤ z := by omega
  have hZ := (K1Weights.Z_pos partitionFunction hz).ne'
  have hZ' := (K1Weights.Z_pos partitionFunction (by omega : 1 ≤ z - k)).ne'
  have hC := (K1Weights.C_pos hz).ne'
  unfold bSplit cycleWeight spineDown spineWeight
  have hp : (12 : ℝ) ^ z = 12 ^ k * 12 ^ (z - k) := by
    rw [← pow_add, show k + (z - k) = z by omega]
  rw [hp]
  field_simp

private theorem split_reflect {z k : ℕ} (hk : k < z) :
    bSplit z (z - 1 - k) = bSplit z k := by
  unfold bSplit
  rw [show z - 1 - k + 1 = z - k by omega, show z - (z - 1 - k) = k + 1 by omega,
    mul_comm]

private theorem sum_marked_reflect (z : ℕ) (g : ℕ → ℝ) :
    (∑ k ∈ Finset.range z, bSplit z k * g (k + 1)) =
      ∑ k ∈ Finset.range z, bSplit z k * g (z - k) := by
  rw [← Finset.sum_range_reflect (fun k => bSplit z k * g (k + 1)) z]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  rw [split_reflect hk', show z - 1 - k + 1 = z - k by omega]

/-- The perimeter transition operator obtained by biasing and marking one child. -/
noncomputable def spineStep (g : ℕ → ℝ) (z : ℕ) : ℝ :=
  (1 / √3) * (spineWeight (z + 1) / spineWeight z) * g (z + 1) +
    ∑ k ∈ Finset.range z,
      2 * (spineDown k * (spineWeight (z - k) / spineWeight z) * g (z - k))

/-- The operator of the Doob transform agrees with summing over the marked peeling
outcomes. Both terms of a split are included, even when the perimeters coincide. -/
theorem spineStep_eq_marked {z : ℕ} (hz : 1 ≤ z) (g : ℕ → ℝ) :
    spineStep g z =
      (bNew z * cycleWeight (z + 1) * g (z + 1) +
        ∑ k ∈ Finset.range z,
          bSplit z k * (cycleWeight (k + 1) * g (k + 1) +
            cycleWeight (z - k) * g (z - k))) / cycleWeight z := by
  rw [spineStep, ← marked_grow_eq hz]
  have hs : (∑ k ∈ Finset.range z,
      bSplit z k * (cycleWeight (k + 1) * g (k + 1) + cycleWeight (z - k) * g (z - k))) =
      ∑ k ∈ Finset.range z, 2 * (bSplit z k * (cycleWeight (z - k) * g (z - k))) := by
    simp only [mul_add, Finset.sum_add_distrib, sum_marked_reflect z
      (fun p => cycleWeight p * g p), two_mul]
  rw [hs, add_div, Finset.sum_div, div_mul_eq_mul_div]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [← marked_split_eq (Finset.mem_range.mp hk)]
  ring

/-- The scalar marked kernel has total mass one on every positive perimeter. -/
theorem spineStep_one {z : ℕ} (hz : 1 ≤ z) : spineStep (fun _ => 1) z = 1 := by
  have hf : 0 < cycleWeight z :=
    div_pos (K1Weights.C_pos hz) (K1Weights.Z_pos partitionFunction hz)
  rw [spineStep_eq_marked hz]
  simp only [mul_one, K1Weights.cycleWeight_mean partitionFunction hz, div_self hf.ne']

/-- The reciprocal spine weight cancels the Doob factors in one step. -/
theorem spineStep_invWeight {z : ℕ} (hz : 1 ≤ z) :
    spineStep (fun j => (spineWeight j)⁻¹) z =
      ((1 / √3) + 2 * ∑ k ∈ Finset.range z, spineDown k) / spineWeight z := by
  rw [spineStep, add_div, Finset.mul_sum, Finset.sum_div]
  have h := (spineWeight_pos hz).ne'
  have h' := (spineWeight_pos (by omega : 1 ≤ z + 1)).ne'
  congr 1
  · field_simp
  · apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hk'' := (spineWeight_pos (by omega : 1 ≤ z - k)).ne'
    field_simp

/-- Product of transition masses along a path with prescribed subsequent states. -/
noncomputable def perimeterPathWeight (step : ℕ → ℕ → ℝ) (start : ℕ) : List ℕ → ℝ
  | [] => 1
  | p :: path => step start p * perimeterPathWeight step p path

/-- A multiplicative change of perimeter weight telescopes on every positive path. -/
theorem perimeterPathWeight_transform (step : ℕ → ℕ → ℝ) (w : ℕ → ℝ)
    (hw : ∀ p : ℕ, 1 ≤ p → w p ≠ 0) {start : ℕ} (hstart : 1 ≤ start)
    (path : List ℕ) (hpath : ∀ p ∈ path, 1 ≤ p) :
    perimeterPathWeight (fun p q => step p q * (w q / w p)) start path =
      perimeterPathWeight step start path * (w (path.getLastD start) / w start) := by
  induction path generalizing start with
  | nil => simp [perimeterPathWeight, hw start hstart]
  | cons p path ih =>
    have hp := hpath p List.mem_cons_self
    rw [perimeterPathWeight, perimeterPathWeight, ih hp (fun q hq =>
      hpath q (List.mem_cons_of_mem _ hq))]
    have he : (p :: path).getLastD start = path.getLastD p := by cases path <;> rfl
    rw [he]
    field_simp [hw p hp, hw start hstart]

/-- The exponentially rescaled partition function used in the likelihood ratio
of a locally largest perimeter path. -/
noncomputable def largestPathWeight (z : ℕ) : ℝ := Z z / 12 ^ z

theorem largestPathWeight_pos {z : ℕ} (hz : 1 ≤ z) : 0 < largestPathWeight z :=
  div_pos (K1Weights.Z_pos partitionFunction hz) (by positivity)

/-- Creation has the untransformed upward-step mass multiplied by the partition-weight ratio. -/
theorem largest_grow_eq {z : ℕ} (hz : 1 ≤ z) :
    bNew z = (1 / √3) * (largestPathWeight (z + 1) / largestPathWeight z) := by
  have hZ := (K1Weights.Z_pos partitionFunction hz).ne'
  have hs : √(3 : ℝ) ≠ 0 := by positivity
  unfold bNew criticalWeight largestPathWeight
  rw [pow_succ]
  field_simp

/-- A strict split that follows the larger child has a downward-step mass with
the partition-weight ratio. The two orientations give the same mass. -/
theorem largest_split_eq {z k : ℕ} (hk : k + 1 < z - k) :
    bSplit z k + bSplit z (z - 1 - k) =
      2 * (spineDown k * (largestPathWeight (z - k) / largestPathWeight z)) := by
  have hk' : k < z := by omega
  have hZ := (K1Weights.Z_pos partitionFunction (by omega : 1 ≤ z)).ne'
  rw [split_reflect hk']
  unfold bSplit spineDown largestPathWeight
  have hp : (12 : ℝ) ^ z = 12 ^ k * 12 ^ (z - k) := by
    rw [← pow_add, show k + (z - k) = z by omega]
  rw [hp]
  field_simp
  ring

end Lemma25Node
end PlanarMapsGrowthFragmentations
