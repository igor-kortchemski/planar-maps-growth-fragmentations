/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.SpineKernel
public import PlanarMapsGrowthFragmentations.Defs.Layers

/-!
# Strict locally largest paths for Lemma 25

These kernel identities compare the locally largest chain with the untransformed
walk on paths on which the larger child is unique.
-/

@[expose] public section

open scoped BigOperators Real

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

/-- The probability of a creation step in the marked locally largest chain. -/
theorem largest_markedKernel_grow {z : ℕ} (hz : 1 ≤ z) :
    markedKernel z (z + 1, 0) = (1 / √3) * (largestPathWeight (z + 1) / largestPathWeight z) := by
  rw [← largest_grow_eq hz]
  have hsum : (∑ k ∈ Finset.range z, if (z + 1, 0) =
      (max (k + 1) (z - k), min (k + 1) (z - k)) then bSplit z k else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hn : (z + 1, 0) ≠ (max (k + 1) (z - k), min (k + 1) (z - k)) := by
      intro h
      have hh := congrArg Prod.fst h
      have hh' : max (k + 1) (z - k) ≤ z := max_le (by omega) (by omega)
      dsimp at hh
      omega
    rw [ite_eq_right hn]
  have hz0 : z ≠ 0 := by omega
  have hclose : ¬(z = 2 ∧ (z + 1, 0) = (0, 0)) := by simp
  simp only [markedKernel, hz0, ↓reduceIte, hclose, hsum, add_zero]

/-- At a strict split the marked locally largest kernel retains both orientations
and records the smaller hole's perimeter. -/
theorem largest_markedKernel_split {z k : ℕ} (hk : k + 1 < z - k) :
    markedKernel z (z - k, k + 1) =
      2 * (spineDown k * (largestPathWeight (z - k) / largestPathWeight z)) := by
  rw [← largest_split_eq hk]
  have hpos : z ≠ 0 := by omega
  have hkz : k < z := by omega
  let r := z - 1 - k
  have hrz : r < z := by dsimp [r]; omega
  have hkr : k ≠ r := by dsimp [r]; omega
  have hr₁ : r + 1 = z - k := by dsimp [r]; omega
  have hr₂ : z - r = k + 1 := by dsimp [r]; omega
  let G (j : ℕ) : ℝ := if (z - k, k + 1) =
      (max (j + 1) (z - j), min (j + 1) (z - j)) then bSplit z j else 0
  have hsub : ({k, r} : Finset ℕ) ⊆ Finset.range z := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> exact Finset.mem_range.mpr (by assumption)
  have he : (∑ j ∈ ({k, r} : Finset ℕ), G j) = ∑ j ∈ Finset.range z, G j := by
    apply Finset.sum_subset hsub
    intro j hj hnot
    have hj' := Finset.mem_range.mp hj
    have hn : (z - k, k + 1) ≠ (max (j + 1) (z - j), min (j + 1) (z - j)) := by
      intro h
      have hmax := congrArg Prod.fst h
      dsimp at hmax
      by_cases hjle : j + 1 ≤ z - j
      · rw [max_eq_right hjle] at hmax
        exact hnot (Finset.mem_insert.mpr (Or.inl (by omega)))
      · rw [max_eq_left (by omega)] at hmax
        exact hnot (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by dsimp [r]; omega))))
    exact ite_eq_right hn
  have hGk : G k = bSplit z k := by
    simp [G, max_eq_right hk.le, min_eq_left hk.le]
  have hGr : G r = bSplit z r := by
    simp [G, hr₁, hr₂, max_eq_left hk.le, min_eq_right hk.le]
  have hn : (z - k, k + 1) ≠ (z + 1, 0) := by simp
  have hn' : ¬(z = 2 ∧ (z - k, k + 1) = (0, 0)) := by simp
  simp only [markedKernel, hpos, ↓reduceIte, hn, hn', zero_add]
  change (∑ j ∈ Finset.range z, G j) = bSplit z k + bSplit z r
  rw [← he, Finset.sum_pair hkr, hGk, hGr]

/-- A positive-mass locally largest step that first crosses down to a level `p ≥ 2`
lands between half that level and the level itself. -/
theorem largest_crossing_half {p z y d : ℕ} (hp : 2 ≤ p) (hz : p < z) (hy : y ≤ p)
    (h : 0 < markedKernel z (y, d)) : p ≤ 2 * y := by
  have hz0 : z ≠ 0 := by omega
  have hz2 : z ≠ 2 := by omega
  have hnew : (y, d) ≠ (z + 1, 0) := by
    intro he
    have hh := congrArg Prod.fst he
    dsimp at hh
    omega
  simp only [markedKernel, hz0, hz2, hnew, ↓reduceIte, false_and, zero_add] at h
  by_contra! hbad
  have heq : (∑ k ∈ Finset.range z, if (y, d) =
      (max (k + 1) (z - k), min (k + 1) (z - k)) then bSplit z k else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hk' := Finset.mem_range.mp hk
    apply ite_eq_right
    intro he
    have hh := congrArg Prod.fst he
    dsimp at hh
    have h₁ := le_max_left (k + 1) (z - k)
    have h₂ := le_max_right (k + 1) (z - k)
    omega
  exact h.ne' heq

end Lemma25Node
end PlanarMapsGrowthFragmentations
