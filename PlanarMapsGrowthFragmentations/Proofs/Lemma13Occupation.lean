/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Lean.Elab.Tactic.Omega

/-!
# Counting the successful peels in a block

The count is pathwise. In particular no conditional law on the event that the block stays
within one layer is needed.
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations
namespace Lemma13Geometry

/-- Within a block in one layer, successful peels at indices where either height class has fewer
than `K` vertices are charged to distinct low counts. Their number is bounded by the perimeter
oscillation plus twice `K`. -/
theorem count_successes_boundary {s t K pmin pmax : ℕ} {P G R : ℕ → ℕ}
    (hsize : ∀ i ∈ Finset.Ico s t, P i = G i + R i)
    (hmin : ∀ i ∈ Finset.Ico s t, pmin ≤ P i) (hmax : ∀ i ∈ Finset.Ico s t, P i ≤ pmax)
    (hmono : AntitoneOn R (Set.Icc s t)) (good : Finset ℕ)
    (hgood : ∀ i ∈ good, i ∈ Finset.Ico s t ∧ R (i + 1) < R i) :
    (good.filter fun i => G i < K ∨ R i < K).card ≤ pmax - pmin + 2 * K + 1 := by
  classical
  have hinj : Set.InjOn R ↑good := by
    intro i hi j hj he
    have hi' := hgood i hi
    have hj' := hgood j hj
    have hiB := Finset.mem_Ico.mp hi'.1
    have hjB := Finset.mem_Ico.mp hj'.1
    rcases lt_trichotomy i j with hij | rfl | hij
    · have h := hmono (show i + 1 ∈ Set.Icc s t from ⟨by omega, by omega⟩)
        (show j ∈ Set.Icc s t from ⟨by omega, by omega⟩) (show i + 1 ≤ j by omega)
      omega
    · rfl
    · have h := hmono (show j + 1 ∈ Set.Icc s t from ⟨by omega, by omega⟩)
        (show i ∈ Set.Icc s t from ⟨by omega, by omega⟩) (show j + 1 ≤ i by omega)
      omega
  have hg : (good.filter fun i => G i < K).card ≤ (Finset.Icc (pmin - K) pmax).card := by
    apply Finset.card_le_card_of_injOn R
    · intro i hi
      obtain ⟨hi, hK⟩ := Finset.mem_filter.mp hi
      have hb := (hgood i hi).1
      have h := hsize i hb
      exact Finset.mem_Icc.mpr ⟨by have := hmin i hb; omega, by have := hmax i hb; omega⟩
    · intro i hi j hj
      exact hinj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1
  have hr : (good.filter fun i => R i < K).card ≤ K := by
    refine le_trans (Finset.card_le_card_of_injOn (t := Finset.range K) R ?_ ?_) (by simp)
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i hi j hj
      exact hinj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1
  rw [Finset.filter_or]
  have hcard := Finset.card_union_le (good.filter fun i => G i < K)
    (good.filter fun i => R i < K)
  rw [Nat.card_Icc] at hg
  omega

/-- There are at most as many exceptional blocks as height rises. Here `H i` is the minimum
height at block endpoint `i`, so a block is exceptional exactly when its endpoints differ. -/
theorem card_exceptional_blocks_le {H : ℕ → ℕ} (hH : Monotone H) (B : ℕ) :
    ((Finset.range B).filter fun i => H i < H (i + 1)).card ≤ H B - H 0 := by
  let S := (Finset.range B).filter fun i => H i < H (i + 1)
  have he : (S.card : ℤ) ≤ (H B : ℤ) - (H 0 : ℤ) := calc
    _ = ∑ _i ∈ S, (1 : ℤ) := by simp
    _ = ∑ i ∈ Finset.range B, (if H i < H (i + 1) then 1 else 0 : ℤ) :=
      Finset.sum_filter _ _
    _ ≤ ∑ i ∈ Finset.range B, ((H (i + 1) : ℤ) - (H i : ℤ)) := by
      apply Finset.sum_le_sum
      intro i _
      have hh : H i ≤ H (i + 1) := hH (Nat.le_succ i)
      split <;> omega
    _ = _ := Finset.sum_range_sub (fun k : ℕ => (H k : ℤ)) B
  have hh := hH (Nat.zero_le B)
  change S.card ≤ H B - H 0
  omega

end Lemma13Geometry
end PlanarMapsGrowthFragmentations
