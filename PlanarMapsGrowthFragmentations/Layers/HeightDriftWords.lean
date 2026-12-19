/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Data.List.Rotate
public import Lean.Elab.Tactic.Omega

/-!
# Cyclic words with two heights

The elementary list calculations describe the effects of cutting a boundary at the layer
interface.
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations
namespace Lemma13Geometry

/-- The heights occupy two consecutive arcs in cyclic order. -/
def TwoArcs (l : List ℕ) : Prop :=
  ∃ h j r : ℕ, List.IsRotated (List.replicate j (h + 1) ++ List.replicate r h) l

theorem TwoArcs.rotate {l q : List ℕ} (hl : TwoArcs l) (hq : List.IsRotated l q) :
    TwoArcs q := by
  obtain ⟨h, j, r, hr⟩ := hl
  exact ⟨h, j, r, hr.trans hq⟩

private theorem twoArcs_blocks (h j r : ℕ) :
    TwoArcs (List.replicate j (h + 1) ++ List.replicate r h) :=
  ⟨h, j, r, List.IsRotated.refl _⟩

/-- Reading from a low-to-high dart puts the entire high arc immediately after its origin. -/
theorem TwoArcs.align {h : ℕ} {l : List ℕ} (hl : TwoArcs (h :: (h + 1) :: l)) :
    ∃ j r : ℕ, l = List.replicate j (h + 1) ++ List.replicate r h := by
  obtain ⟨s, j, r, hrot⟩ := hl
  have hm₀ := (hrot.mem_iff (a := h)).mpr (by simp)
  have hm₁ := (hrot.mem_iff (a := h + 1)).mpr (by simp)
  simp only [List.mem_append, List.mem_replicate] at hm₀ hm₁
  have he : s = h := by omega
  subst s
  have hj : 0 < j := by omega
  have hr : 0 < r := by omega
  obtain ⟨n, hn, hn'⟩ := List.isRotated_iff_mod.mp hrot
  rw [List.length_append, List.length_replicate, List.length_replicate] at hn
  by_cases hnend : n = j + r
  · have hnlen : n = (List.replicate j (h + 1) ++ List.replicate r h).length := by simp [hnend]
    rw [hnlen, List.rotate_length] at hn'
    cases j with
    | zero => omega
    | succ j => simp [List.replicate_succ] at hn'
  rw [List.rotate_eq_drop_append_take (by simpa using hn)] at hn'
  by_cases hnj : n < j
  · rw [List.drop_append, List.length_replicate, Nat.sub_eq_zero_of_le hnj.le,
      List.drop_zero, List.drop_replicate] at hn'
    rcases Nat.exists_eq_succ_of_ne_zero (show j - n ≠ 0 by omega) with ⟨z, hz⟩
    rw [hz, List.replicate_succ] at hn'
    simp at hn'
  · rw [List.drop_append, List.length_replicate, List.drop_replicate,
      Nat.sub_eq_zero_of_le (by omega : j ≤ n), List.replicate_zero, List.nil_append,
      List.drop_replicate, List.take_append, List.length_replicate, List.take_replicate,
      min_eq_right (by omega : j ≤ n), List.take_replicate, ← List.append_assoc] at hn'
    have hpos : 0 < r - (n - j) := by omega
    rcases Nat.exists_eq_succ_of_ne_zero hpos.ne' with ⟨z, hz⟩
    rw [hz, List.replicate_succ] at hn'
    simp only [List.cons_append, List.cons.injEq, true_and] at hn'
    have hz' : z = 0 := by
      cases z with
      | zero => rfl
      | succ z => simp [List.replicate_succ] at hn'
    subst z
    rcases j with _ | j
    · omega
    · refine ⟨j, min (n - (j + 1)) r, ?_⟩
      simpa [List.replicate_succ] using hn'.symm

/-- Taking a prefix of the high arc followed by the low arc preserves the two-arc property. -/
theorem twoArcs_take (h j r k : ℕ) :
    TwoArcs ((List.replicate j (h + 1) ++ List.replicate r h).take k) := by
  rw [List.take_append, List.length_replicate, List.take_replicate, List.take_replicate]
  exact twoArcs_blocks _ _ _

/-- A low vertex followed by a suffix of the high and low arcs again has two arcs. -/
theorem twoArcs_cons_drop (h j r k : ℕ) :
    TwoArcs (h :: (List.replicate j (h + 1) ++ List.replicate r h).drop k) := by
  rw [List.drop_append, List.length_replicate, List.drop_replicate, List.drop_replicate]
  have hw := twoArcs_blocks h (j - k) (r - (k - j) + 1)
  rw [List.replicate_succ', ← List.append_assoc] at hw
  exact hw.rotate (List.isRotated_concat _ _)

/-- Inserting a high vertex just after the peeled low vertex preserves the two arcs. -/
theorem twoArcs_grow (h j r : ℕ) :
    TwoArcs (h :: (h + 1) :: (List.replicate j (h + 1) ++ List.replicate r h)) := by
  have hw := twoArcs_blocks h (j + 1) (r + 1)
  rw [List.replicate_succ' (n := r), ← List.append_assoc] at hw
  simpa only [List.replicate_succ, List.cons_append] using
    hw.rotate (List.isRotated_concat _ _)

end Lemma13Geometry
end PlanarMapsGrowthFragmentations
