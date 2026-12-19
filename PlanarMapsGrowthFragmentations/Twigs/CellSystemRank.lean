/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Data.List.GetD
public import PlanarMapsGrowthFragmentations.Statements.Scaling
public import PlanarMapsGrowthFragmentations.Twigs.Basic

/-!
# Daughter ranks in a marked twig
-/

@[expose] public section

open Set

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

/-- A nonincreasing sequence equals its ranks defined by counting positive marks. -/
theorem rankedDaughter_eq_of_antitone (w : ℕ → ℕ × ℕ)
    (hw : Antitone fun k => (w k).2) (j : ℕ) :
    rankedDaughter w j = (w j).2 := by
  classical
  have hcount (m : ℕ) :
      (j : ℕ∞) < {k | m ≤ (w k).2}.encard ↔ m ≤ (w j).2 := by
    constructor
    · intro h
      by_contra! hj
      have hsub : {k | m ≤ (w k).2} ⊆ {k | k < j} := by
        intro k hk
        change k < j
        by_contra! hkj
        exact (not_le_of_gt hj) (hk.trans (hw hkj))
      exact (not_lt_of_ge ((Set.encard_le_encard hsub).trans_eq (Nat.encard_range j))) h
    · intro hj
      have hsub : {k | k < j + 1} ⊆ {k | m ≤ (w k).2} :=
        fun k hk => hj.trans (hw (Nat.le_of_lt_succ hk))
      exact (by exact_mod_cast Nat.lt_succ_self j : (j : ℕ∞) < (↑(j + 1) : ℕ∞)).trans_le
        ((Nat.encard_range (j + 1)).ge.trans (Set.encard_le_encard hsub))
  simp only [rankedDaughter, hcount]
  by_cases h : (w j).2 = 0
  · have he : {m | 0 < m ∧ m ≤ (w j).2} = ∅ := by
      ext m
      simp only [h, mem_ofPred_eq, Nat.le_zero, mem_empty_iff_false, iff_false]
      omega
    rw [he, csSup_empty, h]
    rfl
  · have hb : BddAbove {m | 0 < m ∧ m ≤ (w j).2} := ⟨(w j).2, fun _ hm => hm.2⟩
    exact le_antisymm (csSup_le ⟨(w j).2, Nat.pos_of_ne_zero h, le_rfl⟩ fun _ hm => hm.2)
      (le_csSup hb ⟨Nat.pos_of_ne_zero h, le_rfl⟩)

/-- The ranked birth perimeter depends only on the count of marks above each positive threshold. -/
theorem rankedDaughter_congr_count (w v : ℕ → ℕ × ℕ)
    (h : ∀ m > 0, {k | m ≤ (w k).2}.encard = {k | m ≤ (v k).2}.encard) (j : ℕ) :
    rankedDaughter w j = rankedDaughter v j := by
  unfold rankedDaughter
  congr 1
  ext m
  by_cases hm : 0 < m
  · simp [hm, h m hm]
  · simp [hm]

end Lemma17Node
end PlanarMapsGrowthFragmentations
