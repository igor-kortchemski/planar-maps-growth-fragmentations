/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.Induction
public import PlanarMapsGrowthFragmentations.Twigs.CellSystemCareerWeight

/-!
# Finite support of a decoded twig family
-/

@[expose] public section

open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

theorem PeelTree.peels_lt_of_mem_ranked {s t : PeelTree} (h : t ∈ s.ranked) :
    t.peels < s.peels := by
  have hm := List.mem_mergeSort.mp h
  clear h
  induction s with
  | close p => simp [PeelTree.daughters] at hm
  | grow p s ih =>
    have := ih hm
    simp only [PeelTree.peels]
    omega
  | split p s d ih _ =>
    rcases List.mem_cons.mp hm with rfl | hm
    · simp [PeelTree.peels]
    · have := ih hm
      simp only [PeelTree.peels]
      omega

/-- Descending first through child `j` is encoded by appending `j` to the address. -/
theorem PeelTree.twigRoot_append (s : PeelTree) (u : Ulam) (j : ℕ) :
    s.twigRoot (u ++ [j]) = (s.ranked[j]?).bind fun t => t.twigRoot u := by
  induction u with
  | nil =>
    simp only [List.nil_append, PeelTree.twigRoot, Option.bind_some]
    cases s.ranked[j]? <;> rfl
  | cons k u ih =>
    simp only [List.cons_append, PeelTree.twigRoot, ih, Option.bind_assoc]

def appendRank (j : ℕ) : Ulam ↪ Ulam :=
  ⟨(· ++ [j]), fun _ _ h => List.append_cancel_right h⟩

/-- The addresses of all twigs present in a finite peel tree. -/
def PeelTree.support (s : PeelTree) : Finset Ulam :=
  insert [] (Finset.univ.biUnion fun j : Fin s.ranked.length =>
    (s.ranked[j.val].support).map (appendRank j))
termination_by s.peels
decreasing_by exact peels_lt_of_mem_ranked (List.getElem_mem j.isLt)

private theorem ranked_index_append {s : PeelTree} {u : Ulam} {j : ℕ} (hj : j < s.ranked.length) :
    s.twigRoot (u ++ [j]) = s.ranked[j].twigRoot u := by
  rw [PeelTree.twigRoot_append, getElem?_pos s.ranked j hj, Option.bind_some]

/-- The finite support records exactly the nonempty twig roots. -/
theorem PeelTree.mem_support (s : PeelTree) (u : Ulam) :
    u ∈ s.support ↔ (s.twigRoot u).isSome := by
  induction u using List.reverseRecOn generalizing s with
  | nil => rw [PeelTree.support]; simp [PeelTree.twigRoot]
  | append_singleton u j ih =>
    rw [PeelTree.support]
    have he (k : Fin s.ranked.length) (v : Ulam) :
        appendRank k v = u ++ [j] ↔ v = u ∧ k.val = j := List.append_singleton_inj
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_map, he]
    have hne : u ++ [j] ≠ [] := List.append_ne_nil_of_right_ne_nil u (by simp)
    rw [or_iff_right hne]
    by_cases hj : j < s.ranked.length
    · rw [ranked_index_append hj, ← ih]
      constructor
      · rintro ⟨k, _, hk, rfl, hkj⟩
        obtain rfl : k = ⟨j, hj⟩ := Fin.ext hkj
        exact hk
      · exact fun h => ⟨⟨j, hj⟩, u, h, rfl, rfl⟩
    · rw [PeelTree.twigRoot_append, getElem?_neg s.ranked j hj, Option.bind_none]
      simp only [Option.isSome_none, Bool.false_eq_true, iff_false]
      rintro ⟨k, _, -, -, hkj⟩
      exact hj (hkj ▸ k.isLt)

/-- Every present daughter has a present mother. -/
theorem PeelTree.mem_support_parent {s : PeelTree} {j : ℕ} {u : Ulam}
    (h : j :: u ∈ s.support) : u ∈ s.support := by
  rw [s.mem_support] at h ⊢
  cases hu : s.twigRoot u <;> simp_all [PeelTree.twigRoot]

private theorem appendRank_disjoint {s : PeelTree} {j k : Fin s.ranked.length} (h : j ≠ k) :
    Disjoint (s.ranked[j.val].support.map (appendRank j))
      (s.ranked[k.val].support.map (appendRank k)) := by
  rw [Finset.disjoint_left]
  rintro a ha hb
  obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨y, _, he⟩ := Finset.mem_map.mp hb
  exact h (Fin.ext (List.append_singleton_inj.mp he).2.symm)

/-- Product of the twig weights over their ranked addresses equals the product of all peel
weights. -/
theorem PeelTree.prod_support_weight (s : PeelTree) :
    (∏ u ∈ s.support, ((s.twigRoot u).map PeelTree.twigWeight).getD 0) = s.weight := by
  classical
  rw [PeelTree.support, Finset.prod_insert, Finset.prod_biUnion]
  · simp only [PeelTree.twigRoot, Option.map_some, Option.getD_some]
    rw [s.weight_eq_twigs]
    congr 1
    rw [← Fin.prod_univ_fun_getElem]
    apply Finset.prod_congr rfl
    intro j _
    rw [Finset.prod_map]
    refine Eq.trans (Finset.prod_congr rfl fun u _ => ?_) (prod_support_weight s.ranked[j.val])
    change ((s.twigRoot (u ++ [j.val])).map PeelTree.twigWeight).getD 0 = _
    rw [ranked_index_append j.isLt]
  · exact fun _ _ _ _ => appendRank_disjoint
  · intro hn
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map] at hn
    obtain ⟨j, u, -, h⟩ := hn
    exact List.append_ne_nil_of_right_ne_nil u (by simp) h
termination_by s.peels
decreasing_by exact peels_lt_of_mem_ranked (List.getElem_mem j.isLt)

end Lemma17Node
end PlanarMapsGrowthFragmentations
