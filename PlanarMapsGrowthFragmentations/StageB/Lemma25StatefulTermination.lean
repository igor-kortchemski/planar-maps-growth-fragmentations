/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.StatefulPeelingReplay

/-!
# Termination of finite stateful peeling explorations
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

open PeelingD2 WithHoles StatefulPeeling Proposition3Finite

private noncomputable def work {T : Triangulation} (H : WithHoles T.toRootedMap) : ℕ :=
  2 * (Nat.card T.Dart - H.sides.ncard) + H.holes.length

private theorem work_decreases {T : Triangulation} [Finite T.Dart]
    {H : WithHoles T.toRootedMap} (hH : H.Reachable) {c : List T.Dart} (hc : c ∈ H.holes)
    {d : T.Dart} (hd : d ∈ c) : work (H.peel d) < work H := by
  obtain ⟨R, hR⟩ := reachableRegions T H hH
  obtain ⟨l, r, hLR⟩ := List.append_of_mem hc
  have hh := peel_holes_append hR hLR hd
  have hlen : (H.peel d).holes.length ≤ H.holes.length + 1 := by
    have hper := congrArg List.length (replacement_perimeters T.toRootedMap hd _ rfl)
    simp only [List.length_map] at hper
    rw [hh, hLR]
    simp only [List.length_append, List.length_cons, hper]
    cases event d (after d c) <;> simp [replacementPerimeters] <;> omega
  by_cases hs : d ∈ H.sides
  · have he := (after_eq_iff_mem_sides hH hc hd).mpr hs
    have hz : peelHole d (after d c) = [] := by simp [peelHole, he]
    rw [work, work, sides_peel_of_side hs, hh, hLR, hz]
    simp only [List.append_nil, List.length_append, List.length_cons]
    omega
  · have hJ : H.sides.ncard < (H.peel d).sides.ncard := by
      apply Set.ncard_lt_ncard _ (Set.toFinite _)
      rw [sides_peel_of_not_side (valid_of_reachable hH) hs]
      refine Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_union_left, ?_⟩
      intro h
      apply hs
      rw [h]
      simp
    have hg : (H.peel d).sides.ncard ≤ Nat.card T.Dart := Set.ncard_le_card _
    unfold work
    omega

/-- Starting at any time, a stateful policy on a finite map must reach a state
with no chosen dart. -/
theorem stateful_exists_stop_after {σ : Type*} (P : Policy σ)
    (T : Triangulation) [Finite T.Dart] (n : ℕ) :
    ∃ k ≥ n, P.selected (P.run T k).1 (P.run T k).2 = none := by
  by_contra! h
  have hstep (i : ℕ) : work (P.run T (n + i + 1)).1 < work (P.run T (n + i)).1 := by
    obtain ⟨⟨c, d⟩, hd⟩ := Option.ne_none_iff_exists'.mp (h (n + i) (by omega))
    obtain ⟨hc, hcd⟩ := P.selected_mem hd
    rw [P.run_succ_of_selected hd]
    exact work_decreases (P.run_reachable T _) hc hcd
  have hbound (i : ℕ) : work (P.run T (n + i)).1 + i ≤ work (P.run T n).1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hi := hstep i
      change work (P.run T (n + (i + 1))).1 + (i + 1) ≤ work (P.run T n).1
      rw [← Nat.add_assoc n i 1]
      omega
  have hbad := hbound (work (P.run T n).1 + 1)
  omega

end Lemma25Node
end PlanarMapsGrowthFragmentations
