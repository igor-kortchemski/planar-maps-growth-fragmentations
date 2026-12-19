/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Peeling.ReachableRegions
public import PlanarMapsGrowthFragmentations.Proofs.Proposition3FiniteLists
public import PlanarMapsGrowthFragmentations.Proofs.Proposition3FiniteWeights

/-!
# Freezing holes at a prescribed perimeter

The stopping line used for Lemma 25 is obtained by peeling the first available hole below the
target perimeter until there are no such holes.
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

open PeelingD2 WithHoles Proposition3Finite

/-- Choose the first dart of the first hole strictly below the target perimeter. -/
def freezeAt (m : ℕ) : PeelingAlgorithm where
  next _ h := (h.holes.find? (fun c => decide (c.length < m))).bind List.head?
  mem_hole T h d hd := by
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp hd
    exact ⟨c, List.mem_of_find?_eq_some hc, by cases c <;> simp_all⟩
  next_eq _ _ h _ f _ _ hf := by
    simp only [hf.holes, List.find?_map, Function.comp_def, List.length_map]
    cases h.holes.find? (fun c => decide (c.length < m)) <;> simp

/-- If the freeze-at-perimeter exploration peels a dart, that dart belongs to a hole
below the target perimeter. -/
theorem freezeAt_next_small {m : ℕ} {T : Triangulation} {H : WithHoles T.toRootedMap}
    {d : T.Dart} (hd : (freezeAt m).next T H = some d) :
    ∃ c ∈ H.holes, d ∈ c ∧ c.length < m := by
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp hd
  refine ⟨c, List.mem_of_find?_eq_some hc, ?_, ?_⟩
  · cases c <;> simp_all
  · exact of_decide_eq_true (List.find?_some (p := fun c : List T.Dart => decide (c.length < m)) hc)

/-- A reachable stopped state has no hole strictly below the target perimeter. -/
theorem freezeAt_stopped_ge {m : ℕ} {T : Triangulation} {H : WithHoles T.toRootedMap}
    (hH : H.Reachable) (hn : (freezeAt m).next T H = none) :
    ∀ c ∈ H.holes, m ≤ c.length := by
  have hfind : H.holes.find? (fun c => decide (c.length < m)) = none := by
    cases hf : H.holes.find? (fun c => decide (c.length < m)) with
    | none => rfl
    | some c =>
      have hc := (valid_of_reachable hH).nonempty c (List.mem_of_find?_eq_some hf)
      change (H.holes.find? _).bind List.head? = none at hn
      rw [hf] at hn
      exact False.elim (hc (List.head?_eq_none_iff.mp hn))
  intro c hc
  exact Nat.le_of_not_gt (fun hm => List.find?_eq_none.mp hfind c hc (decide_eq_true hm))

private theorem child_perimeter_le {q : ℕ} {e : Event}
    (he : e = .grow ∨ e = .close ∨ ∃ k < q, e = .split k) :
    ∀ p ∈ replacementPerimeters q e, p ≤ q + 1 := by
  rcases he with rfl | rfl | ⟨k, hk, rfl⟩
  · simp [replacementPerimeters]
  · simp [replacementPerimeters]
  · intro p hp
    simp [replacementPerimeters] at hp
    rcases hp with rfl | rfl <;> omega

/-- A freeze-at-perimeter exploration started below or at the target never overshoots it. -/
theorem freezeAt_holes_le {m : ℕ} {T : Triangulation} (hp : T.perimeter ≤ m) (n : ℕ) :
    ∀ c ∈ ((freezeAt m).explore T n).holes, c.length ≤ m := by
  induction n with
  | zero => simpa [PeelingAlgorithm.explore, start, length_boundary] using hp
  | succ n ih =>
    let H := (freezeAt m).explore T n
    change ∀ c ∈ (match (freezeAt m).next T H with
      | some d => H.peel d
      | none => H).holes, c.length ≤ m
    cases hn : (freezeAt m).next T H with
    | none => exact ih
    | some d =>
      obtain ⟨c, hc, hd, hsmall⟩ := freezeAt_next_small hn
      obtain ⟨L, R, hLR⟩ := List.append_of_mem hc
      obtain ⟨regions, hregions⟩ := reachableRegions T H (explore_reachable _ _ _)
      rw [peel_holes_append hregions hLR hd, List.append_assoc]
      intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact ih b (hLR ▸ List.mem_append_left _ hb)
      rcases List.mem_append.mp hb with hb | hb
      · let e := event d (after d c)
        have had : e = .grow ∨ e = .close ∨ ∃ k < c.length, e = .split k := by
          have h := event_admissible hd
          generalize he : event d (after d c) = E at h
          cases E with
          | close => exact Or.inr (Or.inl he)
          | grow => exact Or.inl he
          | split k => exact Or.inr (Or.inr ⟨k, h, he⟩)
        have hchild := List.mem_map_of_mem (f := List.length) hb
        rw [replacement_perimeters T.toRootedMap hd e rfl] at hchild
        exact (child_perimeter_le had _ hchild).trans (by omega)
      · exact ih b (hLR ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hb))

/-- On a finite triangulation started below or at the target, the stopping line
is reached in finite time and all surviving holes have exactly the target perimeter. -/
theorem exists_freezeAt_stopping_line {m : ℕ} (T : Triangulation) [Finite T.Dart]
    (hp : T.perimeter ≤ m) :
    ∃ n, (freezeAt m).next T ((freezeAt m).explore T n) = none ∧
      ∀ c ∈ ((freezeAt m).explore T n).holes, c.length = m := by
  obtain ⟨n, hn⟩ : ∃ n, (freezeAt m).next T ((freezeAt m).explore T n) = none := by
    by_contra! h
    simpa [PeelingAlgorithm.stopTime, firstTime, h] using stopTime_lt_top (freezeAt m) T
  exact ⟨n, hn, fun c hc => le_antisymm (freezeAt_holes_le hp n c hc)
    (freezeAt_stopped_ge (explore_reachable _ _ _) hn c hc)⟩

end Lemma25Node
end PlanarMapsGrowthFragmentations
