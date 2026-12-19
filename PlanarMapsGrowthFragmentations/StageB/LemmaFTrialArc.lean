/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFInvariant

/-!
# Side polygons cut from the active arc of a finite contour
-/

@[expose] public section

open scoped List

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open WithHoles PeelingD2

/-- After cutting an active arc at an internal edge, a sufficiently long arc can
supply an active window of the required size on at least one side. This applies
when the inactive gap is empty and when it is nonempty. -/
theorem active_window_either_side {α : Type*} (active : α → Prop)
    (left gap right : List α) {k : ℕ} (h : 2 * k ≤ left.length + right.length)
    (hl : ∀ v ∈ left, active v) (hr : ∀ v ∈ right, active v) :
    (∀ v ∈ (right ++ gap ++ left).take k, active v) ∨
      ∀ v ∈ (right ++ gap ++ left).reverse.take k, active v := by
  by_cases hk : k ≤ right.length
  · left
    intro v hv
    rw [List.append_assoc, List.take_append_of_le_length hk] at hv
    exact hr v (List.mem_of_mem_take hv)
  · right
    intro v hv
    rw [List.reverse_append, List.take_append_of_le_length (by simp; omega)] at hv
    exact hl v (List.mem_reverse.mp (List.mem_of_mem_take hv))

private theorem split_dart_children {T : Triangulation} {H : WithHoles T.toRootedMap}
    (hH : H.Reachable) {c : List T.Dart} (hc : c ∈ H.holes) {d : T.Dart} (hd : d ∈ c)
    {k : ℕ} (he : event d (after d c) = .split k) :
    ∃ a b, peelHole d (after d c) = [a, b] ∧
      a.map T.origin = T.origin (T.face (T.face d)) :: ((after d c).map T.origin).take k ∧
      b.map T.origin = T.origin d :: ((after d c).map T.origin).drop k := by
  obtain ⟨hw, hh⟩ := split_ordered_vertex_lists_with_head hH hc hd he
  rw [hw] at hh
  have hl : (peelHole d (after d c)).length = 2 := by simpa using congrArg List.length hh
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hl
  rw [hab] at hh
  exact ⟨a, b, hab, (List.cons.inj hh).1, (List.cons.inj (List.cons.inj hh).2).1⟩

/-- A split toward a completely active forward window has an all-active first child.
The first child has perimeter `k+1`. -/
theorem split_active_forward_child {T : Triangulation} {H : WithHoles T.toRootedMap}
    (hH : H.Reachable) {c : List T.Dart} (hc : c ∈ H.holes) {d : T.Dart} (hd : d ∈ c)
    {k : ℕ} (he : event d (after d c) = .split k) (hk : k < (after d c).length)
    {active : T.Vertex → Prop}
    (ha : ∀ v ∈ ((after d c).map T.origin).take (k + 1), active v) :
    ∃ a b, peelHole d (after d c) = [a, b] ∧ a.length = k + 1 ∧
      ∀ v ∈ a.map T.origin, active v := by
  obtain ⟨a, b, hab, hleft, hright⟩ := split_dart_children hH hc hd he
  obtain ⟨hw, _⟩ := split_ordered_vertex_lists_with_head hH hc hd he
  let l := (after d c).map T.origin
  have hidx : k < l.length := by simpa [l] using hk
  have hw' : l[k] = T.origin (T.face (T.face d)) := by
    change (l.drop k).headD (T.origin d) = _ at hw
    rwa [List.drop_eq_getElem_cons hidx] at hw
  have hlen := congrArg List.length hleft
  refine ⟨a, b, hab, ?_, ?_⟩
  · simpa [List.length_take, min_eq_left hk.le, Nat.add_comm] using hlen
  · intro v hv
    rw [hleft] at hv
    change v ∈ _ :: l.take k at hv
    apply ha
    change v ∈ l.take (k + 1)
    rw [List.take_succ_eq_append_getElem hidx, hw']
    rcases List.mem_cons.mp hv with rfl | hv
    · exact List.mem_append_right _ (by simp)
    · exact List.mem_append_left _ hv

/-- The opposite orientation cuts the backward window. This uses the finite contour
length in the ordered split index, including when the active arc reaches the full cycle. -/
theorem split_active_backward_child {T : Triangulation} {H : WithHoles T.toRootedMap}
    (hH : H.Reachable) {c : List T.Dart} (hc : c ∈ H.holes) {d : T.Dart} (hd : d ∈ c)
    {k : ℕ} (hk : k ≤ (after d c).length)
    (he : event d (after d c) = .split ((after d c).length - k))
    {active : T.Vertex → Prop} (hhead : active (T.origin d))
    (ha : ∀ v ∈ ((after d c).map T.origin).reverse.take k, active v) :
    ∃ a b, peelHole d (after d c) = [a, b] ∧ b.length = k + 1 ∧
      ∀ v ∈ b.map T.origin, active v := by
  obtain ⟨a, b, hab, hleft, hright⟩ := split_dart_children hH hc hd he
  have hlen := congrArg List.length hright
  refine ⟨a, b, hab, ?_, ?_⟩
  · simp only [List.length_map, List.length_cons, List.length_drop] at hlen
    omega
  · intro v hv
    rw [hright, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact hhead
    · apply ha
      rw [List.take_reverse, List.mem_reverse, List.length_map]
      exact hv

end LemmaF
end PlanarMapsGrowthFragmentations
