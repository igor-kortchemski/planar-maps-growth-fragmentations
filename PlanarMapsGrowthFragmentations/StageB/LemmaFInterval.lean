/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Peeling.ReachableRegions

/-!
# Active intervals on finite peeling contours

The list of contour vertices is cyclic. In particular, deletion can leave an interval which
straddles the distinguished dart of its new contour.
-/

@[expose] public section

open scoped Classical List

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open WithHoles PeelingD2

/-- After a rotation all active entries come before all inactive entries.
The separate nonemptiness condition on the active interval is imposed by the policy. -/
def IsActiveArc {α : Type*} (active : α → Bool) (xs : List α) : Prop :=
  ∃ a b, xs ~r a ++ b ∧ (∀ x ∈ a, active x = true) ∧ (∀ x ∈ b, active x = false)

/-- Deleting entries from a cyclically contiguous arc preserves cyclic contiguity. -/
theorem IsActiveArc.of_sublist {α : Type*} {active : α → Bool} {xs ys : List α}
    (h : IsActiveArc active xs) (hy : ys <+ xs) : IsActiveArc active ys := by
  obtain ⟨a, b, hr, ha, hb⟩ := h
  have hc : Relation.Comp List.Sublist List.IsRotated ys (a ++ b) := ⟨xs, hy, hr⟩
  rw [← List.comp_isRotated_sublist] at hc
  obtain ⟨zs, hz, hz'⟩ := hc
  obtain ⟨a', b', rfl, ha', hb'⟩ := List.sublist_append_iff.mp hz'
  exact ⟨a', b', hz, fun x hx => ha x (ha'.subset hx), fun x hx => hb x (hb'.subset hx)⟩

/-- Rotating a contour does not change whether its active vertices form an arc. -/
theorem IsActiveArc.rotate {α : Type*} {active : α → Bool} {xs ys : List α}
    (h : IsActiveArc active xs) (hr : xs ~r ys) : IsActiveArc active ys := by
  obtain ⟨a, b, hab, ha, hb⟩ := h
  exact ⟨a, b, hr.symm.trans hab, ha, hb⟩

/-- Replacing each entry by consecutive entries of the same activity preserves an active arc. -/
theorem IsActiveArc.flatMap {α β : Type*} {active : α → Bool} {active' : β → Bool}
    {xs : List α} (h : IsActiveArc active xs) (f : α → List β)
    (hf : ∀ x ∈ xs, ∀ y ∈ f x, active' y = active x) :
    IsActiveArc active' (xs.flatMap f) := by
  obtain ⟨a, b, hr, ha, hb⟩ := h
  have hrot : xs.flatMap f ~r (a ++ b).flatMap f := by
    obtain ⟨k, hk, h⟩ := List.isRotated_iff_mod.mp hr
    rw [← h, List.rotate_eq_drop_append_take hk, List.flatMap_append]
    nth_rw 1 [← List.take_append_drop k xs, List.flatMap_append]
    exact List.isRotated_append
  rw [List.flatMap_append] at hrot
  refine ⟨a.flatMap f, b.flatMap f, hrot, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, hy⟩ := List.mem_flatMap.mp hy
    rw [hf x (hr.mem_iff.mpr (List.mem_append_left _ hx)) y hy, ha x hx]
  · intro y hy
    obtain ⟨x, hx, hy⟩ := List.mem_flatMap.mp hy
    rw [hf x (hr.mem_iff.mpr (List.mem_append_right _ hx)) y hy, hb x hx]

private theorem flatMap_replace_head {α : Type*} [DecidableEq α] {v : α} {xs ys : List α}
    (hv : v ∉ xs) :
    (v :: xs).flatMap (fun x => if x = v then ys else [x]) = ys ++ xs := by
  rw [List.flatMap_cons, ite_eq_left rfl]
  congr 1
  calc
    _ = xs.flatMap (fun x => [x]) := by
      apply List.flatMap_congr
      intro x hx
      exact ite_eq_right (fun he : x = v => hv (he ▸ hx))
    _ = xs := List.flatMap_singleton' _

private theorem IsActiveArc.replace_head {α : Type*} {active : α → Bool} {v : α}
    {xs ys : List α} (h : IsActiveArc active (v :: xs)) (hv : v ∉ xs)
    (hy : ∀ y ∈ ys, active y = active v) : IsActiveArc active (ys ++ xs) := by
  classical
  let f (x : α) := if x = v then ys else [x]
  have hf : ∀ x ∈ v :: xs, ∀ y ∈ f x, active y = active x := by
    intro x hx y hy'
    by_cases he : x = v
    · subst x
      exact hy y (by simpa [f] using hy')
    · have : y = x := by simpa [f, he] using hy'
      rw [this]
  have h' := h.flatMap f hf
  rwa [show (v :: xs).flatMap f = ys ++ xs from flatMap_replace_head hv] at h'

/-- Inserting an active vertex between two contour entries preserves the active arc if at
least one of those entries is active. The last entry is adjacent to the first. -/
theorem IsActiveArc.insert_after {α : Type*} {active : α → Bool} {v w : α} {xs : List α}
    (h : IsActiveArc active (v :: xs)) (hn : (v :: xs).Nodup)
    (hw : active w = true) (hv : active v = true ∨ active (xs.headD v) = true) :
    IsActiveArc active (v :: w :: xs) := by
  by_cases ha : active v = true
  · have hh : ∀ y ∈ [v, w], active y = active v := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · rfl
      · obtain rfl : y = w := by simpa using hy
        exact hw.trans ha.symm
    exact h.replace_head (List.nodup_cons.mp hn).1 hh
  · cases xs with
    | nil => exact False.elim (ha (hv.elim id id))
    | cons u us =>
      have hr : v :: u :: us ~r u :: (us ++ [v]) :=
        List.IsRotated.cons_append_singleton
      have hrot := h.rotate hr
      have hu : active u = true := hv.resolve_left ha
      have hh : ∀ y ∈ [w, u], active y = active u := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hw.trans hu.symm
        · obtain rfl : y = u := by simpa using hy
          rfl
      have hd' := hr.nodup_iff.mp hn
      have hnew := hrot.replace_head (List.nodup_cons.mp hd').1 hh
      exact hnew.rotate (List.IsRotated.cons_append_singleton (a := v)
        (l := w :: u :: us)).symm

private theorem origin_face (T : RootedMap) (d : T.Dart) :
    T.origin (T.face d) = T.origin (T.edge d) :=
  origin_vertex_step (T.edge d)

private theorem split_shape {T : Triangulation} {H : WithHoles T.toRootedMap}
    (hH : H.Reachable) {c : List T.Dart} (hc : c ∈ H.holes) {d : T.Dart} (hd : d ∈ c)
    {k : ℕ} (he : event d (after d c) = .split k) :
    let l := after d c
    let w := T.origin (T.face (T.face d))
    let p : T.Dart → Bool := fun e => decide (T.origin e ≠ w)
    (∃ e ∈ d :: l, T.origin e = w) ∧
      T.origin (T.edge (T.face d)) = w ∧
      T.origin (T.edge (T.face (T.face d))) = T.origin d ∧
      peelHole d l = [T.edge (T.face d) :: l.takeWhile p,
        T.edge (T.face (T.face d)) :: l.dropWhile p] := by
  dsimp only
  let l := after d c
  let w := T.origin (T.face (T.face d))
  let p : T.Dart → Bool := fun e => decide (T.origin e ≠ w)
  change event d l = .split k at he
  have hc₀ : l ≠ [T.edge d] := fun h => by simp [event, h] at he
  have hw : ∃ e ∈ d :: l, T.origin e = w := by
    by_contra hn
    change ¬ ∃ e ∈ d :: l, T.origin e = T.origin (T.face (T.face d)) at hn
    rw [event, ite_eq_right hc₀, ite_eq_right hn] at he
    cases he
  have hside : d ∉ H.sides := by
    obtain ⟨R, hR⟩ := reachableRegions T H hH
    exact fun hs => hc₀ ((hR.close_iff_side (valid_of_reachable hH) hc hd).mpr hs)
  have hrtn := triangle_return T (d := d) (by
    intro h
    apply hside
    change T.leftFace d ∈ H.faces
    rw [h]
    exact (valid_of_reachable hH).external)
  have ha : T.origin (T.edge (T.face d)) = w := (origin_face T.toRootedMap (T.face d)).symm
  have hb : T.origin (T.edge (T.face (T.face d))) = T.origin d := by
    rw [← origin_face, hrtn]
  have hsplit : peelHole d l = [T.edge (T.face d) :: l.takeWhile p,
      T.edge (T.face (T.face d)) :: l.dropWhile p] := by
    unfold peelHole
    dsimp only
    rw [ite_eq_right hc₀]
    split
    · rfl
    · rename_i hn
      exact False.elim (hn hw)
  exact ⟨hw, ha, hb, hsplit⟩

/-- The ordered child vertex lists in terms of the split parameter and the parent
list cut at the peeled edge. The first entry of the first child is also the first
entry of the remaining suffix, with the old head used if that suffix is empty. -/
theorem split_ordered_vertex_lists_with_head {T : Triangulation} {H : WithHoles T.toRootedMap}
    (hH : H.Reachable) {c : List T.Dart} (hc : c ∈ H.holes) {d : T.Dart} (hd : d ∈ c)
    {k : ℕ} (he : event d (after d c) = .split k) :
    let tail := (after d c).map T.origin
    let head := T.origin d
    let suffix := tail.drop k
    suffix.headD head = T.origin (T.face (T.face d)) ∧
      (peelHole d (after d c)).map (List.map T.origin) =
        [suffix.headD head :: tail.take k, head :: suffix] := by
  dsimp only
  let l := after d c
  let w := T.origin (T.face (T.face d))
  let p : T.Dart → Bool := fun e => decide (T.origin e ≠ w)
  obtain ⟨hw, ha, hb, hsplit⟩ := split_shape hH hc hd he
  change (∃ e ∈ d :: l, T.origin e = w) at hw
  change event d l = .split k at he
  have hc₀ : l ≠ [T.edge d] := fun h => by simp [event, h] at he
  have hk : (l.takeWhile p).length = k := by
    rw [event, ite_eq_right hc₀, ite_eq_left hw] at he
    exact Event.split.inj he
  have hpart := List.takeWhile_append_dropWhile (p := p) (l := l)
  have ht : l.take k = l.takeWhile p := by
    rw [← hk]
    simpa only [List.take_left] using (congrArg (List.take (l.takeWhile p).length) hpart).symm
  have hdrop : l.drop k = l.dropWhile p := by
    rw [← hk]
    simpa only [List.drop_left] using (congrArg (List.drop (l.takeWhile p).length) hpart).symm
  have hhead : ((l.dropWhile p).map T.origin).headD (T.origin d) = w := by
    cases hh : l.dropWhile p with
    | nil =>
      obtain ⟨e, he, hew⟩ := hw
      rcases List.mem_cons.mp he with he' | hel
      · simpa only [hh, List.map_nil, List.headD_nil, he'] using hew
      · have hb := List.dropWhile_eq_nil_iff.mp hh e hel
        exact False.elim (of_decide_eq_true hb hew)
    | cons e es =>
      have hh' := List.head?_dropWhile_not p l
      rw [hh] at hh'
      simpa [p, hh] using hh'
  refine ⟨?_, ?_⟩
  · rw [← List.map_drop, hdrop]
    exact hhead
  change (peelHole d l).map (List.map T.origin) =
    [((l.map T.origin).drop k).headD (T.origin d) :: (l.map T.origin).take k,
      T.origin d :: (l.map T.origin).drop k]
  change peelHole d l = [T.edge (T.face d) :: l.takeWhile p,
    T.edge (T.face (T.face d)) :: l.dropWhile p] at hsplit
  rw [hsplit, ← List.map_drop, ← List.map_take, ht, hdrop, hhead]
  simp only [List.map_cons, List.map_nil, ha, hb]
  rfl

/-- The ordered child vertex lists in terms of the split parameter and the parent
list cut at the peeled edge. -/
theorem split_ordered_vertex_lists {T : Triangulation} {H : WithHoles T.toRootedMap}
    (hH : H.Reachable) {c : List T.Dart} (hc : c ∈ H.holes) {d : T.Dart} (hd : d ∈ c)
    {k : ℕ} (he : event d (after d c) = .split k) :
    let tail := (after d c).map T.origin
    let head := T.origin d
    let suffix := tail.drop k
    (peelHole d (after d c)).map (List.map T.origin) =
      [suffix.headD head :: tail.take k, head :: suffix] :=
  (split_ordered_vertex_lists_with_head hH hc hd he).2

/-- For a type I split each new cyclic vertex list is, up to rotation, a sublist of the old one.
This includes the two extreme splits, where one of the children is a monogon. -/
theorem split_children_sublist {T : Triangulation} {H : WithHoles T.toRootedMap}
    (hH : H.Reachable) {c : List T.Dart} (hc : c ∈ H.holes) {d : T.Dart} (hd : d ∈ c)
    {k : ℕ} (he : event d (after d c) = .split k)
    {child : List T.Dart} (hchild : child ∈ peelHole d (after d c)) :
    ∃ ys : List T.Vertex, ys <+ c.map T.origin ∧ ys ~r child.map T.origin := by
  let l := after d c
  let w := T.origin (T.face (T.face d))
  let p : T.Dart → Bool := fun e => decide (T.origin e ≠ w)
  obtain ⟨hw, ha, hb, hsplit⟩ := split_shape hH hc hd he
  change child ∈ peelHole d l at hchild
  rw [hsplit] at hchild
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hchild
  have hold : c.map T.origin ~r T.origin d :: l.map T.origin := by
    simpa only [l, ← List.map_cons, cons_after hd] using
      (show c ~r c.rotate (c.idxOf d) from ⟨_, rfl⟩).map T.origin
  suffices hh : ∃ ys : List T.Vertex,
      ys <+ T.origin d :: l.map T.origin ∧ ys ~r child.map T.origin by
    obtain ⟨ys, hy, hz⟩ := hh
    have hcomp : Relation.Comp List.Sublist List.IsRotated ys (c.map T.origin) :=
      ⟨_, hy, hold.symm⟩
    rw [← List.comp_isRotated_sublist] at hcomp
    obtain ⟨zs, hzs, hsub⟩ := hcomp
    exact ⟨zs, hsub, hzs.symm.trans hz⟩
  rcases hchild with rfl | rfl
  · simp only [List.map_cons, ha]
    cases hdrop : l.dropWhile p with
    | nil =>
      obtain ⟨e, he, hew⟩ := hw
      rcases List.mem_cons.mp he with rfl | hel
      · have ht := List.takeWhile_append_dropWhile (p := p) (l := l)
        rw [hdrop, List.append_nil] at ht
        have hy : w :: (l.takeWhile p).map T.origin = T.origin e :: l.map T.origin :=
          congrArg₂ List.cons hew.symm (congrArg (List.map T.origin) ht)
        exact ⟨_, by rw [hy], List.IsRotated.refl _⟩
      · have h := List.dropWhile_eq_nil_iff.mp hdrop e hel
        exact False.elim (of_decide_eq_true h hew)
    | cons e es =>
      have hfail := List.head?_dropWhile_not p l
      rw [hdrop] at hfail
      have hew : T.origin e = w := by simpa [p] using hfail
      have ht := List.takeWhile_append_dropWhile (p := p) (l := l)
      rw [hdrop] at ht
      refine ⟨(l.takeWhile p).map T.origin ++ [w], ?_, List.isRotated_concat _ _⟩
      apply List.Sublist.cons
      calc
        _ <+ ((l.takeWhile p) ++ e :: es).map T.origin := by
          rw [List.map_append, List.map_cons, hew]
          exact (List.Sublist.refl _).append (List.cons_sublist_cons.mpr (List.nil_sublist _))
        _ = l.map T.origin := congrArg (List.map T.origin) ht
  · simp only [List.map_cons, hb]
    exact ⟨_, (List.dropWhile_sublist p).map _ |>.cons_cons _, List.IsRotated.refl _⟩

/-- Restricting the labels to either child of a split preserves cyclic contiguity and can
lose at most one active vertex per unit of perimeter lost. The same count inequalities
apply to any Boolean test of the vertex labels. -/
theorem split_active_arc {T : Triangulation} {H : WithHoles T.toRootedMap}
    (hH : H.Reachable) {c : List T.Dart} (hc : c ∈ H.holes) {d : T.Dart} (hd : d ∈ c)
    {k : ℕ} (he : event d (after d c) = .split k)
    {child : List T.Dart} (hchild : child ∈ peelHole d (after d c))
    {active : T.Vertex → Bool} (ha : IsActiveArc active (c.map T.origin)) :
    IsActiveArc active (child.map T.origin) ∧
      (∀ p : T.Vertex → Bool,
        (c.map T.origin).countP p - (c.length - child.length) ≤
          (child.map T.origin).countP p ∧
        (child.map T.origin).countP p ≤ (c.map T.origin).countP p) := by
  obtain ⟨ys, hsub, hrot⟩ := split_children_sublist hH hc hd he hchild
  refine ⟨(ha.of_sublist hsub).rotate hrot, fun p => ?_⟩
  have hcount := hrot.perm.countP_eq p
  have hlen := hrot.perm.length_eq
  simp only [List.length_map] at hlen
  rw [← hcount, ← hlen]
  exact ⟨by simpa only [List.length_map] using hsub.le_countP p, hsub.countP_le⟩

private theorem walk_head_origin {T : RootedMap} {l : List T.Dart} {x y : T.Vertex}
    (h : Walk x l y) : (l.map T.origin).headD y = x := by
  cases h <;> rfl

/-- Each child of a split contains the third vertex of the peeled triangle and at
least one endpoint of the peeled edge. An internal active edge thus leaves an active
vertex on either child, and the third vertex is available for the singleton fallback. -/
theorem split_child_vertices {T : Triangulation} {H : WithHoles T.toRootedMap}
    (hH : H.Reachable) {c : List T.Dart} (hc : c ∈ H.holes) {d : T.Dart} (hd : d ∈ c)
    {k : ℕ} (he : event d (after d c) = .split k)
    {child : List T.Dart} (hchild : child ∈ peelHole d (after d c)) :
    T.origin (T.face (T.face d)) ∈ child.map T.origin ∧
      (T.origin d ∈ child.map T.origin ∨ T.target d ∈ child.map T.origin) := by
  let l := after d c
  let w := T.origin (T.face (T.face d))
  let p : T.Dart → Bool := fun e => decide (T.origin e ≠ w)
  obtain ⟨hw, ha, hb, heq⟩ := split_shape hH hc hd he
  change (∃ e ∈ d :: l, T.origin e = w) at hw
  change child ∈ peelHole d l at hchild
  rw [heq] at hchild
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hchild
  have hw_right : w = T.origin d ∨ w ∈ (l.dropWhile p).map T.origin := by
    cases hdrop : l.dropWhile p with
    | nil =>
      obtain ⟨e, he, hew⟩ := hw
      rcases List.mem_cons.mp he with he' | hel
      · exact Or.inl (hew.symm.trans (congrArg T.origin he'))
      · have hh := List.dropWhile_eq_nil_iff.mp hdrop e hel
        simp [p, hew] at hh
    | cons e es =>
      have hh := List.head?_dropWhile_not p l
      rw [hdrop] at hh
      have hew : T.origin e = w := by simpa [p] using hh
      exact Or.inr (List.mem_map.mpr ⟨e, List.mem_cons_self, hew⟩)
  rcases hchild with rfl | rfl
  · rw [List.map_cons, ha]
    refine ⟨List.mem_cons_self, ?_⟩
    obtain ⟨R, hR⟩ := reachableRegions T H hH
    have hs := (hR.simple c hc).rotate_at hd
    have hh : (l.map T.origin).headD (T.origin d) = T.target d := by
      obtain ⟨x, hx⟩ := hs.closed
      change Walk x (d :: l) x at hx
      cases hx with
      | cons _ ht => exact walk_head_origin ht
    cases hl : l with
    | nil =>
      have hew : T.origin d = w := by simpa [hl] using hw
      exact Or.inl (List.mem_cons.mpr (Or.inl hew))
    | cons a rest =>
      right
      have horg : T.origin a = T.target d := by simpa [hl] using hh
      rw [← horg]
      by_cases h : p a = true
      · change T.origin a ∈ w :: (l.takeWhile p).map T.origin
        rw [hl, List.takeWhile_cons, ite_eq_left h]
        simp
      · have hew : T.origin a = w := by simpa [p] using h
        exact List.mem_cons.mpr (Or.inl hew)
  · rw [List.map_cons, hb]
    exact ⟨List.mem_cons.mpr hw_right, Or.inl List.mem_cons_self⟩

/-- The non-closing growth event replaces the selected contour by a single contour,
inserting the new vertex after the peeled dart's origin. -/
theorem grow_contour {T : Triangulation} {H : WithHoles T.toRootedMap}
    (hH : H.Reachable) {c : List T.Dart} (hc : c ∈ H.holes) {d : T.Dart} (hd : d ∈ c)
    (he : event d (after d c) = .grow) :
    ∃ child, peelHole d (after d c) = [child] ∧
      child.map T.origin = T.origin d :: T.origin (T.face (T.face d)) ::
        (after d c).map T.origin := by
  let l := after d c
  let w := T.origin (T.face (T.face d))
  change event d l = .grow at he
  have hc₀ : l ≠ [T.edge d] := fun h => by simp [event, h] at he
  have hno : ¬ ∃ e ∈ d :: l, T.origin e = w := by
    intro hy
    change ∃ e ∈ d :: l, T.origin e = T.origin (T.face (T.face d)) at hy
    rw [event, ite_eq_right hc₀, ite_eq_left hy] at he
    cases he
  obtain ⟨R, hR⟩ := reachableRegions T H hH
  have hside : d ∉ H.sides :=
    fun hs => hc₀ ((hR.close_iff_side (valid_of_reachable hH) hc hd).mpr hs)
  have hrtn := triangle_return T (d := d) (by
    intro h
    apply hside
    change T.leftFace d ∈ H.faces
    rw [h]
    exact (valid_of_reachable hH).external)
  have hchild' : peelHole d l = [T.edge (T.face (T.face d)) :: T.edge (T.face d) :: l] := by
    unfold peelHole
    dsimp only
    rw [ite_eq_right hc₀]
    split
    · rename_i h
      exact False.elim (hno h)
    · rfl
  refine ⟨_, hchild', ?_⟩
  rw [List.map_cons, List.map_cons, ← origin_face, hrtn,
    ← origin_face T.toRootedMap (T.face d)]

/-- The vertex after the peeled dart in the rotated contour is its target. This
also holds on a monogon, where the two endpoints agree. -/
theorem target_after_head {T : RootedMap} {c : List T.Dart} {d : T.Dart}
    (hs : SimpleCycle c) (hd : d ∈ c) :
    ((after d c).map T.origin).headD (T.origin d) = T.target d := by
  obtain ⟨x, hx⟩ := (hs.rotate_at hd).closed
  cases hx with
  | cons _ ht => exact walk_head_origin ht

/-- Creation inserts the new vertex between the endpoints of the peeled edge. If the
inserted vertex is active and one endpoint was active, this preserves the active arc.
A test of the labels gains exactly one count when the new vertex passes the test. -/
theorem grow_active_arc {T : Triangulation} {H : WithHoles T.toRootedMap}
    (hH : H.Reachable) {c : List T.Dart} (hc : c ∈ H.holes) {d : T.Dart} (hd : d ∈ c)
    (he : event d (after d c) = .grow)
    {active : T.Vertex → Bool} (ha : IsActiveArc active (c.map T.origin))
    (hend : active (T.origin d) = true ∨ active (T.target d) = true)
    (hnew : active (T.origin (T.face (T.face d))) = true)
    {child : List T.Dart} (hchild : child ∈ peelHole d (after d c)) :
    IsActiveArc active (child.map T.origin) ∧
      ∀ p : T.Vertex → Bool,
        (child.map T.origin).countP p = (c.map T.origin).countP p +
          if p (T.origin (T.face (T.face d))) then 1 else 0 := by
  let l := after d c
  obtain ⟨q, hq, hv⟩ := grow_contour hH hc hd he
  rw [hq, List.mem_singleton] at hchild
  subst child
  have hold : c.map T.origin ~r T.origin d :: l.map T.origin := by
    simpa only [l, ← List.map_cons, cons_after hd] using
      (show c ~r c.rotate (c.idxOf d) from ⟨_, rfl⟩).map T.origin
  obtain ⟨R, hR⟩ := reachableRegions T H hH
  have hs := hR.simple c hc
  have hhead := target_after_head hs hd
  change q.map T.origin = T.origin d :: T.origin (T.face (T.face d)) :: l.map T.origin at hv
  rw [hv]
  refine ⟨(ha.rotate hold).insert_after (hs.rotate_at hd).distinct_origins hnew
    (by rwa [hhead]), fun p => ?_⟩
  rw [hold.perm.countP_eq p]
  simp only [List.countP_cons]
  split <;> split <;> omega

end LemmaF
end PlanarMapsGrowthFragmentations
