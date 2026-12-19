/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Peeling.RigidityVertices

/-!
# Rigidity of one peeling step

At corresponding darts the event gives the ordered replacement contours and specifies how the
isomorphism extends across the peeled edge.
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace PeelingD2

open WithHoles

variable {T U : RootedMap} {h : WithHoles T} {j : WithHoles U}
variable {f g : T.Dart → U.Dart} {d : T.Dart} {c : List T.Dart}

/-- An isomorphism carries a selected hole to the hole selected by its corresponding dart. -/
theorem mapped_hole_mem (hf : IsIso f h j) (hc : c ∈ h.holes) :
    c.map (across f) ∈ j.holes :=
  hf.holes ▸ List.mem_map_of_mem hc

/-- The selected hole is replaced in place, with all other holes retaining their order. -/
theorem peel_holes_append {R} (hr : IsRegions h R) {p q : List (List T.Dart)}
    (hc : h.holes = p ++ c :: q) (hd : d ∈ c) :
    (h.peel d).holes = p ++ peelHole d (after d c) ++ q := by
  have hpq := List.pairwise_append.mp (hc ▸ hr.darts_disjoint)
  have hnP (a : List T.Dart) (ha : a ∈ p) : d ∉ a :=
    fun hm => List.disjoint_left.mp (hpq.2.2 _ ha _ (by simp)) hm hd
  have hnQ (a : List T.Dart) (ha : a ∈ q) : d ∉ a :=
    fun hm => List.disjoint_left.mp ((List.pairwise_cons.mp hpq.2.1).1 _ ha) hd hm
  have flatten (l : List (List T.Dart)) (hn : ∀ a ∈ l, d ∉ a) :
      l.flatMap (fun a => if d ∈ a then peelHole d (after d a) else [a]) = l := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons, ite_eq_right (hn _ (by simp)),
        ih (fun b hb => hn _ (List.mem_cons_of_mem _ hb))]
      rfl
  change h.holes.flatMap _ = _
  rw [hc, List.flatMap_append, List.flatMap_cons, ite_eq_left hd,
    flatten p hnP, flatten q hnQ, List.append_assoc]

/-- Equality of the resulting states implies equality of the events at corresponding darts. -/
theorem event_eq_of_same_peel {R R'} (hr : IsRegions h R) (hr' : IsRegions j R')
    (hf : IsIso f h j) (hv : Valid h) (hc : c ∈ h.holes) (hd : d ∈ c)
    (hs : (h.peel d).Same (j.peel (across f d))) :
    event d (after d c) = event (across f d) (after (across f d) (c.map (across f))) := by
  obtain ⟨p, q, hpq⟩ := List.append_of_mem hc
  have hj : j.holes = p.map (List.map (across f)) ++
      c.map (across f) :: q.map (List.map (across f)) := by
    rw [hf.holes, hpq, List.map_append, List.map_cons]
  have he := same_perimeters hs
  rw [peel_holes_append hr hpq hd, peel_holes_append hr' hj (List.mem_map_of_mem hd)] at he
  simp only [List.map_append, List.map_map, Function.comp_def, List.length_map] at he
  exact (peelHole_perimeters_eq_iff (by rw [after_map_across hf hv hc hd, List.length_map])).mp
    (List.append_cancel_right (List.append_cancel_left
      (by simpa only [List.append_assoc] using he)))

/-- An event is a closure exactly when the selected hole consists of opposite darts. -/
theorem event_close_iff {a : T.Dart} {l : List T.Dart} :
    event a l = .close ↔ l = [T.edge a] := by
  unfold event
  split
  · simp_all
  · split <;> simp_all

private theorem close_side_map {R R'} (hr : IsRegions h R) (hr' : IsRegions j R')
    (hv : Valid h) (hj : Valid j) (hf : IsIso f h j) (hc : c ∈ h.holes) (hd : d ∈ c)
    (hs : d ∈ h.sides) (hs' : across f d ∈ j.sides) : f d = across f d := by
  have he := (hr.close_iff_side hv hc hd).mpr hs
  have he' := (hr'.close_iff_side hj (mapped_hole_mem hf hc) (List.mem_map_of_mem hd)).mpr hs'
  rw [after_map_across hf hv hc hd, he, List.map_singleton] at he'
  have hh := List.singleton_inj.mp he'
  simpa only [across, T.edge_edge, U.edge_edge] using congrArg U.edge hh

/-- The peeled sides form the old set for a closure and add the three new sides otherwise. -/
theorem sides_peel_of_side {a : T.Dart} (ha : a ∈ h.sides) : (h.peel a).sides = h.sides := by
  have he : (h.peel a).faces = h.faces := Set.insert_eq_of_mem ha
  exact congrArg (fun s => T.leftFace ⁻¹' s) he

/-- A non-closing peel reveals a triangular face disjoint from the old sides. -/
theorem sides_peel_of_not_side {T₀ : Triangulation} {H : WithHoles T₀.toRootedMap}
    (hv : Valid H) {a : T₀.Dart} (ha : a ∉ H.sides) :
    (H.peel a).sides = H.sides ∪ {a, T₀.face a, T₀.face (T₀.face a)} := by
  have hf : T₀.leftFace a ≠ T₀.externalFace := by
    intro he
    apply ha
    change T₀.leftFace a ∈ H.faces
    rw [he]
    exact hv.external
  ext x
  simp only [mem_sides_peel, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun he => he.elim (fun h => Or.inr (face_triangle T₀ _ _ hf h)) Or.inl, ?_⟩
  rintro (he | rfl | rfl | rfl)
  · exact Or.inr he
  · exact Or.inl rfl
  · exact Or.inl (leftFace_face _)
  · exact Or.inl ((leftFace_face _).trans (leftFace_face _))

private theorem takeWhile_eq_take_length {α : Type*} (P : α → Bool) (l : List α) :
    l.takeWhile P = l.take (l.takeWhile P).length := by
  simpa only [List.takeWhile_append_dropWhile] using
    (List.take_append_length (l₁ := l.takeWhile P) (l₂ := l.dropWhile P)).symm

private theorem dropWhile_eq_drop_length {α : Type*} (P : α → Bool) (l : List α) :
    l.dropWhile P = l.drop (l.takeWhile P).length := by
  simpa only [List.takeWhile_append_dropWhile] using
    (List.drop_append_length (l₁ := l.takeWhile P) (l₂ := l.dropWhile P)).symm

private theorem peelHole_map_of_event {a : T.Dart} {a' : U.Dart}
    {l : List T.Dart} {l' : List U.Dart} (b : T.Dart → U.Dart)
    (hl : l' = l.map b) (he : event a l = event a' l')
    (ha : b (T.edge (T.face a)) = U.edge (U.face a'))
    (hb : b (T.edge (T.face (T.face a))) = U.edge (U.face (U.face a'))) :
    (peelHole a' l') = (peelHole a l).map (List.map b) := by
  by_cases hc : l = [T.edge a]
  · have hc' := event_close_iff.mp (he.symm.trans (event_close_iff.mpr hc))
    simp [peelHole, hc, hc']
  have hc' : l' ≠ [U.edge a'] := fun hh => hc (event_close_iff.mp
    (he.trans (event_close_iff.mpr hh)))
  by_cases hs : ∃ e ∈ a :: l, T.origin e = T.origin (T.face (T.face a))
  · by_cases hs' : ∃ e ∈ a' :: l', U.origin e = U.origin (U.face (U.face a'))
    · simp only [event, ite_eq_right hc, ite_eq_right hc', ite_eq_left hs, ite_eq_left hs',
        Event.split.injEq] at he
      let p (x : T.Dart) := decide (T.origin x ≠ T.origin (T.face (T.face a)))
      let q (x : U.Dart) := decide (U.origin x ≠ U.origin (U.face (U.face a')))
      change (l.takeWhile p).length = (l'.takeWhile q).length at he
      simp only [peelHole, ite_eq_right hc, ite_eq_right hc', ite_eq_left hs, ite_eq_left hs']
      change [U.edge (U.face a') :: l'.takeWhile q,
        U.edge (U.face (U.face a')) :: l'.dropWhile q] =
          [T.edge (T.face a) :: l.takeWhile p,
            T.edge (T.face (T.face a)) :: l.dropWhile p].map (List.map b)
      rw [takeWhile_eq_take_length q l', dropWhile_eq_drop_length q l',
        ← he, hl, takeWhile_eq_take_length p l, dropWhile_eq_drop_length p l]
      have hk := congrArg List.length (takeWhile_eq_take_length p l).symm
      simp only [List.map_cons, List.map_nil, List.map_take, List.map_drop, ha, hb, hk]
    · simp only [event, ite_eq_right hc, ite_eq_right hc', ite_eq_left hs,
        ite_eq_right hs'] at he
      cases he
  · by_cases hs' : ∃ e ∈ a' :: l', U.origin e = U.origin (U.face (U.face a'))
    · simp only [event, ite_eq_right hc, ite_eq_right hc', ite_eq_right hs,
        ite_eq_left hs'] at he
      cases he
    · simp only [peelHole, ite_eq_right hc, ite_eq_right hc', ite_eq_right hs,
        ite_eq_right hs', List.map_cons, List.map_nil, ha, hb]
      rw [hl]

private theorem peel_holes_map {R R'} (hr : IsRegions h R) (hr' : IsRegions j R')
    (hv : Valid h) (hf : IsIso f h j) (hc : c ∈ h.holes) (hd : d ∈ c)
    (he : event d (after d c) = event (across f d) (after (across f d) (c.map (across f))))
    (hag : EqOn f g h.sides)
    (hga : g (T.face d) = U.face (across f d))
    (hgb : g (T.face (T.face d)) = U.face (U.face (across f d))) :
    (j.peel (across f d)).holes = (h.peel d).holes.map (List.map (across g)) := by
  obtain ⟨p, q, hpq⟩ := List.append_of_mem hc
  have hj : j.holes = p.map (List.map (across f)) ++
      c.map (across f) :: q.map (List.map (across f)) := by
    rw [hf.holes, hpq, List.map_append, List.map_cons]
  have map_eq (l : List (List T.Dart)) (hl : ∀ a ∈ l, a ∈ h.holes) :
      l.map (List.map (across f)) = l.map (List.map (across g)) := by
    apply List.map_congr_left
    intro a ha
    apply List.map_congr_left
    intro e he
    exact congrArg U.edge (hag (hv.right_side _ (hl _ ha) _ he))
  have pMap := map_eq p (fun a ha => hpq ▸ List.mem_append_left _ ha)
  have qMap := map_eq q (fun a ha => hpq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ ha))
  have afterEq : (after d c).map (across f) = (after d c).map (across g) := by
    apply List.map_congr_left
    intro a ha
    exact congrArg U.edge (hag (hv.right_side _ hc _
      ((mem_cons_after_iff hd).mp (List.mem_cons_of_mem _ ha))))
  have hreplace := peelHole_map_of_event (across g)
    ((after_map_across hf hv hc hd).trans afterEq) he
    (by simp [across, T.edge_edge, hga]) (by simp [across, T.edge_edge, hgb])
  rw [peel_holes_append hr hpq hd, peel_holes_append hr' hj (List.mem_map_of_mem hd)]
  rw [List.map_append, List.map_append, pMap, qMap, hreplace]

private theorem onHole_remaining {e : T.Dart} (he : OnHole h e) (h₁ : e ≠ d)
    (h₂ : e ≠ T.edge d) : OnHole (h.peel d) e := by
  obtain ⟨q, hq, heq⟩ := he
  by_cases hdq : d ∈ q
  · have hm := (mem_cons_after_iff hdq).mpr heq
    have hh := (List.mem_cons.mp hm).resolve_left h₁
    have hn : after d q ≠ [T.edge d] := fun he => h₂ (by simpa [he] using hh)
    obtain ⟨r, hr, hm⟩ := List.mem_flatten.mp
      ((mem_flatten_peelHole hn).mpr (Or.inr (Or.inr hh)))
    exact ⟨r, List.mem_flatMap.mpr ⟨q, hq, by simpa only [ite_eq_left hdq] using hr⟩, hm⟩
  · exact ⟨q, List.mem_flatMap.mpr ⟨q, hq, by simp [hdq]⟩, heq⟩

private theorem onHole_new {e : T.Dart} (hc : c ∈ h.holes) (hd : d ∈ c)
    (hn : after d c ≠ [T.edge d])
    (he : e = T.edge (T.face d) ∨ e = T.edge (T.face (T.face d))) :
    OnHole (h.peel d) e := by
  obtain ⟨q, hq, hm⟩ := List.mem_flatten.mp
    ((mem_flatten_peelHole hn).mpr (he.elim Or.inl (Or.inr ∘ Or.inl)))
  exact ⟨q, List.mem_flatMap.mpr ⟨c, hc, by simpa only [ite_eq_left hd] using hq⟩, hm⟩

private theorem union_triangle (S : Set T.Dart) (a b e : T.Dart) :
    S ∪ {a, b, e} = insert a (insert b (insert e S)) := by
  ext x
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- A dart map agreeing on the old sides and following the new face induces the peeled isomorphism
when the events agree. -/
theorem isIso_peel_of_agree {T₀ U₀ : Triangulation}
    {H : WithHoles T₀.toRootedMap} {J : WithHoles U₀.toRootedMap}
    {f g : T₀.Dart → U₀.Dart} {R R'} (hr : IsRegions H R) (hr' : IsRegions J R')
    (hv : Valid H) (hj : Valid J) (hf : IsIso f H J) {c : List T₀.Dart} (hc : c ∈ H.holes)
    {d : T₀.Dart} (hd : d ∈ c) (hag : EqOn f g H.sides) (hgd : g d = across f d)
    (hface : ∀ a ∈ (H.peel d).sides, g (T₀.face a) = U₀.face (g a))
    (he : event d (after d c) = event (across f d) (after (across f d) (c.map (across f)))) :
    IsIso g (H.peel d) (J.peel (across f d)) := by
  let d' := across f d
  have hright := hv.right_side _ hc _ hd
  have hge : g (T₀.edge d) = U₀.edge d' := by
    rw [← hag hright]
    exact (U₀.edge_edge _).symm
  have hsa : T₀.face d ∈ (H.peel d).sides :=
    face_mem_sides.mpr (mem_sides_peel.mpr (Or.inl rfl))
  have hga : g (T₀.face d) = U₀.face d' := (hface _ (face_mem_sides.mp hsa)).trans
    (congrArg U₀.face hgd)
  have hgb : g (T₀.face (T₀.face d)) = U₀.face (U₀.face d') :=
    (hface _ hsa).trans (congrArg U₀.face hga)
  have hclose : d ∈ H.sides ↔ d' ∈ J.sides := by
    rw [← hr.close_iff_side hv hc hd,
      ← hr'.close_iff_side hj (mapped_hole_mem hf hc) (List.mem_map_of_mem hd)]
    exact event_close_iff.symm.trans ((congrArg (· = Event.close) he).to_iff.trans event_close_iff)
  change g d = d' at hgd
  change g (T₀.face d) = U₀.face d' at hga
  change g (T₀.face (T₀.face d)) = U₀.face (U₀.face d') at hgb
  have hOld := (isIso_of_eqOn hv hf hag).bijOn
  have hb : BijOn g (H.peel d).sides (J.peel d').sides := by
    by_cases hs : d ∈ H.sides
    · simpa only [sides_peel_of_side hs, sides_peel_of_side (hclose.mp hs)] using hOld
    · have hs' := fun hh => hs (hclose.mpr hh)
      rw [sides_peel_of_not_side hv hs, sides_peel_of_not_side hj hs',
        union_triangle, union_triangle, ← hgb, ← hga, ← hgd]
      have htri' := triangle_darts_ne U₀ (d := d') (by
        intro he
        apply hs'
        change U₀.leftFace d' ∈ J.faces
        rw [he]
        exact hj.external)
      have ha' : U₀.face d' ∉ J.sides := fun hm => hs' (face_mem_sides.mp hm)
      have hb' : U₀.face (U₀.face d') ∉ J.sides := fun hm =>
        hs' (face_mem_sides.mp (face_mem_sides.mp hm))
      refine ((hOld.insert (a := T₀.face (T₀.face d)) (by rw [hgb]; exact hb')).insert
        (a := T₀.face d) ?_).insert (a := d) ?_
      · rw [hga, hgb]
        simp only [Set.mem_insert_iff, not_or]
        exact ⟨Ne.symm htri'.2.2, ha'⟩
      · rw [hgd, hga, hgb]
        simp only [Set.mem_insert_iff, not_or]
        exact ⟨Ne.symm htri'.1, Ne.symm htri'.2.1, hs'⟩
  refine ⟨hb, (hag hv.root_side).symm.trans hf.root, hface, ?_,
    peel_holes_map hr hr' hv hf hc hd he hag hga hgb⟩
  intro a ha hn
  have noHole : ¬ OnHole (H.peel d) (T₀.edge a) := fun ⟨q, hq, hm⟩ => hn q hq hm
  by_cases had : a = d
  · subst a
    rw [hge, hgd]
  by_cases hae : a = T₀.edge d
  · subst a
    rw [T₀.edge_edge, hgd, hge, U₀.edge_edge]
  have haOld : a ∈ H.sides := by
    by_contra hm
    have hs : d ∉ H.sides := fun hs => hm ((sides_peel_of_side hs) ▸ ha)
    rw [sides_peel_of_not_side hv hs, Set.mem_union] at ha
    have ht := ha.resolve_left hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht.resolve_left had with rfl | rfl
    · exact noHole (onHole_new hc hd (fun he => hs ((hr.close_iff_side hv hc hd).mp he))
        (Or.inl rfl))
    · exact noHole (onHole_new hc hd (fun he => hs ((hr.close_iff_side hv hc hd).mp he))
        (Or.inr rfl))
  have hnOld : ∀ q ∈ H.holes, T₀.edge a ∉ q := by
    intro q hq hm
    apply noHole
    exact onHole_remaining ⟨q, hq, hm⟩
      (fun he => hae (T₀.edge.injective (he.trans (T₀.edge_edge _).symm)))
      (fun he => had (T₀.edge.injective he))
  rw [← hag haOld, ← hag (hv.edge_mem_of_no_hole haOld hnOld), hf.edge _ haOld hnOld]

/-- Equal events give a peeled isomorphism extending the given isomorphism on revealed sides. -/
theorem exists_isIso_peel_of_event {T₀ U₀ : Triangulation}
    {H : WithHoles T₀.toRootedMap} {J : WithHoles U₀.toRootedMap}
    {f : T₀.Dart → U₀.Dart} {R R'} (hr : IsRegions H R) (hr' : IsRegions J R')
    (hv : Valid H) (hj : Valid J) (hf : IsIso f H J) {c : List T₀.Dart} (hc : c ∈ H.holes)
    {d : T₀.Dart} (hd : d ∈ c)
    (he : event d (after d c) = event (across f d) (after (across f d) (c.map (across f)))) :
    ∃ g, IsIso g (H.peel d) (J.peel (across f d)) ∧ EqOn f g H.sides := by
  let d' := across f d
  by_cases hs : d ∈ H.sides
  · have hclose := (hr.close_iff_side hv hc hd).mpr hs
    have hclose' := event_close_iff.mp (he.symm.trans (event_close_iff.mpr hclose))
    have hs' := (hr'.close_iff_side hj (mapped_hole_mem hf hc)
      (List.mem_map_of_mem hd)).mp hclose'
    refine ⟨f, isIso_peel_of_agree hr hr' hv hj hf hc hd (fun _ _ => rfl)
      (close_side_map hr hr' hv hj hf hc hd hs hs') ?_ he, fun _ _ => rfl⟩
    rw [sides_peel_of_side hs]
    exact hf.face
  have hclose := fun he => hs ((hr.close_iff_side hv hc hd).mp he)
  have hclose' := fun hh => hclose (event_close_iff.mp (he.trans (event_close_iff.mpr hh)))
  have hs' : d' ∉ J.sides := fun hh => hclose'
    ((hr'.close_iff_side hj (mapped_hole_mem hf hc) (List.mem_map_of_mem hd)).mpr hh)
  let g (a : T₀.Dart) := if a ∈ H.sides then f a else
    if a = d then d' else if a = T₀.face d then U₀.face d' else U₀.face (U₀.face d')
  have hg : EqOn f g H.sides := fun a ha => by simp [g, ha]
  have hi : g d = d' := by simp [g, hs]
  have htri : T₀.leftFace d ≠ T₀.externalFace := by
    intro he
    apply hs
    change T₀.leftFace d ∈ H.faces
    rw [he]
    exact hv.external
  have hne := triangle_darts_ne T₀ htri
  have ha : T₀.face d ∉ H.sides := fun hh => hs (face_mem_sides.mp hh)
  have hb : T₀.face (T₀.face d) ∉ H.sides := fun hh =>
    hs (face_mem_sides.mp (face_mem_sides.mp hh))
  have hga : g (T₀.face d) = U₀.face d' := by simp [g, ha, hne.1]
  have hgb : g (T₀.face (T₀.face d)) = U₀.face (U₀.face d') := by
    simp [g, hb, hne.2.1, hne.2.2]
  refine ⟨g, isIso_peel_of_agree hr hr' hv hj hf hc hd hg hi ?_ he, hg⟩
  intro a ha'
  rw [sides_peel_of_not_side hv hs, Set.mem_union] at ha'
  rcases ha' with ha' | ha'
  · rw [← hg ha', ← hg (face_mem_sides.mpr ha'), hf.face _ ha']
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha'
    rcases ha' with rfl | rfl | rfl
    · rw [hi, hga]
    · rw [hga, hgb]
    · rw [triangle_return T₀ htri, hi, hgb, triangle_return U₀]
      intro hf'
      apply hs'
      change U₀.leftFace d' ∈ J.faces
      rw [hf']
      exact hj.external

/-- The peels at corresponding darts are the same exactly when the events coincide. -/
theorem same_peel_iff_event {T₀ U₀ : Triangulation} (hR : ReachableRegions)
    {H : WithHoles T₀.toRootedMap} {J : WithHoles U₀.toRootedMap}
    (hH : H.Reachable) (hJ : J.Reachable) {f : T₀.Dart → U₀.Dart} (hf : IsIso f H J)
    {c : List T₀.Dart} (hc : c ∈ H.holes) {d : T₀.Dart} (hd : d ∈ c) :
    (H.peel d).Same (J.peel (across f d)) ↔
      event d (after d c) = event (across f d) (after (across f d) (c.map (across f))) := by
  obtain ⟨R, hr⟩ := hR T₀ H hH
  obtain ⟨R', hr'⟩ := hR U₀ J hJ
  have hv := valid_of_reachable hH
  have hj := valid_of_reachable hJ
  exact ⟨event_eq_of_same_peel hr hr' hf hv hc hd, fun he => by
    obtain ⟨g, hg, _⟩ := exists_isIso_peel_of_event hr hr' hv hj hf hc hd he
    exact ⟨g, hg⟩⟩

end PeelingD2
end PlanarMapsGrowthFragmentations
