/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Peeling.FillingExists
public import PlanarMapsGrowthFragmentations.Peeling.RigidityStep

/-!
# Peeling through a filling

Let `t` fill the hole `c` of a state `h`. Peeling `h` at a dart of `c` amounts to peeling the
boundary of `t` at the corresponding dart (`exists_peel_filling`): the events are the same, the new
holes correspond to each other, and so do the triangulations which fill them.
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace PeelingD2

open WithHoles

variable {T : RootedMap} {c : List T.Dart} {t : Triangulation} {G : t.Dart → T.Dart}

/-! ## The filling map as an embedding -/

namespace FillingMap

/-- The contour of the filling follows the cycle. -/
theorem contour_succ (hG : FillingMap c t G) (hs : SimpleCycle c) (k : ℕ) :
    G (contour t.toRootedMap (k + 1)) = c.formPerm (G (contour t.toRootedMap k)) := by
  have hp := t.perimeter_pos
  have hk : k % t.perimeter < c.length := by
    rw [hG.length]
    exact Nat.mod_lt _ hp
  have hk' : (k % t.perimeter + 1) % c.length < c.length := Nat.mod_lt _ (by omega)
  rw [← contour_mod hp k, hG.contour_apply hk, List.formPerm_apply_getElem c hs.nodup _ hk,
    ← hG.contour_apply hk']
  congr 1
  rw [contour_eq_iff hp, hG.length]
  simp [Nat.add_mod]

/-- The filling map sends the external darts to the opposites of the darts of the cycle. -/
theorem external_iff_mem (hG : FillingMap c t G) (hc : Encloses T c) {x : t.Dart} :
    t.leftFace x = t.externalFace ↔ T.edge (G x) ∈ c := by
  constructor
  · intro hx
    obtain ⟨k, rfl⟩ := (external_iff_contour t.perimeter_pos).mp hx
    rw [hG.edge, T.edge_edge]
    exact hG.contour_mem k
  · intro hx
    by_contra hn
    exact hc.edge_notMem (hG.bijOn.mapsTo hn) hx

theorem injective (hG : FillingMap c t G) (hc : Encloses T c) : Function.Injective G := by
  intro x y he
  have hxy : t.leftFace x = t.externalFace ↔ t.leftFace y = t.externalFace := by
    rw [hG.external_iff_mem hc, hG.external_iff_mem hc, he]
  by_cases hx : t.leftFace x = t.externalFace
  · by_cases hx' : t.leftFace (t.edge x) = t.externalFace
    · rcases eq_or_eq_edge_of_external hx hx' y with rfl | rfl
      · rfl
      · rw [hG.edge] at he
        exact (T.edge_ne _ he.symm).elim
    · apply t.edge.injective
      exact hG.bijOn.injOn hx' (inner_edge_of_external hx' (hxy.mp hx))
        (by rw [hG.edge, hG.edge, he])
  · exact hG.bijOn.injOn hx (fun h => hx (hxy.mpr h)) he

theorem range_eq (hG : FillingMap c t G) (hc : Encloses T c) : range G = fillDarts c := by
  ext d
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : t.leftFace x = t.externalFace
    · exact Or.inr ((hG.external_iff_mem hc).mp hx)
    · exact Or.inl (hG.bijOn.mapsTo hx)
  · rintro (hd | hd)
    · obtain ⟨x, -, rfl⟩ := hG.bijOn.surjOn hd
      exact mem_range_self x
    · obtain ⟨k, hk⟩ := hG.mem_iff.mp hd
      exact ⟨t.edge (contour t.toRootedMap k), by rw [hG.edge, hk, T.edge_edge]⟩

theorem vertex (hG : FillingMap c t G) (hc : Encloses T c) (x : t.Dart) :
    G (t.vertex x) = fillNext c (T.edge (G x)) := by
  rw [vertex_eq_face_edge]
  by_cases hx : t.leftFace (t.edge x) = t.externalFace
  · obtain ⟨k, hk⟩ := (external_iff_contour t.perimeter_pos).mp hx
    obtain rfl := t.edge.injective hk
    have h := hG.contour_succ hc.simple (k + t.perimeter - 1)
    have hk' : k + t.perimeter - 1 + 1 = k + t.perimeter :=
      Nat.sub_add_cancel (by have := t.perimeter_pos; omega)
    rw [hk', contour_add_perimeter t.perimeter_pos] at h
    rw [face_edge_contour_eq t.perimeter_pos, hG.edge,
      fillNext_of_mem (by rw [T.edge_edge]; exact hG.contour_mem k), T.edge_edge, h,
      Equiv.symm_apply_apply]
  · have hn : T.edge (T.edge (G x)) ∉ c := by
      rw [← hG.edge]
      exact fun hm => hx ((hG.external_iff_mem hc).mpr hm)
    rw [hG.face _ hx, hG.edge, fillNext_of_notMem hn]

/-- A filling map identifies the filling with a submap of `T`. -/
theorem isSubmap (hG : FillingMap c t G) (hc : Encloses T c) : IsSubmap t.toRootedMap T G :=
  hc.isSubmap_of (hG.injective hc) hG.edge (hG.vertex hc) (hG.range_eq hc)

/-- The vertices of the filling are vertices of `T`. -/
theorem origin_eq_iff (hG : FillingMap c t G) (hc : Encloses T c) {x y : t.Dart} :
    t.origin x = t.origin y ↔ T.origin (G x) = T.origin (G y) :=
  (hG.isSubmap hc).origin_eq_iff

/-- The darts of the face of `T` at the image of an inner dart are the images of the darts of its
face. -/
theorem leftFace_eq (hG : FillingMap c t G) {x : t.Dart} (hx : t.leftFace x ≠ t.externalFace)
    {b : T.Dart} : T.leftFace b = T.leftFace (G x) ↔
      ∃ y, G y = b ∧ t.leftFace y = t.leftFace x := by
  constructor
  · intro h
    refine sameCycle_induction (f := T.face)
      (P := fun b => ∃ y, G y = b ∧ t.leftFace y = t.leftFace x) ?_ ?_ (Quotient.exact h.symm)
      ⟨x, rfl, rfl⟩
    · rintro _ ⟨y, rfl, hy⟩
      exact ⟨t.face y, hG.face y (hy ▸ hx), by rw [leftFace_face, hy]⟩
    · rintro _ ⟨y, rfl, hy⟩
      refine ⟨t.face.symm y, ?_, by rw [leftFace_face_symm, hy]⟩
      rw [Equiv.eq_symm_apply, ← hG.face _ (by rw [leftFace_face_symm, hy]; exact hx),
        Equiv.apply_symm_apply]
  · rintro ⟨y, rfl, hy⟩
    refine (sameCycle_induction (f := t.face)
      (P := fun y => t.leftFace y = t.leftFace x ∧ T.leftFace (G y) = T.leftFace (G x)) ?_ ?_
      (Quotient.exact hy.symm) ⟨rfl, rfl⟩).2
    · rintro z ⟨hz, hz'⟩
      exact ⟨by rw [leftFace_face, hz], by rw [hG.face z (hz ▸ hx), leftFace_face, hz']⟩
    · rintro z ⟨hz, hz'⟩
      have hs : t.leftFace (t.face.symm z) = t.leftFace x := by rw [leftFace_face_symm, hz]
      refine ⟨hs, ?_⟩
      rw [← hz', ← leftFace_face (G (t.face.symm z)), ← hG.face _ (hs ▸ hx),
        Equiv.apply_symm_apply]

/-! ## Fillings inside a filling -/

/-- The inside of a cycle of the filling is mapped to the inside of its image. -/
theorem mem_inside_map_iff (hG : FillingMap c t G) (hc : Encloses T c) {q : List t.Dart}
    (hq : t.externalFace ∉ t.inside q) {d : T.Dart} :
    T.leftFace d ∈ T.inside (q.map G) ↔ ∃ x, G x = d ∧ t.leftFace x ∈ t.inside q := by
  have hinj := hG.injective hc
  have hm (x : t.Dart) : G x ∈ q.map G ↔ x ∈ q := List.mem_map_of_injective hinj
  have hi {x : t.Dart} (hx : t.leftFace x ∈ t.inside q) : t.leftFace x ≠ t.externalFace :=
    fun he => hq (he ▸ hx)
  constructor
  · rintro ⟨a, ha, ha', hr⟩
    obtain ⟨a, haq, rfl⟩ := List.mem_map.mp ha
    rw [← hG.edge, hm] at ha'
    have key : ∀ F, Relation.ReflTransGen (fun F F' => ∃ e, T.leftFace e = F ∧
        T.leftFace (T.edge e) = F' ∧ e ∉ q.map G ∧ T.edge e ∉ q.map G) (T.leftFace (G a)) F →
        ∀ b, T.leftFace b = F → ∃ x, G x = b ∧ t.leftFace x ∈ t.inside q := by
      intro F hF
      induction hF with
      | refl =>
        intro b hb
        have hai := leftFace_mem_inside haq ha'
        obtain ⟨y, hy, hy'⟩ := (hG.leftFace_eq (hi hai)).mp hb
        exact ⟨y, hy, hy' ▸ hai⟩
      | tail _ hs ih =>
        obtain ⟨e, rfl, rfl, he, he'⟩ := hs
        intro b hb
        obtain ⟨x, rfl, hx⟩ := ih e rfl
        rw [← hG.edge, hm] at he'
        rw [hm] at he
        have hx' := leftFace_edge_mem_inside hx he he'
        rw [← hG.edge] at hb
        obtain ⟨y, hy, hy'⟩ := (hG.leftFace_eq (hi hx')).mp hb
        exact ⟨y, hy, hy' ▸ hx'⟩
    exact key _ hr d rfl
  · rintro ⟨x, rfl, a, ha, ha', hr⟩
    have key : ∀ F, Relation.ReflTransGen (fun F F' => ∃ e, t.leftFace e = F ∧
        t.leftFace (t.edge e) = F' ∧ e ∉ q ∧ t.edge e ∉ q) (t.leftFace a) F →
        F ∈ t.inside q ∧ ∀ b, t.leftFace b = F → T.leftFace (G b) ∈ T.inside (q.map G) := by
      intro F hF
      induction hF with
      | refl =>
        have hai := leftFace_mem_inside ha ha'
        refine ⟨hai, fun b hb => ?_⟩
        rw [(hG.leftFace_eq (hi hai)).mpr ⟨b, rfl, hb⟩]
        exact leftFace_mem_inside ((hm a).mpr ha) (by rw [← hG.edge, hm]; exact ha')
      | tail _ hs ih =>
        obtain ⟨e, rfl, rfl, he, he'⟩ := hs
        have hx' := leftFace_edge_mem_inside ih.1 he he'
        refine ⟨hx', fun b hb => ?_⟩
        rw [(hG.leftFace_eq (hi hx')).mpr ⟨b, rfl, hb⟩, hG.edge]
        exact leftFace_edge_mem_inside (ih.2 e rfl) (by rwa [hm]) (by rwa [← hG.edge, hm])
    exact (key _ hr).2 x rfl

/-- **A triangulation fills a cycle of the filling if and only if it fills its image in `T`.** -/
theorem isFilling_map_iff (hG : FillingMap c t G) (hc : Encloses T c) {q : List t.Dart}
    (hq : t.externalFace ∉ t.inside q) (s : Triangulation) :
    T.IsFilling (q.map G) s ↔ t.IsFilling q s := by
  have hinj := hG.injective hc
  have hi {x : t.Dart} (hx : t.leftFace x ∈ t.inside q) : t.leftFace x ≠ t.externalFace :=
    fun he => hq (he ▸ hx)
  constructor
  · intro h
    obtain ⟨D, hD⟩ := isFilling_iff.mp h
    have hrange (y : s.Dart) : ∃ x, G x = D y := by
      by_cases hy : s.leftFace y = s.externalFace
      · obtain ⟨k, rfl⟩ := (external_iff_contour s.perimeter_pos).mp hy
        obtain ⟨x, -, hx⟩ := List.mem_map.mp (hD.contour_mem k)
        exact ⟨t.edge x, by rw [hG.edge, hx, hD.edge]⟩
      · obtain ⟨x, hx, -⟩ := (hG.mem_inside_map_iff hc hq).mp (hD.bijOn.mapsTo hy)
        exact ⟨x, hx⟩
    choose γ hγ using hrange
    have hmem {y : s.Dart} : t.leftFace (γ y) ∈ t.inside q ↔
        T.leftFace (D y) ∈ T.inside (q.map G) := by
      rw [hG.mem_inside_map_iff hc hq]
      exact ⟨fun h => ⟨_, hγ y, h⟩, fun ⟨x, hx, hx'⟩ => hinj (hx.trans (hγ y).symm) ▸ hx'⟩
    refine FillingMap.isFilling (G := γ) ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · apply List.map_injective_iff.mpr hinj
      rw [List.map_map, ← hD.boundary]
      exact List.map_congr_left fun y _ => hγ y
    · exact fun y hy => hmem.mpr (hD.bijOn.mapsTo hy)
    · intro y hy y' hy' he
      exact hD.bijOn.injOn hy hy' (by rw [← hγ y, ← hγ y', he])
    · intro x hx
      obtain ⟨y, hy, he⟩ := hD.bijOn.surjOn
        (show G x ∈ {d | T.leftFace d ∈ T.inside (q.map G)} from
          (hG.mem_inside_map_iff hc hq).mpr ⟨x, rfl, hx⟩)
      exact ⟨y, hy, hinj ((hγ y).trans he)⟩
    · intro y hy
      apply hinj
      rw [hγ, hG.face _ (hi (hmem.mpr (hD.bijOn.mapsTo hy))), hγ, hD.face y hy]
    · intro y
      apply hinj
      rw [hγ, hG.edge, hγ, hD.edge]
  · intro h
    obtain ⟨D, hD⟩ := isFilling_iff.mp h
    refine FillingMap.isFilling (G := G ∘ D) ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [← hD.boundary, List.map_map]
    · exact fun y hy => (hG.mem_inside_map_iff hc hq).mpr ⟨_, rfl, hD.bijOn.mapsTo hy⟩
    · exact fun y hy y' hy' he => hD.bijOn.injOn hy hy' (hinj he)
    · intro d hd
      obtain ⟨x, rfl, hx⟩ := (hG.mem_inside_map_iff hc hq).mp hd
      obtain ⟨y, hy, rfl⟩ := hD.bijOn.surjOn hx
      exact ⟨y, hy, rfl⟩
    · intro y hy
      rw [Function.comp_apply, hD.face y hy, hG.face _ (hi (hD.bijOn.mapsTo hy))]
      rfl
    · intro y
      rw [Function.comp_apply, hD.edge, hG.edge]
      rfl

end FillingMap

/-! ## One step of peeling -/

private theorem idxOf_map_of_injective {α β : Type*} {g : α → β} (hg : Function.Injective g)
    (d : α) (l : List α) : (l.map g).idxOf (g d) = l.idxOf d := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a = d
    · subst a
      simp
    · rw [List.map_cons, List.idxOf_cons_ne _ (fun he => h (hg he)), List.idxOf_cons_ne _ h, ih]

theorem after_map_of_injective {U : RootedMap} {g : U.Dart → T.Dart} (hg : Function.Injective g)
    (d : U.Dart) (l : List U.Dart) : after (g d) (l.map g) = (after d l).map g := by
  unfold after
  rw [idxOf_map_of_injective hg, ← List.map_rotate, ← List.map_tail]

/-- An embedding which preserves the peeled face and the equalities of origins preserves the event
and the new holes. -/
theorem peelHole_map_of_injective {U : RootedMap} {g : U.Dart → T.Dart}
    (hg : Function.Injective g) (he : ∀ d, g (U.edge d) = T.edge (g d))
    (ho : ∀ x y, U.origin x = U.origin y ↔ T.origin (g x) = T.origin (g y)) {d : U.Dart}
    {l : List U.Dart} (hf : l ≠ [U.edge d] → g (U.face d) = T.face (g d) ∧
      g (U.face (U.face d)) = T.face (T.face (g d))) :
    event (g d) (l.map g) = event d l ∧
      peelHole (g d) (l.map g) = (peelHole d l).map (List.map g) := by
  have hclose : l.map g = [T.edge (g d)] ↔ l = [U.edge d] := by
    rw [← he, ← List.map_singleton, (List.map_injective_iff.mpr hg).eq_iff]
  by_cases hl : l = [U.edge d]
  · have hl' := hclose.mpr hl
    unfold event peelHole
    simp only [ite_eq_left hl, ite_eq_left hl', List.map_nil, and_self]
  · have hl' := fun h => hl (hclose.mp h)
    obtain ⟨hf₁, hf₂⟩ := hf hl
    have hex : (∃ e ∈ g d :: l.map g, T.origin e = T.origin (T.face (T.face (g d)))) ↔
        ∃ e ∈ d :: l, U.origin e = U.origin (U.face (U.face d)) := by
      rw [← List.map_cons, ← hf₂]
      constructor
      · rintro ⟨_, hm, h⟩
        obtain ⟨e, hm', rfl⟩ := List.mem_map.mp hm
        exact ⟨e, hm', (ho _ _).mpr h⟩
      · rintro ⟨e, hm, h⟩
        exact ⟨g e, List.mem_map_of_mem hm, (ho _ _).mp h⟩
    have hp : (fun x => decide (T.origin x ≠ T.origin (T.face (T.face (g d))))) ∘ g =
        fun x => decide (U.origin x ≠ U.origin (U.face (U.face d))) := by
      funext x
      rw [Function.comp_apply, ← hf₂]
      exact decide_eq_decide.mpr (ho _ _).symm.not
    unfold event peelHole
    simp only [ite_eq_right hl, ite_eq_right hl', hex, List.takeWhile_map, List.dropWhile_map, hp,
      List.length_map]
    refine ⟨trivial, ?_⟩
    split <;> simp only [List.map_cons, List.map_nil, he, hf₁, hf₂]

private theorem holes_peel (h : WithHoles T) (d : T.Dart) :
    (h.peel d).holes = h.holes.flatMap fun c => if d ∈ c then peelHole d (after d c) else [c] :=
  rfl

/-- The holes of the boundary of `t` after one step. -/
theorem holes_peel_start {e : t.Dart} (he : e ∈ t.boundary) :
    ((start t.toRootedMap).peel e).holes = peelHole e (after e t.boundary) := by
  rw [holes_peel, show (start t.toRootedMap).holes = [t.boundary] from rfl, List.flatMap_cons,
    ite_eq_left he, List.flatMap_nil, List.append_nil]

/-- **The events and the new holes of `T` and of the filling correspond to each other.** -/
theorem FillingMap.peelHole_eq (hG : FillingMap c t G) (hc : Encloses T c) {e : t.Dart}
    (he : e ∈ t.boundary) :
    event (G e) (after (G e) c) = event e (after e t.boundary) ∧
      peelHole (G e) (after (G e) c) = (peelHole e (after e t.boundary)).map (List.map G) := by
  have hinj := hG.injective hc
  have ha : after (G e) c = (after e t.boundary).map G := by
    rw [← after_map_of_injective hinj, hG.boundary]
  rw [ha]
  apply peelHole_map_of_injective hinj hG.edge (fun x y => hG.origin_eq_iff hc)
  intro hl
  have hei : t.leftFace e ≠ t.externalFace := by
    intro hx
    apply hl
    apply (simpleCycle_boundary t).after_eq_opposite he
    rw [boundary_mem t.perimeter_pos, t.edge_edge]
    exact hx
  have hf := hG.face e hei
  exact ⟨hf, by rw [hG.face _ (by rwa [leftFace_face]), hf]⟩

/-- **Peeling through a filling.** Let `t` fill the hole `c` of a reachable state `h`, whose other
holes are `p` and `q`. There is an embedding `G` of the darts of `t` in those of `T` which sends the
boundary of `t` to `c`, in order. Peeling `h` at the image of a boundary dart `e` gives the same
event as peeling `t` at `e`, the new holes are the images of those of `t`, in the same order, with
the same fillings, and the other holes are unchanged. -/
theorem exists_peel_filling (hR : ReachableRegions) {T t : Triangulation}
    {h : WithHoles T.toRootedMap} (hh : h.Reachable) {p q : List (List T.Dart)} {c : List T.Dart}
    (hc : h.holes = p ++ c :: q) (ht : T.IsFilling c t) :
    ∃ G : t.Dart → T.Dart, FillingMap c t G ∧ Function.Injective G ∧ ∀ e ∈ t.boundary,
      event (G e) (after (G e) c) = event e (after e t.boundary) ∧
      (h.peel (G e)).holes =
        p ++ ((start t.toRootedMap).peel e).holes.map (List.map G) ++ q ∧
      ∀ b ∈ ((start t.toRootedMap).peel e).holes, ∀ s : Triangulation,
        T.IsFilling (b.map G) s ↔ t.IsFilling b s := by
  obtain ⟨R, hr⟩ := hR T h hh
  have hcm : c ∈ h.holes := hc ▸ List.mem_append_right _ List.mem_cons_self
  have hE := hr.encloses (valid_of_reachable hh).external hcm
  obtain ⟨G, hG⟩ := isFilling_iff.mp ht
  refine ⟨G, hG, hG.injective hE, fun e he => ?_⟩
  have hst : ((start t.toRootedMap).peel e).Reachable :=
    .peel _ _ .start ⟨_, List.mem_singleton_self _, he⟩
  obtain ⟨R', hr'⟩ := hR t _ hst
  have hd : G e ∈ c := hG.boundary ▸ List.mem_map_of_mem he
  obtain ⟨h₁, h₂⟩ := hG.peelHole_eq hE he
  refine ⟨h₁, ?_, fun b hb s => ?_⟩
  · rw [peel_holes_append hr hc hd, h₂, holes_peel_start he]
  · exact hG.isFilling_map_iff hE (hr'.encloses (valid_of_reachable hst).external hb).external s

end PeelingD2
end PlanarMapsGrowthFragmentations
