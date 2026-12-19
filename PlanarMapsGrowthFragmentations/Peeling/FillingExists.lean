/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.GroupTheory.Perm.List
public import PlanarMapsGrowthFragmentations.Peeling.FillingSubmap

/-!
# Existence of the filling of a hole

The darts of the filling of an enclosing cycle `c` are those with their left face inside `c` and the
opposites of the darts of `c`. The faces are kept, and the opposites of the darts of `c` form the
external face. This map `fillMap` is a submap of `T`, hence it is planar if `T` is finite.
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace PeelingD2

open WithHoles

variable {T : RootedMap} {c : List T.Dart}

/-! ## The successor on a simple cycle -/

private theorem walk_nil_eq {x y : T.Vertex} (hw : Walk x [] y) : x = y := by
  cases hw
  rfl

/-- The next dart of a simple cycle starts at the end of the current one. -/
theorem SimpleCycle.origin_formPerm (hs : SimpleCycle c) {d : T.Dart} (hd : d ∈ c) :
    T.origin (c.formPerm d) = T.target d := by
  have hw := hs.walk_after hd
  have hn := (hs.rotate_at hd).nodup
  rw [← List.formPerm_rotate c hs.nodup (c.idxOf d), ← cons_after hd]
  cases hl : after d c with
  | nil =>
    rw [hl] at hw
    rw [List.formPerm_singleton]
    exact (walk_nil_eq hw).symm
  | cons b l =>
    rw [hl] at hw hn
    rw [List.formPerm_apply_head d b l hn]
    exact (walk_cons_parts hw).1.symm

theorem formPerm_symm_mem {d : T.Dart} (hd : d ∈ c) : c.formPerm.symm d ∈ c :=
  List.mem_of_formPerm_apply_mem (by rwa [Equiv.apply_symm_apply])

private theorem formPerm_getElem (hs : SimpleCycle c) {k : ℕ} (hk : k + 1 < c.length) :
    c.formPerm c[k] = c[k + 1] := by
  rw [List.formPerm_apply_getElem c hs.nodup k (by omega)]
  simp only [Nat.mod_eq_of_lt hk]

theorem leftFace_face_symm (d : T.Dart) : T.leftFace (T.face.symm d) = T.leftFace d := by
  simpa only [Equiv.apply_symm_apply] using (leftFace_face (T.face.symm d)).symm

/-! ## The darts and the rotations -/

/-- The darts of the filling of `c`. -/
def fillDarts (c : List T.Dart) : Set T.Dart := {d | T.leftFace d ∈ T.inside c ∨ T.edge d ∈ c}

namespace Encloses

theorem edge_mem_fillDarts (hc : Encloses T c) {d : T.Dart} (hd : d ∈ fillDarts c) :
    T.edge d ∈ fillDarts c := by
  rcases hd with hd | hd
  · rcases hc.edge_inside_or_mem hd with h | h
    · exact Or.inl h
    · exact Or.inr (by rwa [T.edge_edge])
  · by_cases h : T.edge (T.edge d) ∈ c
    · exact Or.inr h
    · exact Or.inl (leftFace_mem_inside hd h)

theorem mem_fillDarts (hc : Encloses T c) {d : T.Dart} (hd : d ∈ c) : d ∈ fillDarts c := by
  have h : T.edge d ∈ fillDarts c := Or.inr (by rwa [T.edge_edge])
  simpa only [T.edge_edge] using hc.edge_mem_fillDarts h

end Encloses

/-- The next dart of the filling around its left face. -/
noncomputable def fillNext (c : List T.Dart) (d : T.Dart) : T.Dart :=
  if T.edge d ∈ c then T.edge (c.formPerm.symm (T.edge d)) else T.face d

/-- The previous dart of the filling around its left face. -/
noncomputable def fillPrev (c : List T.Dart) (d : T.Dart) : T.Dart :=
  if T.edge d ∈ c then T.edge (c.formPerm (T.edge d)) else T.face.symm d

theorem fillNext_of_mem {d : T.Dart} (hd : T.edge d ∈ c) :
    fillNext c d = T.edge (c.formPerm.symm (T.edge d)) := ite_eq_left hd

theorem fillNext_of_notMem {d : T.Dart} (hd : T.edge d ∉ c) : fillNext c d = T.face d :=
  ite_eq_right hd

theorem fillPrev_of_mem {d : T.Dart} (hd : T.edge d ∈ c) :
    fillPrev c d = T.edge (c.formPerm (T.edge d)) := ite_eq_left hd

theorem fillPrev_of_notMem {d : T.Dart} (hd : T.edge d ∉ c) : fillPrev c d = T.face.symm d :=
  ite_eq_right hd

namespace Encloses

private theorem inside_of_notMem {d : T.Dart} (hd : d ∈ fillDarts c) (he : T.edge d ∉ c) :
    T.leftFace d ∈ T.inside c := hd.resolve_right he

theorem fillNext_mem {d : T.Dart} (hd : d ∈ fillDarts c) : fillNext c d ∈ fillDarts c := by
  by_cases he : T.edge d ∈ c
  · rw [fillNext_of_mem he]
    exact Or.inr (by rw [T.edge_edge]; exact formPerm_symm_mem he)
  · rw [fillNext_of_notMem he]
    exact Or.inl (by rw [leftFace_face]; exact inside_of_notMem hd he)

theorem fillPrev_mem {d : T.Dart} (hd : d ∈ fillDarts c) : fillPrev c d ∈ fillDarts c := by
  by_cases he : T.edge d ∈ c
  · rw [fillPrev_of_mem he]
    exact Or.inr (by rw [T.edge_edge]; exact List.formPerm_apply_mem_of_mem he)
  · rw [fillPrev_of_notMem he]
    exact Or.inl (by rw [leftFace_face_symm]; exact inside_of_notMem hd he)

theorem fillPrev_fillNext (hc : Encloses T c) {d : T.Dart} (hd : d ∈ fillDarts c) :
    fillPrev c (fillNext c d) = d := by
  by_cases he : T.edge d ∈ c
  · have h : T.edge (T.edge (c.formPerm.symm (T.edge d))) ∈ c := by
      rw [T.edge_edge]
      exact formPerm_symm_mem he
    rw [fillNext_of_mem he, fillPrev_of_mem h, T.edge_edge, Equiv.apply_symm_apply, T.edge_edge]
  · have h : T.edge (T.face d) ∉ c := hc.edge_notMem (by
      rw [leftFace_face]
      exact inside_of_notMem hd he)
    rw [fillNext_of_notMem he, fillPrev_of_notMem h, Equiv.symm_apply_apply]

theorem fillNext_fillPrev (hc : Encloses T c) {d : T.Dart} (hd : d ∈ fillDarts c) :
    fillNext c (fillPrev c d) = d := by
  by_cases he : T.edge d ∈ c
  · have h : T.edge (T.edge (c.formPerm (T.edge d))) ∈ c := by
      rw [T.edge_edge]
      exact List.formPerm_apply_mem_of_mem he
    rw [fillPrev_of_mem he, fillNext_of_mem h, T.edge_edge, Equiv.symm_apply_apply, T.edge_edge]
  · have h : T.edge (T.face.symm d) ∉ c := hc.edge_notMem (by
      rw [leftFace_face_symm]
      exact inside_of_notMem hd he)
    rw [fillPrev_of_notMem he, fillNext_of_notMem h, Equiv.apply_symm_apply]

/-- The reversal of the darts of the filling. -/
def fillEdge (hc : Encloses T c) : Equiv.Perm (fillDarts c) where
  toFun x := ⟨T.edge x, hc.edge_mem_fillDarts x.2⟩
  invFun x := ⟨T.edge x, hc.edge_mem_fillDarts x.2⟩
  left_inv x := Subtype.ext (T.edge_edge x)
  right_inv x := Subtype.ext (T.edge_edge x)

/-- The rotation around the faces of the filling. -/
noncomputable def fillFace (hc : Encloses T c) : Equiv.Perm (fillDarts c) where
  toFun x := ⟨fillNext c x, fillNext_mem x.2⟩
  invFun x := ⟨fillPrev c x, fillPrev_mem x.2⟩
  left_inv x := Subtype.ext (hc.fillPrev_fillNext x.2)
  right_inv x := Subtype.ext (hc.fillNext_fillPrev x.2)

/-- The rotation around the vertices of the filling. -/
noncomputable def fillVertex (hc : Encloses T c) : Equiv.Perm (fillDarts c) :=
  hc.fillEdge.trans hc.fillFace

/-- The rotation of the filling keeps the origins of the darts of `T`. -/
theorem origin_fillNext_edge (hc : Encloses T c) (d : T.Dart) :
    T.origin (fillNext c (T.edge d)) = T.origin d := by
  by_cases hd : d ∈ c
  · rw [fillNext_of_mem (by rwa [T.edge_edge]), T.edge_edge]
    change T.target (c.formPerm.symm d) = _
    rw [← hc.simple.origin_formPerm (formPerm_symm_mem hd), Equiv.apply_symm_apply]
  · rw [fillNext_of_notMem (by rwa [T.edge_edge]), ← vertex_eq_face_edge]
    exact origin_vertex_step d

theorem fill_connected (hc : Encloses T c) (d : fillDarts c) :
    ∃ g ∈ Subgroup.closure {hc.fillEdge, hc.fillVertex},
      g ⟨c.head hc.simple.nonempty, hc.mem_fillDarts (List.head_mem _)⟩ = d := by
  let r : fillDarts c := ⟨c.head hc.simple.nonempty, hc.mem_fillDarts (List.head_mem _)⟩
  let E := hc.fillEdge
  let V := hc.fillVertex
  let G := Subgroup.closure {E, V}
  have hE : E ∈ G := Subgroup.subset_closure (by simp)
  have hV : V ∈ G := Subgroup.subset_closure (by simp)
  let P (z : T.Dart) : Prop := ∃ hz : z ∈ fillDarts c, ∃ g ∈ G, g r = ⟨z, hz⟩
  have pE (z : T.Dart) (hz : P z) : P (T.edge z) := by
    obtain ⟨hz, g, hg, he⟩ := hz
    refine ⟨hc.edge_mem_fillDarts hz, E * g, G.mul_mem hE hg, ?_⟩
    rw [Equiv.Perm.mul_apply, he]
    rfl
  have pN (z : T.Dart) (hz : P z) : P (fillNext c z) := by
    obtain ⟨hz, g, hg, he⟩ := pE z hz
    refine ⟨fillNext_mem (by simpa only [T.edge_edge] using hc.edge_mem_fillDarts hz),
      V * g, G.mul_mem hV hg, ?_⟩
    rw [Equiv.Perm.mul_apply, he]
    exact Subtype.ext (congrArg (fillNext c) (T.edge_edge z))
  have pB (z : T.Dart) (hz : P z) : P (fillPrev c z) := by
    obtain ⟨hz, g, hg, he⟩ := hz
    have hV' : V⁻¹ * g ∈ G := G.mul_mem (G.inv_mem hV) hg
    have h : P (T.edge (fillPrev c z)) := by
      refine ⟨hc.edge_mem_fillDarts (fillPrev_mem hz), V⁻¹ * g, hV', ?_⟩
      rw [Equiv.Perm.mul_apply, he]
      rfl
    simpa only [T.edge_edge] using pE _ h
  have pc (k : ℕ) (hk : k < c.length) : P c[k] := by
    induction k with
    | zero => exact ⟨hc.mem_fillDarts (List.getElem_mem hk), 1, G.one_mem,
        Subtype.ext (List.head_eq_getElem _)⟩
    | succ k ih =>
      have h := pE _ (pB _ (pE _ (ih (by omega))))
      rwa [fillPrev_of_mem (by rw [T.edge_edge]; exact List.getElem_mem _), T.edge_edge,
        T.edge_edge, formPerm_getElem hc.simple hk] at h
  have pc' (z : T.Dart) (hz : z ∈ c) : P z := by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
    exact pc k hk
  have pf (a b : T.Dart) (ha : T.leftFace a ∈ T.inside c) (hp : P a)
      (hab : T.leftFace a = T.leftFace b) : P b := by
    refine (sameCycle_induction (f := T.face)
      (P := fun z => T.leftFace z ∈ T.inside c ∧ P z) ?_ ?_ (Quotient.exact hab) ⟨ha, hp⟩).2
    · rintro z ⟨hz, hp⟩
      refine ⟨by rwa [leftFace_face], ?_⟩
      rw [← fillNext_of_notMem (hc.edge_notMem hz)]
      exact pN z hp
    · rintro z ⟨hz, hp⟩
      refine ⟨by rwa [leftFace_face_symm], ?_⟩
      rw [← fillPrev_of_notMem (hc.edge_notMem hz)]
      exact pB z hp
  have pi (F : T.Face) (hF : F ∈ T.inside c) : ∀ b, T.leftFace b = F → P b := by
    obtain ⟨a, ha, ha', hr⟩ := hF
    induction hr with
    | refl => exact fun b hb => pf a b (leftFace_mem_inside ha ha') (pc' a ha) hb.symm
    | tail hr hs ih =>
      obtain ⟨e, rfl, rfl, he, he'⟩ := hs
      intro b hb
      have hi : T.leftFace e ∈ T.inside c := ⟨a, ha, ha', hr⟩
      exact pf _ b (leftFace_edge_mem_inside hi he he') (pE e (ih e rfl)) hb.symm
  have hd : P d := by
    rcases d.2 with hd | hd
    · exact pi _ hd d rfl
    · simpa only [T.edge_edge] using pE _ (pc' _ hd)
  obtain ⟨_, g, hg, he⟩ := hd
  exact ⟨g, hg, he⟩

theorem fill_locallyFinite (hc : Encloses T c) (d : fillDarts c) :
    {e | hc.fillVertex.SameCycle d e}.Finite := by
  apply ((T.locallyFinite d).preimage Subtype.val_injective.injOn).subset
  intro e he
  have h : T.origin (e : T.Dart) = T.origin (d : T.Dart) := by
    refine sameCycle_induction (P := fun z : fillDarts c => T.origin (z : T.Dart) = T.origin d)
      ?_ ?_ he rfl
    · exact fun z hz => (hc.origin_fillNext_edge z).trans hz
    · intro z hz
      have hh := hc.origin_fillNext_edge (hc.fillVertex.symm z)
      have hv : fillNext c (T.edge (hc.fillVertex.symm z)) = z :=
        congrArg Subtype.val (hc.fillVertex.apply_symm_apply z)
      rw [hv] at hh
      exact hh.symm.trans hz
  exact Quotient.exact h.symm

/-- The map which fills the cycle `c`. -/
noncomputable def fillMap (hc : Encloses T c) : RootedMap where
  Dart := fillDarts c
  edge := hc.fillEdge
  vertex := hc.fillVertex
  root := ⟨c.head hc.simple.nonempty, hc.mem_fillDarts (List.head_mem _)⟩
  edge_edge x := Subtype.ext (T.edge_edge x)
  edge_ne x h := T.edge_ne x (congrArg Subtype.val h)
  connected := hc.fill_connected
  locallyFinite := hc.fill_locallyFinite

/-- The darts of the filling are darts of `T`. -/
def incl (hc : Encloses T c) (x : hc.fillMap.Dart) : T.Dart :=
  Subtype.val (p := (· ∈ fillDarts c)) x

theorem incl_injective (hc : Encloses T c) : Function.Injective hc.incl :=
  Subtype.val_injective

theorem incl_mem (hc : Encloses T c) (x : hc.fillMap.Dart) : hc.incl x ∈ fillDarts c :=
  Subtype.prop (p := (· ∈ fillDarts c)) x

theorem exists_incl (hc : Encloses T c) {d : T.Dart} (hd : d ∈ fillDarts c) :
    ∃ x, hc.incl x = d := ⟨⟨d, hd⟩, rfl⟩

theorem incl_edge (hc : Encloses T c) (x : hc.fillMap.Dart) :
    hc.incl (hc.fillMap.edge x) = T.edge (hc.incl x) := rfl

theorem incl_vertex (hc : Encloses T c) (x : hc.fillMap.Dart) :
    hc.incl (hc.fillMap.vertex x) = fillNext c (T.edge (hc.incl x)) := rfl

theorem incl_face (hc : Encloses T c) (x : hc.fillMap.Dart) :
    hc.incl (hc.fillMap.face x) = fillNext c (hc.incl x) := by
  change fillNext c (T.edge (T.edge (hc.incl x))) = _
  rw [T.edge_edge]

theorem incl_face_symm (hc : Encloses T c) (x : hc.fillMap.Dart) :
    hc.incl (hc.fillMap.face.symm x) = fillPrev c (hc.incl x) := by
  rw [← hc.fillPrev_fillNext (hc.incl_mem (hc.fillMap.face.symm x)), ← hc.incl_face,
    Equiv.apply_symm_apply]

theorem incl_root (hc : Encloses T c) :
    hc.incl hc.fillMap.root = c[0]'(List.length_pos_iff.mpr hc.simple.nonempty) :=
  List.head_eq_getElem _

/-- The contour of the filling is the cycle `c`. -/
theorem incl_contour (hc : Encloses T c) {k : ℕ} (hk : k < c.length) :
    hc.incl (contour hc.fillMap k) = c[k] := by
  induction k with
  | zero => exact hc.incl_root
  | succ k ih =>
    obtain ⟨y, hy⟩ := hc.exists_incl (hc.mem_fillDarts (List.getElem_mem hk))
    have h : contour hc.fillMap (k + 1) = y := by
      rw [contour, Function.iterate_succ_apply']
      refine (Equiv.symm_apply_eq _).mpr (hc.incl_injective ?_)
      have hm : T.edge (T.edge c[k + 1]) ∈ c := by
        rw [T.edge_edge]
        exact List.getElem_mem hk
      rw [hc.incl_edge, hc.incl_vertex, hy, fillNext_of_mem hm, T.edge_edge,
        ← formPerm_getElem hc.simple hk, Equiv.symm_apply_apply]
      exact congrArg T.edge (ih (by omega))
    rw [h, hy]

/-- The external face of the filling consists of the opposites of the darts of `c`. -/
theorem external_iff (hc : Encloses T c) (x : hc.fillMap.Dart) :
    hc.fillMap.leftFace x = hc.fillMap.externalFace ↔ T.edge (hc.incl x) ∈ c := by
  constructor
  · intro h
    refine sameCycle_induction (f := hc.fillMap.face) (P := fun z => T.edge (hc.incl z) ∈ c)
      ?_ ?_ (Quotient.exact h.symm) ?_
    · intro z hz
      rw [hc.incl_face, fillNext_of_mem hz, T.edge_edge]
      exact formPerm_symm_mem hz
    · intro z hz
      rw [hc.incl_face_symm, fillPrev_of_mem hz, T.edge_edge]
      exact List.formPerm_apply_mem_of_mem hz
    · rw [hc.incl_edge, T.edge_edge, hc.incl_root]
      exact List.getElem_mem _
  · intro h
    obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp h
    have hx : x = hc.fillMap.edge (contour hc.fillMap k) := by
      apply hc.incl_injective
      rw [hc.incl_edge, hc.incl_contour hk, he, T.edge_edge]
    rw [hx]
    clear hx he h x
    induction k with
    | zero => rfl
    | succ k ih => rw [← leftFace_face, face_edge_contour, ih (by omega)]

theorem inner_iff (hc : Encloses T c) (x : hc.fillMap.Dart) :
    hc.fillMap.leftFace x ≠ hc.fillMap.externalFace ↔ T.leftFace (hc.incl x) ∈ T.inside c := by
  rw [ne_eq, hc.external_iff]
  exact ⟨(hc.incl_mem x).resolve_right, hc.edge_notMem⟩

/-- The inner faces of the filling are the faces of `T` inside `c`. -/
theorem leftFace_eq_iff (hc : Encloses T c) {x y : hc.fillMap.Dart}
    (hx : T.leftFace (hc.incl x) ∈ T.inside c) :
    hc.fillMap.leftFace y = hc.fillMap.leftFace x ↔
      T.leftFace (hc.incl y) = T.leftFace (hc.incl x) := by
  constructor
  · intro h
    refine sameCycle_induction (f := hc.fillMap.face)
      (P := fun z => T.leftFace (hc.incl z) = T.leftFace (hc.incl x)) ?_ ?_
      (Quotient.exact h.symm) rfl
    · intro z hz
      rw [hc.incl_face, fillNext_of_notMem (hc.edge_notMem (hz ▸ hx)), leftFace_face, hz]
    · intro z hz
      rw [hc.incl_face_symm, fillPrev_of_notMem (hc.edge_notMem (hz ▸ hx)), leftFace_face_symm, hz]
  · intro h
    have key : ∃ z, hc.incl z = hc.incl y ∧ hc.fillMap.leftFace z = hc.fillMap.leftFace x := by
      refine (sameCycle_induction (f := T.face) (P := fun b => T.leftFace b = T.leftFace (hc.incl x)
        ∧ ∃ z, hc.incl z = b ∧ hc.fillMap.leftFace z = hc.fillMap.leftFace x) ?_ ?_
        (Quotient.exact h.symm) ⟨rfl, x, rfl, rfl⟩).2
      · rintro _ ⟨hb, z, rfl, hz⟩
        refine ⟨by rw [leftFace_face, hb], hc.fillMap.face z, ?_, by rw [leftFace_face, hz]⟩
        rw [hc.incl_face, fillNext_of_notMem (hc.edge_notMem (hb ▸ hx))]
      · rintro _ ⟨hb, z, rfl, hz⟩
        refine ⟨by rw [leftFace_face_symm, hb], hc.fillMap.face.symm z, ?_,
          by rw [leftFace_face_symm, hz]⟩
        rw [hc.incl_face_symm, fillPrev_of_notMem (hc.edge_notMem (hb ▸ hx))]
    obtain ⟨z, hz, he⟩ := key
    rwa [hc.incl_injective hz] at he

theorem perimeter_fillMap (hc : Encloses T c) : hc.fillMap.perimeter = c.length := by
  have hi : Function.Injective fun x => T.edge (hc.incl x) :=
    T.edge.injective.comp hc.incl_injective
  have hs : (fun x => T.edge (hc.incl x)) ''
      {x | hc.fillMap.leftFace x = hc.fillMap.externalFace} = (c.toFinset : Set T.Dart) := by
    ext d
    rw [List.coe_toFinset]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hc.external_iff x).mp hx
    · intro hd
      obtain ⟨x, hx⟩ := hc.exists_incl (hc.edge_mem_fillDarts (hc.mem_fillDarts hd))
      have he : T.edge (hc.incl x) = d := by rw [hx, T.edge_edge]
      exact ⟨x, (hc.external_iff x).mpr (by rw [he]; exact hd), he⟩
  rw [RootedMap.perimeter, ← Set.ncard_image_of_injective _ hi, hs, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup hc.simple.nodup]

/-- A map with the darts and the rotations of the filling is a submap of `T`: the rotation of the
filling is the first return of the rotation of `T`. -/
theorem isSubmap_of (hc : Encloses T c) {U : RootedMap} {i : U.Dart → T.Dart}
    (hi : Function.Injective i) (he : ∀ d, i (U.edge d) = T.edge (i d))
    (hv : ∀ d, i (U.vertex d) = fillNext c (T.edge (i d))) (hrange : range i = fillDarts c) :
    IsSubmap U T i := by
  refine ⟨hi, he, fun x => ?_⟩
  have hr (d : T.Dart) : d ∈ range i ↔ d ∈ fillDarts c := by rw [hrange]
  by_cases hx : i x ∈ c
  · have ho : T.origin (T.vertex (i x)) = T.origin (i (U.vertex x)) := by
      rw [origin_vertex_step, hv, hc.origin_fillNext_edge]
    have hs : T.vertex.IsCycleOn {z | T.vertex.SameCycle (T.vertex (i x)) z} :=
      ⟨T.vertex.bijOn (fun a => Equiv.Perm.sameCycle_apply_right),
        fun a ha b hb => ha.symm.trans hb⟩
    obtain ⟨n, hn⟩ := hs.exists_pow_eq' (T.locallyFinite _) (Equiv.Perm.SameCycle.refl _ _)
      (Quotient.exact ho)
    have hex : ∃ k, 0 < k ∧ T.vertex^[k] (i x) ∈ fillDarts c := by
      refine ⟨n + 1, Nat.succ_pos _, ?_⟩
      rw [Function.iterate_succ_apply, ← Equiv.Perm.coe_pow, hn]
      exact (hr _).mp (mem_range_self _)
    refine ⟨Nat.find hex, (Nat.find_spec hex).1, ?_, fun j hj hjk hm => ?_⟩
    swap
    · exact Nat.find_min hex hjk ⟨hj, (hr _).mp hm⟩
    obtain ⟨hk, hm⟩ := Nat.find_spec hex
    have hmin := fun j => Nat.find_min hex (m := j)
    generalize Nat.find hex = k at hk hm hmin
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    let z := T.vertex^[k] (i x)
    have hz : T.vertex^[k + 1] (i x) = T.vertex z := Function.iterate_succ_apply' _ _ _
    have hl : T.leftFace (T.vertex z) = T.leftFace (T.edge z) := by
      rw [vertex_eq_face_edge, leftFace_face]
    change T.vertex^[k + 1] (i x) ∈ fillDarts c at hm
    change T.vertex^[k + 1] (i x) = _
    rw [hz] at hm ⊢
    have hout : T.leftFace (T.vertex z) ∉ T.inside c := by
      rw [hl]
      intro hi
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact hc.edge_notMem hi (by rw [T.edge_edge]; exact hx)
      · refine hmin k (Nat.lt_succ_self k) ⟨hk, ?_⟩
        simpa only [T.edge_edge] using hc.edge_mem_fillDarts (Or.inl hi : T.edge z ∈ fillDarts c)
    have hzc := hm.resolve_left hout
    have hoz : T.origin z = T.origin (i x) := by
      refine Quotient.sound (Equiv.Perm.SameCycle.symm ⟨k, ?_⟩)
      rw [zpow_natCast, Equiv.Perm.coe_pow]
    have hf : c.formPerm (T.edge (T.vertex z)) = i x := by
      apply hc.simple.origin_injOn (List.formPerm_apply_mem_of_mem hzc) hx
      rw [hc.simple.origin_formPerm hzc]
      change T.origin (T.edge (T.edge (T.vertex z))) = _
      rw [T.edge_edge, origin_vertex_step, hoz]
    rw [hv, fillNext_of_mem (by rwa [T.edge_edge]), T.edge_edge, ← hf,
      Equiv.symm_apply_apply, T.edge_edge]
  · refine ⟨1, one_pos, ?_, fun j hj hj' => absurd hj' (by omega)⟩
    rw [hv, fillNext_of_notMem (by rwa [T.edge_edge]), ← vertex_eq_face_edge]
    rfl

theorem isSubmap (hc : Encloses T c) : IsSubmap hc.fillMap T hc.incl :=
  hc.isSubmap_of hc.incl_injective hc.incl_edge hc.incl_vertex
    (Set.ext fun _ => ⟨fun ⟨y, hy⟩ => hy ▸ hc.incl_mem y, hc.exists_incl⟩)

end Encloses

/-! ## The filling triangulation -/

/-- If the filling map is planar, it is a triangulation which fills the hole. -/
theorem Encloses.exists_filling_of_isPlanar {T : Triangulation} {c : List T.Dart}
    (hc : Encloses T.toRootedMap c) (hp : hc.fillMap.IsPlanar) :
    ∃ t : Triangulation, t.toRootedMap = hc.fillMap ∧ T.IsFilling c t := by
  have hpos : 0 < hc.fillMap.perimeter := by
    rw [hc.perimeter_fillMap]
    exact List.length_pos_iff.mpr hc.simple.nonempty
  have horigin {x y : hc.fillMap.Dart} (h : hc.fillMap.origin x = hc.fillMap.origin y) :
      T.origin (hc.incl x) = T.origin (hc.incl y) := by
    refine (sameCycle_induction (f := hc.fillMap.vertex)
      (P := fun z => T.origin (hc.incl x) = T.origin (hc.incl z)) ?_ ?_ (Quotient.exact h) rfl)
    · exact fun z hz => hz.trans (hc.origin_fillNext_edge _).symm
    · intro z hz
      rw [hz]
      have hh := hc.origin_fillNext_edge (hc.incl (hc.fillMap.vertex.symm z))
      rwa [← hc.incl_vertex, Equiv.apply_symm_apply] at hh
  let t : Triangulation :=
    { toRootedMap := hc.fillMap
      perimeter_pos := hpos
      simple := by
        intro x hx y hy he
        have hx' := (hc.external_iff x).mp hx
        have hy' := (hc.external_iff y).mp hy
        have ho := horigin he
        have hf : c.formPerm (T.edge (hc.incl x)) = c.formPerm (T.edge (hc.incl y)) := by
          apply hc.simple.origin_injOn (List.formPerm_apply_mem_of_mem hx')
            (List.formPerm_apply_mem_of_mem hy')
          rw [hc.simple.origin_formPerm hx', hc.simple.origin_formPerm hy']
          change T.origin (T.edge (T.edge _)) = T.origin (T.edge (T.edge _))
          rw [T.edge_edge, T.edge_edge, ho]
        exact hc.incl_injective (T.edge.injective (c.formPerm.injective hf))
      triangle := by
        intro x hx
        have hi := (hc.inner_iff x).mp hx
        have hs : hc.incl '' {e | hc.fillMap.leftFace e = hc.fillMap.leftFace x} =
            {e | T.leftFace e = T.leftFace (hc.incl x)} := by
          ext d
          constructor
          · rintro ⟨y, hy, rfl⟩
            exact (hc.leftFace_eq_iff hi).mp hy
          · intro hd
            obtain ⟨y, rfl⟩ := hc.exists_incl (Or.inl (hd ▸ hi) : d ∈ fillDarts c)
            exact ⟨y, (hc.leftFace_eq_iff hi).mpr hd, rfl⟩
        rw [← Set.ncard_image_of_injective _ hc.incl_injective, hs]
        exact T.triangle _ (fun he => hc.external (he ▸ hi))
      planar := hp }
  refine ⟨t, rfl, FillingMap.isFilling (G := hc.incl) ⟨?_, ⟨?_, ?_, ?_⟩, ?_, hc.incl_edge⟩⟩
  · apply List.ext_getElem
    · rw [List.length_map, length_boundary]
      exact hc.perimeter_fillMap
    · intro k hk hk'
      rw [List.getElem_map, getElem_boundary]
      exact hc.incl_contour hk'
  · exact fun x hx => (hc.inner_iff x).mp hx
  · exact hc.incl_injective.injOn
  · intro d hd
    obtain ⟨y, rfl⟩ := hc.exists_incl (Or.inl hd : d ∈ fillDarts c)
    exact ⟨y, (hc.inner_iff y).mpr hd, rfl⟩
  · intro x hx
    exact (hc.incl_face x).trans
      (fillNext_of_notMem (hc.edge_notMem ((hc.inner_iff x).mp hx)))

/-- **Existence of the filling, finite case.** -/
theorem Encloses.exists_filling_of_finite {T : Triangulation} [Finite T.Dart] {c : List T.Dart}
    (hc : Encloses T.toRootedMap c) : ∃ t : Triangulation, Finite t.Dart ∧ T.IsFilling c t := by
  have hf := hc.isSubmap.isFinitePlanar (Counting.finitePlanar_of_isPlanar T.planar)
  obtain ⟨t, ht, hfill⟩ := hc.exists_filling_of_isPlanar
    (fun r => ⟨_, hf, Counting.agreeUpTo_self _ r⟩)
  exact ⟨t, by rw [ht]; exact hf.1, hfill⟩

end PeelingD2
end PlanarMapsGrowthFragmentations
