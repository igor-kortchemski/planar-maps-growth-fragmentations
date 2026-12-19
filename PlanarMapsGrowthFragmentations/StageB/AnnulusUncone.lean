/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.AnnulusUnconeRotation

/-!
# The annulus in an enclosing filling

Removing the cone yields the two-root annulus bounded by the cut contour
and the original outer face. Coning it again gives the original filling,
including the image of the marked dart.
-/

@[expose] public section

open Set Equiv Equiv.Perm
open scoped Classical

namespace PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus.ConeRegion

open AnnulusCone PeelingD2 Counting

noncomputable section

variable {A : Annulus} {c : List A.ConeDart} (h : ConeRegion A c)

/-- The dart map after removing the cone, rooted on the old outer boundary. -/
def uncappedMap : RootedMap :=
  RootStep.realizeMap ⟨h.carrier.edge, h.carrier.vertex, h.carrier.root⟩ h.carrier_valid

theorem uncappedMap_finitePlanar : h.uncappedMap.IsFinitePlanar := by
  refine ⟨inferInstanceAs (Finite (Old A c)), ?_⟩
  have hh := h.carrier_valid.2.2.2
  change 2 * (Nat.card h.uncappedMap.Vertex + Nat.card h.uncappedMap.Face) =
    Nat.card h.uncappedMap.Dart + 4 at hh
  have : Finite h.uncappedMap.Dart := inferInstanceAs (Finite (Old A c))
  rw [PeelingD2.card_dart h.uncappedMap] at hh
  omega

/-- The canonical filling triangulation, with its dart inclusion. -/
theorem fillMap_isTriangulation :
    ∃ (t : Triangulation) (ht : t.toRootedMap = h.encloses.fillMap),
      FillingMap c t (fun x =>
        h.encloses.incl (Equiv.cast (congrArg RootedMap.Dart ht) x)) := by
  obtain ⟨t, ht, _⟩ := h.encloses.exists_filling_of_isPlanar
    (fun r => ⟨h.encloses.fillMap, h.fillFinitePlanar, Counting.agreeUpTo_self _ r⟩)
  let e : t.Dart ≃ h.encloses.fillMap.Dart := Equiv.cast (congrArg RootedMap.Dart ht)
  refine ⟨t, ht, ?_⟩
  change FillingMap c t (fun x => h.encloses.incl (e x))
  have aux (U : RootedMap) (he : U = h.encloses.fillMap) :
      U.boundary.map (fun x => h.encloses.incl ((Equiv.cast
        (congrArg RootedMap.Dart he)) x)) = c := by
    subst U
    apply List.ext_getElem
    · rw [List.length_map, length_boundary, h.encloses.perimeter_fillMap]
    · intro k hk hk'
      rw [List.getElem_map, getElem_boundary]
      exact h.encloses.incl_contour hk'
  refine ⟨aux _ ht, ?_, ?_, ?_⟩
  · have aux' (U : RootedMap) (he : U = h.encloses.fillMap) :
        BijOn (fun x => h.encloses.incl ((Equiv.cast (congrArg RootedMap.Dart he)) x))
          {x | U.leftFace x ≠ U.externalFace}
          {d | A.coneDisk.leftFace d ∈ A.coneDisk.inside c} := by
      subst U
      refine ⟨fun x hx => (h.encloses.inner_iff x).mp hx, h.encloses.incl_injective.injOn, ?_⟩
      intro d hd
      obtain ⟨x, rfl⟩ := h.encloses.exists_incl (Or.inl hd : d ∈ Fill A c)
      exact ⟨x, (h.encloses.inner_iff x).mpr hd, rfl⟩
    exact aux' _ ht
  · have aux' (U : RootedMap) (he : U = h.encloses.fillMap) :
        ∀ x, U.leftFace x ≠ U.externalFace →
          h.encloses.incl ((Equiv.cast (congrArg RootedMap.Dart he)) (U.face x)) =
            A.coneDisk.face (h.encloses.incl ((Equiv.cast (congrArg RootedMap.Dart he)) x)) := by
      subst U
      intro x hx
      exact (h.encloses.incl_face x).trans
        (fillNext_of_notMem (h.encloses.edge_notMem ((h.encloses.inner_iff x).mp hx)))
    exact aux' _ ht
  · have aux' (U : RootedMap) (he : U = h.encloses.fillMap) :
        ∀ x,
          h.encloses.incl ((Equiv.cast (congrArg RootedMap.Dart he)) (U.edge x)) =
            A.coneDisk.edge (h.encloses.incl ((Equiv.cast (congrArg RootedMap.Dart he)) x)) := by
      subst U
      exact h.encloses.incl_edge
    exact aux' _ ht

def inclOld (x : Old A c) : h.encloses.fillMap.Dart :=
  h.dartEquiv (.inl (.inl x))

theorem face_cycle_iff {x y : Old A c} (hx : ¬ Hole h.carrier x) :
    h.uncappedMap.leftFace y = h.uncappedMap.leftFace x ↔
      h.encloses.fillMap.leftFace (h.inclOld y) = h.encloses.fillMap.leftFace (h.inclOld x) := by
  have hc := MapIso.cycle_iff h.coneEquiv h.coneEquiv_face
    (old h.carrier x) (old h.carrier y)
  have he := (cone_face_kept h.carrier x hx (old h.carrier y))
  have hsc : (cone h.carrier).face.SameCycle (old h.carrier x) (old h.carrier y) ↔
      h.carrier.face.SameCycle x y := by
    rw [he]
    exact ⟨fun ⟨z, hz, hs⟩ => (Sum.inl_injective (Sum.inl_injective hz)).symm ▸ hs,
      fun hs => ⟨y, rfl, hs⟩⟩
  exact ⟨fun hs => Quotient.sound ((hc.mp (hsc.mpr (Quotient.exact hs).symm))).symm,
    fun hs => Quotient.sound ((hsc.mp (hc.mpr (Quotient.exact hs).symm))).symm⟩

theorem origin_cycle_iff (x y : Old A c) :
    h.uncappedMap.origin x = h.uncappedMap.origin y ↔
      h.encloses.fillMap.origin (h.inclOld x) = h.encloses.fillMap.origin (h.inclOld y) := by
  have he := (cone_vertex_old_iff h.carrier x y).symm.trans
    (MapIso.cycle_iff h.coneEquiv h.coneEquiv_vertex (old h.carrier x) (old h.carrier y))
  exact ⟨fun hs => Quotient.sound (he.mp (Quotient.exact hs)),
    fun hs => Quotient.sound (he.mpr (Quotient.exact hs))⟩

theorem origin_old_iff (x y : Old A c) :
    h.uncappedMap.origin x = h.uncappedMap.origin y ↔ A.origin x.val = A.origin y.val := by
  rw [h.origin_cycle_iff, h.encloses.isSubmap.origin_eq_iff]
  change A.coneDisk.origin (old A.coneBase x.val) =
    A.coneDisk.origin (old A.coneBase y.val) ↔ A.origin x.val = A.origin y.val
  rw [← A.coneVertex_origin, ← A.coneVertex_origin]
  exact ⟨fun h => A.coneVertex.injective h, congrArg (fun z => A.coneVertex z)⟩

theorem exterior_iff (x : Old A c) :
    h.uncappedMap.leftFace x = h.uncappedMap.externalFace ↔ A.leftFace x.val = A.externalFace :=
  (show h.uncappedMap.leftFace x = h.uncappedMap.externalFace ↔ Hole h.carrier x from
    ⟨fun hx => (Quotient.exact hx).symm, fun hx => Quotient.sound hx.symm⟩).trans
    (h.carrier_rim.trans (A.coneBase_hole _))

theorem innerFace_iff (x : Old A c) :
    h.uncappedMap.leftFace x = h.uncappedMap.leftFace (h.oldEdge h.innerRoot) ↔
      old A.coneBase (A.edge x.val) ∈ c := by
  let d := h.oldEdge h.innerRoot
  have hd : ¬ Hole h.carrier d := by
    intro hn
    have hh := h.encloses.edge_notMem (h.old_inside ⟨d.val, h.carrier_rim.mp hn⟩)
    apply hh
    change old A.coneBase (A.edge (A.edge h.innerRoot.val)) ∈ c
    rw [A.edge_edge]
    exact ((h.boundary_old _ (List.head_mem h.encloses.simple.nonempty)).choose_spec) ▸
      List.head_mem h.encloses.simple.nonempty
  have hr : h.inclOld d = h.encloses.fillMap.edge h.encloses.fillMap.root := by
    rw [← h.dartEquiv_innerRoot]
    rfl
  change h.uncappedMap.leftFace x = h.uncappedMap.leftFace d ↔ _
  rw [h.face_cycle_iff hd, hr]
  exact h.encloses.external_iff (h.inclOld x)

theorem fillMap_simple :
    InjOn h.encloses.fillMap.origin
      {d | h.encloses.fillMap.leftFace d = h.encloses.fillMap.externalFace} := by
  obtain ⟨t, ht, _⟩ := h.fillMap_isTriangulation
  rw [← ht]
  exact t.simple

theorem fillMap_triangle (d : h.encloses.fillMap.Dart)
    (hd : h.encloses.fillMap.leftFace d ≠ h.encloses.fillMap.externalFace) :
    {e | h.encloses.fillMap.leftFace e = h.encloses.fillMap.leftFace d}.ncard = 3 := by
  obtain ⟨t, ht, _⟩ := h.fillMap_isTriangulation
  have hh (T : RootedMap) (he : T = t.toRootedMap) (x : T.Dart)
      (hx : T.leftFace x ≠ T.externalFace) :
      {e | T.leftFace e = T.leftFace x}.ncard = 3 := by
    subst T
    exact t.triangle x hx
  exact hh _ ht.symm d hd

theorem innerFace_not_rim (x : Old A c)
    (hx : h.uncappedMap.leftFace x = h.uncappedMap.leftFace (h.oldEdge h.innerRoot)) :
    ¬ Hole h.carrier x := by
  intro hh
  exact h.encloses.edge_notMem (h.old_inside ⟨x.val, h.carrier_rim.mp hh⟩)
    ((h.innerFace_iff x).mp hx)

theorem fillMap_exterior_old (x : Old A c) :
    h.encloses.fillMap.leftFace (h.inclOld x) = h.encloses.fillMap.externalFace ↔
      h.uncappedMap.leftFace x = h.uncappedMap.leftFace (h.oldEdge h.innerRoot) :=
  (h.encloses.external_iff (h.inclOld x)).trans (h.innerFace_iff x).symm

/-- The nonboundary faces of the uncapped map retain the size of the
corresponding filling faces. -/
theorem uncapped_face_card (x : Old A c) (hx : ¬ Hole h.carrier x) :
    {y | h.uncappedMap.leftFace y = h.uncappedMap.leftFace x}.ncard =
      {y | h.encloses.fillMap.leftFace y = h.encloses.fillMap.leftFace (h.inclOld x)}.ncard := by
  apply Nat.card_congr
  refine Equiv.ofBijective
    (fun y : {y | h.uncappedMap.leftFace y = h.uncappedMap.leftFace x} =>
      (⟨h.inclOld y.val, (h.face_cycle_iff hx).mp y.property⟩ :
        {y | h.encloses.fillMap.leftFace y = h.encloses.fillMap.leftFace (h.inclOld x)}))
    ⟨?_, ?_⟩
  · intro y z he
    exact Subtype.ext (Sum.inl_injective (Sum.inl_injective
      (h.dartEquiv.injective (congrArg Subtype.val he))))
  · rintro ⟨z, hz⟩
    obtain ⟨b, rfl⟩ := h.coneEquiv.surjective z
    have hc : (cone h.carrier).face.SameCycle (old h.carrier x) b :=
      (MapIso.cycle_iff h.coneEquiv h.coneEquiv_face _ _).mpr (Quotient.exact hz).symm
    obtain ⟨y, rfl, hy⟩ := (cone_face_kept h.carrier x hx b).mp hc
    exact ⟨⟨y, Quotient.sound hy.symm⟩, rfl⟩

/-- Removing the cone produces an annulus if the cut contour avoids the old
outer boundary. The inner root is the first dart on the cut. -/
def uncapped
    (haway : ∀ a : A.Dart, old A.coneBase (A.edge a) ∈ c →
      A.origin a ∉ A.boundaryVertices) : Annulus where
  toRootedMap := h.uncappedMap
  finitePlanar := h.uncappedMap_finitePlanar
  innerRoot := h.innerRoot
  disjoint := by
    apply Set.disjoint_left.mpr
    rintro z ⟨a, rfl, ha⟩ ⟨b, hb, he⟩
    have hh := (h.origin_old_iff b a).mp he
    exact haway b.val ((h.innerFace_iff b).mp hb)
      ⟨a.val, hh.symm, (h.exterior_iff a).mp ha⟩
  outerSimple := by
    intro x hx y hy he
    exact Subtype.ext (A.outerSimple ((h.exterior_iff x).mp hx) ((h.exterior_iff y).mp hy)
      ((h.origin_old_iff x y).mp he))
  innerSimple := by
    intro x hx y hy he
    exact Sum.inl_injective (Sum.inl_injective (h.dartEquiv.injective
      (h.fillMap_simple ((h.fillMap_exterior_old x).mpr hx) ((h.fillMap_exterior_old y).mpr hy)
        ((h.origin_cycle_iff x y).mp he))))
  triangle := by
    intro F hout hin
    obtain ⟨x, rfl⟩ := Quotient.exists_rep F
    have hx : ¬ Hole h.carrier x := fun hr =>
      hout ((h.exterior_iff x).mpr ((A.coneBase_hole _).mp (h.carrier_rim.mp hr)))
    exact (h.uncapped_face_card x hx).trans (h.fillMap_triangle (h.inclOld x)
      (fun he => hin ((h.fillMap_exterior_old x).mp he)))

/-- The perimeter of the old outer boundary is unchanged. -/
theorem uncapped_perimeter
    (haway : ∀ a : A.Dart, old A.coneBase (A.edge a) ∈ c →
      A.origin a ∉ A.boundaryVertices) : (h.uncapped haway).perimeter = A.perimeter := by
  refine Nat.card_congr
    { toFun := fun x => ⟨x.val.val, (h.exterior_iff x.val).mp x.property⟩
      invFun := fun x => ⟨h.rimDart ⟨x.val, (A.coneBase_hole _).mpr x.property⟩,
        (h.exterior_iff _).mpr x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Coning the uncapped annulus recovers the canonical filling as a rooted map. -/
def uncappedConeIso
    (haway : ∀ a : A.Dart, old A.coneBase (A.edge a) ∈ c →
      A.origin a ∉ A.boundaryVertices) :
    MapIso (h.uncapped haway).coneDisk.toRootedMap h.encloses.fillMap where
  darts := h.coneEquiv
  root := h.dartEquiv_innerRoot
  edge := h.coneEquiv_edge
  vertex := h.coneEquiv_vertex

/-- Under the canonical inclusion the apex mark is the old apex mark. -/
theorem uncappedConeIso_mark
    (haway : ∀ a : A.Dart, old A.coneBase (A.edge a) ∈ c →
      A.origin a ∉ A.boundaryVertices) :
    h.encloses.incl ((h.uncappedConeIso haway).darts (h.uncapped haway).coneMark) = A.coneMark := by
  change centre A.coneBase ⟨(h.oldEdge h.outerRoot).val, _⟩ = A.coneMark
  have he : (h.oldEdge h.outerRoot).val = A.edge A.root := congrArg A.edge h.outerRoot_val
  exact congrArg (centre A.coneBase) (Subtype.ext he)

private def castMapIso {T U : RootedMap} (he : T = U) : MapIso T U where
  darts := Equiv.cast (congrArg RootedMap.Dart he)
  root := by cases he; rfl
  edge := by cases he; intro d; rfl
  vertex := by cases he; intro d; rfl

/-- The marked filling is the cone of a rooted annulus with the prescribed
outer perimeter. -/
theorem uncapped_incl_fillingMap
    (haway : ∀ a : A.Dart, old A.coneBase (A.edge a) ∈ c →
      A.origin a ∉ A.boundaryVertices) :
    let D := h.uncapped haway
    FillingMap c D.coneDisk (h.encloses.incl ∘ (h.uncappedConeIso haway).darts) := by
  dsimp only
  obtain ⟨t, ht, hG⟩ := h.fillMap_isTriangulation
  let e : MapIso h.encloses.fillMap t.toRootedMap := castMapIso ht.symm
  let q := h.uncappedConeIso haway
  let E : MapIso t.toRootedMap (h.uncapped haway).coneDisk.toRootedMap :=
    ⟨(q.darts.trans e.darts).symm, by simp [← q.root, ← e.root],
      fun d => (q.darts.trans e.darts).injective (by simp [e.edge, q.edge]),
      fun d => (q.darts.trans e.darts).injective (by simp [e.vertex, q.vertex])⟩
  have hid {T U : RootedMap} (he : T = U) (d : U.Dart) :
      Equiv.cast (congrArg RootedMap.Dart he) ((castMapIso he.symm).darts d) = d := by
    cases he
    rfl
  have hg := hG.of_iso E
  convert hg using 1
  funext d
  exact (congrArg h.encloses.incl (hid ht (q.darts d))).symm

/-- The marked filling is the cone of a rooted annulus with the prescribed
outer perimeter. -/
theorem uncapped_isFilling
    (haway : ∀ a : A.Dart, old A.coneBase (A.edge a) ∈ c →
      A.origin a ∉ A.boundaryVertices) :
    let D := h.uncapped haway
    ∃ G : D.coneDisk.Dart → A.coneDisk.Dart, FillingMap c D.coneDisk G ∧
      G D.coneMark = A.coneMark :=
  ⟨_, h.uncapped_incl_fillingMap haway, h.uncappedConeIso_mark haway⟩

end
end PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus.ConeRegion
