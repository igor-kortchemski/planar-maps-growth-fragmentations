/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaH3AnnularFilling
public import PlanarMapsGrowthFragmentations.StageB.LemmaH3FirstTouch

/-!
# The annular hole at the first contact

Until an outer vertex has been exposed, every outer corner and every
cone triangle lies in the same region. The first step that exposes an
outer vertex therefore peels the annular hole.
-/

@[expose] public section

open Set Equiv Equiv.Perm

namespace PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus

open AnnulusCone PeelingD2 WithHoles

/-- All faces incident to an unrevealed vertex belong to the same region. -/
theorem incident_face_mem_region {T : RootedMap} [Finite T.Dart] {H : WithHoles T}
    {R : List T.Dart → Set T.Face} (hv : Valid H) (hR : IsRegions H R)
    {c : List T.Dart} (hc : c ∈ H.holes) {d e : T.Dart}
    (ho : T.origin d = T.origin e) (h : T.origin d ∉ H.vertices)
    (hd : T.leftFace d ∈ R c) : T.leftFace e ∈ R c := by
  have step (x : T.Dart) (hx : T.origin x = T.origin d ∧ T.leftFace x ∈ R c) :
      T.origin (T.vertex x) = T.origin d ∧ T.leftFace (T.vertex x) ∈ R c := by
    refine ⟨(origin_vertex_step x).trans hx.1, ?_⟩
    rw [vertex_eq_face_edge, leftFace_face]
    by_contra hn
    have hh := (hR.bound c hc x).mp ⟨hx.2, hn⟩
    exact h (hx.1 ▸ hv.origin_mem_vertices hc hh.1)
  have he : T.vertex.SameCycle d e := Quotient.exact ho
  obtain ⟨n, rfl⟩ := he.exists_nat_pow_eq
  clear he ho
  have hi : T.origin ((T.vertex ^ n) d) = T.origin d ∧ T.leftFace ((T.vertex ^ n) d) ∈ R c := by
    induction n with
    | zero => exact ⟨rfl, hd⟩
    | succ n ih =>
      rw [pow_succ', mul_apply]
      exact step _ ih
  exact hi.2

private theorem outer_absent_of_hold {A : Annulus} {H : WithHoles A.coneDisk.toRootedMap}
    (hn : ∀ x ∈ A.boundaryVertices, A.coneVertex x ∉ H.vertices)
    (d : Rim A.coneBase) : A.coneDisk.origin (old A.coneBase d.val) ∉ H.vertices := by
  rw [← A.coneVertex_origin]
  exact hn _ ⟨d.val, rfl, (A.coneBase_hole _).mp d.property⟩

set_option backward.isDefEq.respectTransparency false in
private theorem centre_face_not_revealed {A : Annulus} {H : WithHoles A.coneDisk.toRootedMap}
    (hn : ∀ x ∈ A.boundaryVertices, A.coneVertex x ∉ H.vertices)
    (d : Rim A.coneBase) : A.coneDisk.leftFace (centre A.coneBase d) ∉ H.faces := by
  intro hd
  apply outer_absent_of_hold hn d
  refine ⟨old A.coneBase d.val, ?_, rfl⟩
  change A.coneDisk.leftFace (A.coneDisk.face (centre A.coneBase d)) ∈ H.faces
  have hh := leftFace_face (T := A.coneDisk.toRootedMap)
    (show A.coneDisk.Dart from centre A.coneBase d)
  exact hh.symm ▸ hd

/-- At every pre-contact state there is one enclosing hole containing the
entire cone, with a contour disjoint from the outer vertices. -/
theorem exists_coneRegion_of_outer_absent (A : Annulus) {H : WithHoles A.coneDisk.toRootedMap}
    (hh : H.Reachable) {R} (hR : IsRegions H R)
    (hn : ∀ x ∈ A.boundaryVertices, A.coneVertex x ∉ H.vertices) :
    ∃ c ∈ H.holes, A.ConeRegion c ∧
      (∀ a : A.Dart, old A.coneBase (A.edge a) ∈ c → A.origin a ∉ A.boundaryVertices) := by
  have hv := valid_of_reachable hh
  let d₀ : Rim A.coneBase := ⟨A.edge A.root, (A.coneBase_hole _).mpr rfl⟩
  obtain ⟨c, hc, hstart⟩ := (hR.cover _).mp (centre_face_not_revealed hn d₀)
  have hstep (d : Rim A.coneBase)
      (hd : A.coneDisk.leftFace (centre A.coneBase d) ∈ R c) :
      A.coneDisk.leftFace (centre A.coneBase (rimFace A.coneBase d)) ∈ R c := by
    let e : A.coneDisk.Dart := spoke A.coneBase (rimFace A.coneBase d)
    have hface : A.coneDisk.leftFace e = A.coneDisk.leftFace (centre A.coneBase d) := by
      rw [← leftFace_face (T := A.coneDisk.toRootedMap) e]
      change A.coneDisk.leftFace (centre A.coneBase ((rimFace A.coneBase).symm
        (rimFace A.coneBase d))) = _
      rw [Equiv.symm_apply_apply]
    have hed : A.coneDisk.edge e = centre A.coneBase (rimFace A.coneBase d) := rfl
    by_contra hn'
    have hbound := (hR.bound c hc e).mp ⟨hface ▸ hd, by rwa [hed]⟩
    have hside := hv.right_side c hc e hbound.1
    change A.coneDisk.leftFace (A.coneDisk.edge e) ∈ H.faces at hside
    rw [hed] at hside
    exact centre_face_not_revealed hn _ hside
  have hall (d : Rim A.coneBase) : A.coneDisk.leftFace (centre A.coneBase d) ∈ R c := by
    have hs : (rimFace A.coneBase).SameCycle d₀ d :=
      (sameCycle_subtypePerm).mpr (d₀.property.symm.trans d.property)
    obtain ⟨n, hn'⟩ := hs.exists_nat_pow_eq
    rw [← hn']
    clear hn'
    induction n with
    | zero => exact hstart
    | succ n ih =>
      rw [pow_succ', mul_apply]
      exact hstep _ ih
  have hsp (d : Rim A.coneBase) : A.coneDisk.origin (spoke A.coneBase d) ∉ H.vertices := by
    rw [A.cone_spoke_origin, A.coneVertex_origin]
    exact outer_absent_of_hold hn d
  have hcut (a : A.Dart) (ha : old A.coneBase (A.edge a) ∈ c) :
      A.origin a ∉ A.boundaryVertices := by
    intro hn'
    apply hn _ hn'
    rw [A.coneVertex_origin]
    have hs := hv.right_side c hc _ ha
    change A.coneDisk.leftFace (old A.coneBase (A.edge (A.edge a))) ∈ H.faces at hs
    rw [A.edge_edge] at hs
    exact ⟨old A.coneBase a, hs, rfl⟩
  refine ⟨c, hc, ⟨hR.encloses hv.external hc, ?_, ?_⟩, hcut⟩
  · intro d
    rw [hR.inside_eq hv.external hc]
    exact hall d
  · rintro ((a | a) | a) hd
    · exact ⟨a, rfl⟩
    · exact False.elim (hsp a (hv.origin_mem_vertices hc hd))
    · exact False.elim (hsp a ⟨spoke A.coneBase a, hv.right_side c hc _ hd, rfl⟩)

/-- The dart of the first peel that touches the outer boundary is on the
boundary of a cone-containing filling. -/
theorem first_touch_coneRegion (A : Annulus) (B : PeelingAlgorithm)
    {n : ℕ} {d : A.coneDisk.Dart} (hd : B.next A.coneDisk (B.explore A.coneDisk n) = some d)
    {x : A.Vertex} (hx : x ∈ A.boundaryVertices)
    (hnew : A.coneVertex x ∈ (B.explore A.coneDisk (n + 1)).vertices)
    (hn : ∀ z ∈ A.boundaryVertices, A.coneVertex z ∉ (B.explore A.coneDisk n).vertices) :
    ∃ c ∈ (B.explore A.coneDisk n).holes, d ∈ c ∧ A.ConeRegion c ∧
      (∀ a : A.Dart, old A.coneBase (A.edge a) ∈ c → A.origin a ∉ A.boundaryVertices) := by
  let T := A.coneDisk
  let H := B.explore T n
  have hh := explore_reachable B T n
  have hv := valid_of_reachable hh
  obtain ⟨R, hR⟩ := reachableRegions T H hh
  obtain ⟨c, hc, hK, hcut⟩ := A.exists_coneRegion_of_outer_absent hh hR hn
  obtain ⟨b, hb, hdb⟩ := B.mem_hole _ _ _ hd
  obtain ⟨a, ha, he⟩ := hx
  let y : Rim A.coneBase := ⟨a, (A.coneBase_hole _).mpr he⟩
  have hy : T.leftFace (old A.coneBase a) ∈ R c := by
    rw [← hR.inside_eq hv.external hc]
    exact hK.old_inside y
  have hab : T.origin (old A.coneBase a) = T.origin (T.face (T.face d)) :=
    (A.coneVertex_origin a).symm.trans
      ((congrArg A.coneVertex ha).trans (A.first_touch_eq_third B hd hnew (hn x ⟨a, ha, he⟩)))
  have hnot : T.origin (old A.coneBase a) ∉ H.vertices := outer_absent_of_hold hn y
  have : Finite T.Dart := inferInstanceAs (Finite A.ConeDart)
  have hface := incident_face_mem_region hv hR hc hab hnot hy
  rw [leftFace_face, leftFace_face] at hface
  have hd' : d ∉ H.sides := (hR.cover _).mpr ⟨c, hc, hface⟩
  have hrb := hR.leftFace_mem_region_of_not_side hv hb hdb hd'
  have heq : b = c := by
    by_contra hne
    exact Set.disjoint_left.mp (hR.disjoint b hb c hc hne) hrb hface
  exact ⟨c, hc, heq ▸ hdb, hK, hcut⟩

end PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus
