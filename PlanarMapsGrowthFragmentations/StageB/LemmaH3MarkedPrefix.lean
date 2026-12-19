/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaH3ContactRegion
public import PlanarMapsGrowthFragmentations.StageB.AnnulusConeRecovery
public import PlanarMapsGrowthFragmentations.StageB.LemmaH3PrefixCodes

/-!
# The annulus in an actual prefix

The apex dart identifies a unique hole. Its rooted coned filling determines
the rooted annulus that remains.
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus

open AnnulusCone Counting PeelingD2 WithHoles

/-- Two embeddings of fillings of the same hole agree via a rooted
isomorphism commuting with their inclusions. -/
theorem fillingMap_iso_over {T : RootedMap} {c : List T.Dart} {D E : Triangulation}
    {f : D.Dart → T.Dart} {g : E.Dart → T.Dart}
    (hc : Encloses T c) (hf : FillingMap c D f) (hg : FillingMap c E g) :
    ∃ e : MapIso D.toRootedMap E.toRootedMap, ∀ d, g (e.darts d) = f d := by
  let X := {d : T.Dart // d ∈ fillDarts c}
  let toFill {S : Triangulation} {u : S.Dart → T.Dart} (hu : FillingMap c S u) :
      S.Dart ≃ X :=
    Equiv.ofBijective (fun d => ⟨u d, hu.range_eq hc ▸ mem_range_self d⟩)
      ⟨fun _ _ h => hu.injective hc (congrArg Subtype.val h), by
        rintro ⟨x, hx⟩
        obtain ⟨y, hy⟩ := hu.range_eq hc ▸ hx
        exact ⟨y, Subtype.ext hy⟩⟩
  let e := (toFill hf).trans (toFill hg).symm
  have he (d : D.Dart) : g (e d) = f d :=
    congrArg Subtype.val ((toFill hg).apply_symm_apply ((toFill hf) d))
  refine ⟨⟨e, ?_, ?_, ?_⟩, he⟩
  · apply hg.injective hc
    rw [he]
    exact contour_map_eq D.perimeter_pos E.perimeter_pos (hf.boundary.trans hg.boundary.symm) 0
  · intro d
    apply hg.injective hc
    rw [he, hf.edge, hg.edge, he]
  · intro d
    apply hg.injective hc
    rw [he, hf.vertex hc, hg.vertex hc, he]

/-- A marked annular filling is determined as a two-rooted map by its
contour and the image of its apex dart. -/
theorem annulus_iso_of_marked_filling {T : RootedMap} {c : List T.Dart} {D E : Annulus}
    {f : D.coneDisk.Dart → T.Dart} {g : E.coneDisk.Dart → T.Dart}
    (hc : Encloses T c) (hf : FillingMap c D.coneDisk f) (hg : FillingMap c E.coneDisk g)
    (hm : f D.coneMark = g E.coneMark) :
    D.Iso E := by
  obtain ⟨e, he⟩ := fillingMap_iso_over hc hf hg
  exact D.iso_of_coneMark_iso e (hg.injective hc ((he D.coneMark).trans hm))

/-- The apex dart has an internal face in every coned annulus. -/
theorem coneMark_internal (A : Annulus) :
    A.coneDisk.leftFace A.coneMark ≠ A.coneDisk.externalFace := by
  intro he
  obtain ⟨d, hd, _⟩ := (A.coneDisk_external A.coneMark).mp (Quotient.exact he).symm
  exact Sum.inr_ne_inl hd

/-- A hole with the marked filling contains the left face of the original
apex dart. Thus any two holes carrying the mark coincide. -/
theorem marked_hole_unique {T : RootedMap} {H : WithHoles T} {R} (hR : IsRegions H R)
    (hv : Valid H) {c c' : List T.Dart} (hc : c ∈ H.holes) (hc' : c' ∈ H.holes)
    {D E : Annulus} {f : D.coneDisk.Dart → T.Dart} {g : E.coneDisk.Dart → T.Dart}
    (hf : FillingMap c D.coneDisk f) (hg : FillingMap c' E.coneDisk g)
    (hm : f D.coneMark = g E.coneMark) : c = c' := by
  by_contra he
  apply Set.disjoint_left.mp (hR.disjoint c hc c' hc' he)
  · rw [← hR.inside_eq hv.external hc]
    exact hf.bijOn.mapsTo D.coneMark_internal
  · rw [hm, ← hR.inside_eq hv.external hc']
    exact hg.bijOn.mapsTo E.coneMark_internal

/-- Peeling another hole leaves the entire marked contour and its filling
in place. -/
theorem fillingMap_mem_peel_of_not_mem {T : RootedMap} {H : WithHoles T}
    {c : List T.Dart} (hc : c ∈ H.holes) {d : T.Dart} (hd : d ∉ c)
    {S : Triangulation} {g : S.Dart → T.Dart} (hg : FillingMap c S g) :
    c ∈ (H.peel d).holes ∧ FillingMap c S g := by
  refine ⟨List.mem_flatMap.mpr ⟨c, hc, ?_⟩, hg⟩
  simp [hd]

set_option backward.isDefEq.respectTransparency false in
/-- Re-rooting a filling at a contour index rotates the target contour
and preserves its dart inclusion. -/
theorem fillingMap_shiftInner {T : RootedMap} {c : List T.Dart} {D : Annulus}
    {G : D.coneDisk.Dart → T.Dart} (hG : FillingMap c D.coneDisk G)
    {i : ℕ} (hi : i < c.length) :
    FillingMap (c.rotate i) (D.shiftInner i).coneDisk G := by
  let t := D.coneDisk
  let u := (D.shiftInner i).coneDisk
  have : Finite t.Dart := inferInstanceAs (Finite D.ConeDart)
  have hi' : i < t.perimeter := hG.length ▸ hi
  have hib : i < t.boundary.length := by simpa only [length_boundary] using hi'
  have hroot : u.root = t.boundary[i] :=
    (D.coneDisk_shiftInner_root i).trans (getElem_boundary hib).symm
  have hd : u.root ∈ t.boundary := hroot ▸ List.getElem_mem hib
  have hidx : t.boundary.idxOf u.root = i := by
    rw [hroot]
    exact (simpleCycle_boundary t).nodup.idxOf_getElem i hib
  have hboundary : u.boundary = u.root :: after u.root t.boundary := by
    have h := RootStep.reroot_boundary t hi'
    have he : u = RootStep.reroot t i := D.coneDisk_shiftInner i
    have haux {X Y : Triangulation} (h : X = Y) : HEq X.boundary Y.boundary :=
      h ▸ HEq.rfl
    have hr : (RootStep.reroot t i).root = u.root := (D.coneDisk_shiftInner_root i).symm
    have hbb : u.boundary = (RootStep.reroot t i).boundary :=
      eq_of_heq (@haux u (RootStep.reroot t i) he)
    exact hbb.trans (h.trans (congrArg (fun x => x :: after x t.boundary) hr))
  have hboundary' : u.boundary.map G = c.rotate i := by
    have he : u.root :: after (T := t.toRootedMap) u.root t.boundary = t.boundary.rotate i :=
      (cons_after hd).trans (congrArg (List.rotate t.boundary) hidx)
    have hh : u.boundary = t.boundary.rotate i := hboundary.trans he
    calc
      _ = (t.boundary.rotate i).map G := congrArg (List.map G) hh
      _ = _ := by rw [List.map_rotate, hG.boundary]
  have hExt : u.externalFace = t.externalFace :=
    (boundary_mem t.perimeter_pos u.root).mp hd
  have hinside : T.inside (c.rotate i) = T.inside c := by
    ext F
    simp only [RootedMap.inside, mem_ofPred_eq, List.mem_rotate]
  change FillingMap (c.rotate i) u G
  have hg' : FillingMap c t G := hG
  refine ⟨hboundary', ?_, ?_, hg'.edge⟩
  · rw [hinside]
    change BijOn G {d : t.Dart | t.leftFace d ≠ u.externalFace}
      {d | T.leftFace d ∈ T.inside c}
    rw [hExt]
    exact hg'.bijOn
  · intro d hd
    change t.leftFace d ≠ u.externalFace at hd
    rw [hExt] at hd
    exact hg'.face d hd

/-- In the canonical coned filling, the root after shifting maps to the
selected boundary dart. -/
theorem shifted_uncapped_root {A : Annulus} {c : List A.ConeDart}
    (K : A.ConeRegion c)
    (hcut : ∀ a : A.Dart, old A.coneBase (A.edge a) ∈ c → A.origin a ∉ A.boundaryVertices)
    {i : ℕ} (hi : i < c.length) :
    let U := (K.uncapped hcut).shiftInner i
    old A.coneBase U.innerRoot.val = c[i] := by
  let D := K.uncapped hcut
  let G := K.encloses.incl ∘ (K.uncappedConeIso hcut).darts
  have hh := (K.uncapped_incl_fillingMap hcut).contour_apply hi
  change G (contour D.coneDisk.toRootedMap i) = c[i] at hh
  rw [← D.coneDisk_shiftInner_root i] at hh
  exact hh

set_option backward.isDefEq.respectTransparency false in
/-- The third vertex of the selected peel agrees with the third vertex of
the canonical annulus, and outer vertices are preserved and reflected. -/
theorem shifted_uncapped_projection {A : Annulus} {c : List A.ConeDart}
    (K : A.ConeRegion c)
    (hcut : ∀ a : A.Dart, old A.coneBase (A.edge a) ∈ c → A.origin a ∉ A.boundaryVertices)
    {i : ℕ} (hi : i < c.length) :
    let U := (K.uncapped hcut).shiftInner i
    ∃ e : U.graph →g A.graph, Function.Injective e ∧
      A.coneVertex (e (U.origin U.deleted.t2.val)) =
        A.coneDisk.origin (A.coneDisk.face (A.coneDisk.face c[i])) ∧
      ∀ x, e x ∈ A.boundaryVertices ↔ x ∈ U.boundaryVertices := by
  let D := K.uncapped hcut
  let U := D.shiftInner i
  let G := K.encloses.incl ∘ (K.uncappedConeIso hcut).darts
  have hG := fillingMap_shiftInner (K.uncapped_incl_fillingMap hcut) hi
  change FillingMap (c.rotate i) U.coneDisk G at hG
  have hd : G U.coneDisk.root = c[i] := shifted_uncapped_root K hcut hi
  have hni : U.coneDisk.leftFace U.coneDisk.root ≠ U.coneDisk.externalFace :=
    fun he => U.coneDiskDelHyp.notExt ((Quotient.exact he).symm)
  have hface := hG.face U.coneDisk.root hni
  have hface' := hG.face (U.coneDisk.face U.coneDisk.root) (by rwa [leftFace_face])
  have hthird : U.coneDisk.face (U.coneDisk.face U.coneDisk.root) =
      old U.coneBase U.deleted.t2.val := by
    change (cone U.coneBase).face ((cone U.coneBase).face (old U.coneBase U.innerRoot)) = _
    rw [U.cone_left_innerRoot _ rfl, U.cone_left_innerRoot _ (leftFace_face _), U.deleted_t2_val]
  refine ⟨K.graphHom, K.vertexEmbedding.injective, ?_, ?_⟩
  · rw [← hd, ← hface, ← hface', hthird]
    exact A.coneVertex_origin _
  · intro x
    constructor
    · rintro ⟨d, hd, he⟩
      let a := K.rimDart ⟨d, (A.coneBase_hole _).mpr he⟩
      refine ⟨a, K.vertexEmbedding.injective ?_, (K.exterior_iff a).mpr he⟩
      exact hd
    · rintro ⟨d, rfl, he⟩
      exact ⟨d.val, rfl, (K.exterior_iff d).mp he⟩

end PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus
