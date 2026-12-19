/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.AnnulusConeRecovery
public import PlanarMapsGrowthFragmentations.StageB.LemmaH3MarkedGlue
public import PlanarMapsGrowthFragmentations.Peeling.FillingVolume

/-!
# Uniqueness and volume of marked annular completions

A stopped layer state and a collection of compatible fillings, with the apex
dart marked in one filling, determine the original annulus up to rooted
isomorphism.
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace StageB.Corollary26.Annulus

open AnnulusCone PeelingD2 WithHoles

private theorem cone_vertex_card (A : Annulus) :
    Nat.card A.coneDisk.Vertex = Nat.card A.Vertex + 1 := by
  let f : A.Vertex ⊕ Unit → A.coneDisk.Vertex :=
    Sum.elim A.coneVertex (fun _ => A.coneDisk.origin A.coneMark)
  have hn : A.coneDisk.origin A.coneMark ∉ Set.range A.coneVertex :=
    A.cone_centre_not_mem_range _
  have hf : Function.Bijective f := by
    constructor
    · rintro (x | ⟨⟩) (y | ⟨⟩) h
      · exact congrArg Sum.inl (A.coneVertex.injective h)
      · exact False.elim (hn ⟨x, h⟩)
      · exact False.elim (hn ⟨y, h.symm⟩)
      · rfl
    · intro v
      refine Quotient.inductionOn v ?_
      rintro ((d | d) | d)
      · exact ⟨.inl (A.origin d), A.coneVertex_origin d⟩
      · exact ⟨.inl (A.origin d.val), (A.cone_spoke_origin d).symm⟩
      · exact ⟨.inr (), (A.cone_centre_origin d).symm⟩
  have : Finite A.Vertex := Quotient.finite _
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sum]
  simp

private theorem cone_boundary_card (A : Annulus) :
    A.coneDisk.boundaryVertices.ncard = A.innerPerimeter := by
  have he : A.coneDisk.boundaryVertices = A.coneVertex '' A.innerBoundaryVertices := by
    ext x
    constructor
    · rintro ⟨d, rfl, hd⟩
      have hh : A.coneDiskCarrier.IsExt d :=
        (Quotient.exact hd).symm
      obtain ⟨a, rfl, ha⟩ := (A.coneDisk_external d).mp hh
      exact ⟨A.origin a, ⟨a, ha, rfl⟩, A.coneVertex_origin a⟩
    · rintro ⟨x, ⟨d, hd, rfl⟩, rfl⟩
      exact ⟨old A.coneBase d, (A.coneVertex_origin d).symm,
        Quotient.sound ((A.coneDisk_external _).mpr ⟨d, rfl, hd⟩).symm⟩
  rw [he, Set.ncard_image_of_injective _ A.coneVertex.injective, innerBoundaryVertices]
  exact A.innerSimple.ncard_image

/-- The coned disk counts the old outer boundary and the apex as additional
inner vertices. -/
theorem coneDisk_innerVertices (A : Annulus) :
    A.coneDisk.innerVertices = A.volume + A.perimeter + 1 := by
  have : Finite A.coneDisk.Dart := inferInstanceAs (Finite A.ConeDart)
  have : Finite A.coneDisk.Vertex := Quotient.finite _
  have hc := Set.ncard_compl_add_ncard A.coneDisk.boundaryVertices
  rw [cone_boundary_card, cone_vertex_card, A.card_vertices] at hc
  change A.coneDisk.innerVertices + _ = _ at hc
  omega

/-- The filling volume formula cancels the cone contribution when exactly
one of the disk fillings is the cone of an annulus of the same outer perimeter. -/
theorem volume_eq_of_coneFillings {A D : Annulus} {H : WithHoles A.coneDisk.toRootedMap}
    {R : List A.coneDisk.Dart → Set A.coneDisk.Face}
    (hR : IsRegions H R) (hV : Valid H)
    {t u : List Triangulation}
    (hf : List.Forall₂ A.coneDisk.IsFilling H.holes (t ++ D.coneDisk :: u))
    (hD : D.perimeter = A.perimeter) :
    A.volume = H.innerVertices + D.volume +
      (t.map fun T => T.innerVertices).sum + (u.map fun T => T.innerVertices).sum := by
  have : Finite A.coneDisk.Dart := inferInstanceAs (Finite A.ConeDart)
  have h := innerVertices_eq_add_sum_fillings hR hV hf
  rw [A.coneDisk_innerVertices] at h
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
    D.coneDisk_innerVertices, hD] at h
  omega

/-- If the revealed states and all fillings agree, and the same interior
dart of a distinguished filling is the apex mark in both embeddings, the
annuli are isomorphic. -/
theorem iso_of_marked_coneFillings {A D : Annulus}
    {H : WithHoles A.coneDisk.toRootedMap} {J : WithHoles D.coneDisk.toRootedMap}
    {f : A.coneDisk.Dart → D.coneDisk.Dart} {R S}
    (hf : IsIso f H J) (hH : Valid H) (hJ : Valid J)
    (hR : IsRegions H R) (hS : IsRegions J S)
    (t : ∀ c, c ∈ H.holes → Triangulation)
    (G : ∀ c hc, (t c hc).Dart → A.coneDisk.Dart)
    (G' : ∀ c hc, (t c hc).Dart → D.coneDisk.Dart)
    (hG : ∀ c hc, FillingMap c (t c hc) (G c hc))
    (hG' : ∀ c hc, FillingMap (c.map (across f)) (t c hc) (G' c hc))
    {c : List A.coneDisk.Dart} (hc : c ∈ H.holes) (x : (t c hc).Dart)
    (hx : (t c hc).leftFace x ≠ (t c hc).externalFace)
    (ha : G c hc x = A.coneMark) (hd : G' c hc x = D.coneMark) :
    A.Iso D := by
  obtain ⟨e, _, he⟩ := mapIso_of_common_fillings hf hH hJ hR hS t G G' hG hG'
  exact A.iso_of_coneMark_iso e (ha ▸ hd ▸ he c hc x hx)

end StageB.Corollary26.Annulus
end PlanarMapsGrowthFragmentations
