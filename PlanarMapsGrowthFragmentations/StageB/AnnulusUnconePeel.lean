/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.AnnulusUncone

/-!
# Edges and faces of an uncapped filling

The uncapped map embeds into the original annulus at the level of vertices
and edges. Its interior triangles off the rim use the original face
rotation, including at the first contact.
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus

open AnnulusCone PeelingD2

/-- Shift the inner mark along its boundary while preserving the map and outer mark. -/
def rerootInner (A : Annulus) (d : A.Dart) (hd : A.leftFace (A.edge d) = A.innerFace) :
    Annulus where
  __ := A
  innerRoot := d
  disjoint := by rw [hd]; exact A.disjoint
  innerSimple := by rw [hd]; exact A.innerSimple
  triangle F hF hG := A.triangle F hF (fun he => hG (he.trans hd.symm))

theorem rerootInner_size (A : Annulus) (d : A.Dart) (hd : A.leftFace (A.edge d) = A.innerFace) :
    (A.rerootInner d hd).innerPerimeter = A.innerPerimeter ∧
      (A.rerootInner d hd).perimeter = A.perimeter ∧
      (A.rerootInner d hd).volume = A.volume := by
  refine ⟨?_, rfl, ?_⟩
  · change {e | A.leftFace e = A.leftFace (A.edge d)}.ncard = _
    rw [hd]
    rfl
  · unfold volume innerBoundaryVertices
    change (A.boundaryVertices ∪ (A.origin '' {e | A.leftFace e = A.leftFace (A.edge d)}))ᶜ.ncard =
      _
    rw [hd]

namespace ConeRegion

variable {A : Annulus} {c : List A.ConeDart} (h : ConeRegion A c)

/-- The vertex embedding of the uncapped filling into the original annulus. -/
noncomputable def vertexEmbedding : h.uncappedMap.Vertex ↪ A.Vertex := by
  let f : h.uncappedMap.Vertex → A.Vertex := Quotient.lift (fun d : Old A c => A.origin d.val)
    (fun x y he => (h.origin_old_iff x y).mp (Quotient.sound he))
  refine ⟨f, ?_⟩
  intro x y
  refine Quotient.inductionOn₂ x y (fun d e he => ?_)
  exact (h.origin_old_iff d e).mpr he

theorem vertexEmbedding_origin (d : Old A c) :
    h.vertexEmbedding (h.uncappedMap.origin d) = A.origin d.val := rfl

theorem vertexEmbedding_target (d : Old A c) :
    h.vertexEmbedding (h.uncappedMap.target d) = A.target d.val := rfl

/-- Every edge of the uncapped filling is an original edge. -/
noncomputable def graphHom : h.uncappedMap.graph →g A.graph where
  toFun := h.vertexEmbedding
  map_rel' := by
    intro x y he
    rw [RootedMap.graph, SimpleGraph.fromRel_adj] at he ⊢
    obtain ⟨hne, hh⟩ := he
    refine ⟨fun hxy => hne (h.vertexEmbedding.injective hxy), ?_⟩
    rcases hh with ⟨d, hd, he⟩ | ⟨d, hd, he⟩
    · exact Or.inl ⟨d.val, congrArg (fun z => h.vertexEmbedding z) hd,
        congrArg (fun z => h.vertexEmbedding z) he⟩
    · exact Or.inr ⟨d.val, congrArg (fun z => h.vertexEmbedding z) hd,
        congrArg (fun z => h.vertexEmbedding z) he⟩

set_option backward.isDefEq.respectTransparency false in
/-- When the full left triangle is inside this hole and is not on the rim,
its face rotation in the uncapped filling is the original one. -/
theorem oldFace_val_of_inside (x : Old A c)
    (hx : ¬ Hole A.coneBase x.val)
    (hi : A.coneDisk.leftFace (old A.coneBase x.val) ∈ A.coneDisk.inside c) :
    (h.oldFace x).val = A.face x.val := by
  let d : Ordinary A c := ⟨x, hx⟩
  have he := congrArg Subtype.val (h.ordinaryFace_apply d)
  rw [h.oldFace_off d]
  change old A.coneBase (h.ordinaryFace d).val.val =
    fillNext (T := A.coneDisk.toRootedMap) c (old A.coneBase x.val) at he
  rw [fillNext_of_notMem (T := A.coneDisk.toRootedMap) (d := old A.coneBase x.val)
    (h.encloses.edge_notMem hi)] at he
  change _ = (cone A.coneBase).face (old A.coneBase x.val) at he
  rw [cone_face_old, dite_eq_right hx] at he
  exact Sum.inl_injective (Sum.inl_injective he)

end ConeRegion
end PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus
