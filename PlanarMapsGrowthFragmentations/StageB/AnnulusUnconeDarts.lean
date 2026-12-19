/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.AnnulusConeDisk
public import PlanarMapsGrowthFragmentations.Peeling.FillingExists

/-!
# The darts of a filling containing the cone

The canonical filling contains the old annular darts in the region and
both orientations of every spoke. Its ordinary faces include the face
created by cutting along the hole boundary.
-/

@[expose] public section

open Set Equiv Equiv.Perm
open scoped Classical

namespace PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus

open AnnulusCone PeelingD2

/-- An enclosing cycle made of old darts with the entire cone in its region. -/
structure ConeRegion (A : Annulus) (c : List A.ConeDart) : Prop where
  encloses : Encloses A.coneDisk.toRootedMap c
  inside : ∀ d : Rim A.coneBase, A.coneDisk.leftFace (centre A.coneBase d) ∈ A.coneDisk.inside c
  boundary_old : ∀ d ∈ c, ∃ a : A.Dart, d = old A.coneBase a

namespace ConeRegion

variable {A : Annulus} {c : List A.ConeDart} (h : ConeRegion A c)

/-- Old darts which belong to the canonical filling. -/
abbrev Old (A : Annulus) (c : List A.ConeDart) :=
  {d : A.Dart // old A.coneBase d ∈ fillDarts (T := A.coneDisk.toRootedMap) c}

abbrev Fill (A : Annulus) (c : List A.ConeDart) :=
  fillDarts (T := A.coneDisk.toRootedMap) c

include h in
theorem spoke_not_boundary (d : Rim A.coneBase) : spoke A.coneBase d ∉ c := by
  intro hd
  obtain ⟨_, he⟩ := h.boundary_old _ hd
  exact Sum.inr_ne_inl (Sum.inl_injective he)

include h in
theorem centre_not_boundary (d : Rim A.coneBase) : centre A.coneBase d ∉ c := by
  intro hd
  obtain ⟨_, he⟩ := h.boundary_old _ hd
  exact Sum.inr_ne_inl he

include h in
theorem old_inside (d : Rim A.coneBase) :
    A.coneDisk.leftFace (old A.coneBase d.val) ∈ A.coneDisk.inside c := by
  have he := leftFace_face (T := A.coneDisk.toRootedMap) (centre A.coneBase d)
  change A.coneDisk.leftFace (old A.coneBase d.val) =
    A.coneDisk.leftFace (centre A.coneBase d) at he
  rw [he]
  exact h.inside d

include h in
theorem spoke_inside (d : Rim A.coneBase) :
    A.coneDisk.leftFace (spoke A.coneBase d) ∈ A.coneDisk.inside c := by
  have he := leftFace_face (T := A.coneDisk.toRootedMap) (spoke A.coneBase d)
  change A.coneDisk.leftFace (centre A.coneBase ((rimFace _).symm d)) =
    A.coneDisk.leftFace (spoke A.coneBase d) at he
  rw [← he]
  exact h.inside _

/-- The old darts on the coned face give the distinguished cycle of the
annular filling. -/
def rimDart (d : Rim A.coneBase) : Old A c := ⟨d.val, Or.inl (h.old_inside d)⟩

/-- The canonical filling darts are precisely the old darts and the spoke pairs. -/
def dartEquiv : ((Old A c ⊕ Rim A.coneBase) ⊕ Rim A.coneBase) ≃ Fill A c where
  toFun
    | .inl (.inl d) => ⟨old A.coneBase d.val, d.property⟩
    | .inl (.inr d) => ⟨spoke A.coneBase d, Or.inl (h.spoke_inside d)⟩
    | .inr d => ⟨centre A.coneBase d, Or.inl (h.inside d)⟩
  invFun
    | ⟨.inl (.inl d), hd⟩ => .inl (.inl ⟨d, hd⟩)
    | ⟨.inl (.inr d), _⟩ => .inl (.inr d)
    | ⟨.inr d, _⟩ => .inr d
  left_inv := by rintro ((d | d) | d) <;> rfl
  right_inv := by rintro ⟨(d | d) | d, hd⟩ <;> rfl

/-- Reversal on old darts is inherited from the annulus. -/
def oldEdge : Perm (Old A c) where
  toFun x := ⟨A.edge x, h.encloses.edge_mem_fillDarts x.property⟩
  invFun x := ⟨A.edge x, h.encloses.edge_mem_fillDarts x.property⟩
  left_inv x := Subtype.ext (A.edge_edge x)
  right_inv x := Subtype.ext (A.edge_edge x)

theorem oldEdge_oldEdge (x : Old A c) : h.oldEdge (h.oldEdge x) = x :=
  h.oldEdge.symm_apply_apply x

set_option backward.isDefEq.respectTransparency false in
/-- An old dart off the rim continues to an old dart off the rim in the
filling face rotation. -/
theorem fillFace_old_nonrim (x : Old A c) (hx : ¬ Hole A.coneBase x.val) :
    ∃ y : Old A c, ¬ Hole A.coneBase y.val ∧
      h.encloses.fillFace (h.dartEquiv (.inl (.inl x))) = h.dartEquiv (.inl (.inl y)) := by
  let T := A.coneDisk.toRootedMap
  let z := h.encloses.fillFace (h.dartEquiv (.inl (.inl x)))
  have hz : z.val = fillNext (T := T) c (old A.coneBase x.val) := rfl
  by_cases hb : old A.coneBase (A.edge x.val) ∈ c
  · let cy : List T.Dart := c
    let e : T.Dart := old A.coneBase (A.edge x.val)
    have hb' : cy.formPerm.symm e ∈ cy := formPerm_symm_mem (T := T) hb
    obtain ⟨y, hy⟩ := h.boundary_old _ hb'
    rw [fillNext_of_mem (T := T) (d := old A.coneBase x.val) hb] at hz
    change z.val = T.edge (cy.formPerm.symm e) at hz
    rw [hy] at hz
    change z.val = old A.coneBase (A.edge y) at hz
    refine ⟨⟨A.edge y, hz ▸ z.property⟩, ?_, Subtype.ext hz⟩
    intro hy'
    have hno := h.encloses.edge_notMem (h.old_inside ⟨A.edge y, hy'⟩)
    exact hno (by
      change old A.coneBase (A.edge (A.edge y)) ∈ c
      rwa [A.edge_edge, ← hy])
  · rw [fillNext_of_notMem (T := T) (d := old A.coneBase x.val) hb] at hz
    change z.val = (cone A.coneBase).face (old A.coneBase x.val) at hz
    rw [cone_face_old, dite_eq_right hx] at hz
    change z.val = old A.coneBase (A.face x.val) at hz
    exact ⟨⟨A.face x.val, hz ▸ z.property⟩, mt (hole_face _ _).mp hx, Subtype.ext hz⟩

end ConeRegion
end PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus
