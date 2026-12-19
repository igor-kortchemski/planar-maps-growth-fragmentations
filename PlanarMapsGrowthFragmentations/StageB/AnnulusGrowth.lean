/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.AnnulusOpening

/-!
# Annular peeling with a new vertex

When the third vertex of the peeled triangle belongs to neither existing boundary,
deletion enlarges the inner boundary and leaves the outer boundary unchanged.
-/

@[expose] public section

open Set Equiv.Perm BGW.RandomMaps PercolationLooptrees.Peeling
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace StageB.Corollary26.Annulus

variable (A : Annulus)

/-- The growth case of annular peeling, with the third vertex on neither boundary. -/
def IsGrowth : Prop :=
  A.origin A.deleted.t2.val ∉ A.boundaryVertices ∪ A.innerBoundaryVertices

theorem old_inner_of_ext_ne_t2 {x : A.Remaining} (hx : A.deleted.IsExt x)
    (ht : x ≠ A.deleted.t2) : A.origin x.val ∈ A.innerBoundaryVertices := by
  rcases (A.deleted_ext x).mp hx with h | rfl | h
  · exact ⟨x.val, Quotient.sound h.symm, rfl⟩
  · refine ⟨A.edge A.innerRoot, rfl, ?_⟩
    rw [A.deleted_t1_val]
    change A.origin (A.edge A.innerRoot) = A.origin (A.vertex (A.edge A.innerRoot))
    exact Quotient.sound (sc_step _ _)
  · exact (ht h).elim

/-- After deletion, reroot the carrier on its old outer boundary. -/
noncomputable def deletedOuter : AMap A.Remaining :=
  ⟨A.deleted.edge, A.deleted.vertex, A.remainingOuterRoot⟩

theorem deletedOuter_valid : A.deletedOuter.Valid := by
  let : Fintype A.Dart := Fintype.ofFinite _
  exact A.deleted_valid

/-- Rerooting back to the original outer root exposes the unchanged outer face. -/
theorem deletedOuter_ext (x : A.Remaining) :
    A.deletedOuter.IsExt x ↔ A.leftFace x.val = A.externalFace := by
  let y := A.deleted.edge A.remainingOuterRoot
  have hy : A.leftFace y.val = A.externalFace := rfl
  change A.deleted.face.SameCycle y x ↔ _
  rw [A.deleted_face _ _ (A.outer_not_deleted_ext _ hy), ← hy]
  exact ⟨fun h => Quotient.sound h.symm, fun h => (Quotient.exact h).symm⟩

/-- The deletion in the growth case yields an annulus rooted on both boundary faces. -/
noncomputable def grow (h : A.IsGrowth) : Annulus := by
  let : Fintype A.Dart := Fintype.ofFinite _
  let M := RootStep.realizeMap A.deletedOuter A.deletedOuter_valid
  have houter (x : A.Remaining) :
      M.leftFace x = M.externalFace ↔ A.leftFace x.val = A.externalFace :=
    (show M.leftFace x = M.externalFace ↔ A.deletedOuter.IsExt x from
      ⟨fun he => (Quotient.exact he).symm, fun he => Quotient.sound he.symm⟩).trans
      (A.deletedOuter_ext x)
  have hinner (x : A.Remaining) :
      M.leftFace x = M.leftFace (M.edge A.deleted.root) ↔ A.deleted.IsExt x :=
    ⟨fun he => (Quotient.exact he).symm, fun he => Quotient.sound he.symm⟩
  refine ⟨M, ?_, A.deleted.root, ?_, ?_, ?_, ?_⟩
  · let : Finite M.Dart := inferInstanceAs (Finite A.Remaining)
    refine ⟨inferInstance, ?_⟩
    have hu := A.deletedOuter_valid.2.2.2
    change 2 * (Nat.card M.Vertex + Nat.card M.Face) = Nat.card M.Dart + 4 at hu
    rw [PeelingD2.card_dart] at hu
    omega
  · apply Set.disjoint_left.mpr
    rintro v ⟨x, rfl, hx⟩ ⟨y, hy, hv⟩
    have he : A.origin y.val = A.origin x.val :=
      Quotient.sound ((A.deleted_vertex y x).mp (Quotient.exact hv))
    have hx' : A.origin y.val ∈ A.boundaryVertices :=
      ⟨x.val, he.symm, (houter x).mp hx⟩
    by_cases hyt : y = A.deleted.t2
    · exact h (Or.inl (hyt ▸ hx'))
    · exact Set.disjoint_left.mp A.disjoint hx'
        (old_inner_of_ext_ne_t2 A ((hinner y).mp hy) hyt)
  · intro x hx y hy he
    exact Subtype.ext (A.outerSimple ((houter x).mp hx) ((houter y).mp hy)
      (Quotient.sound ((A.deleted_vertex x y).mp (Quotient.exact he))))
  · intro x hx y hy he
    have hh := (A.deleted_vertex x y).mp (Quotient.exact he)
    by_cases hxt : x = A.deleted.t2
    · subst x
      by_contra hn
      have hy' := old_inner_of_ext_ne_t2 A ((hinner y).mp hy) (Ne.symm hn)
      have hv : A.origin A.deleted.t2.val = A.origin y.val := Quotient.sound hh
      exact h (Or.inr (hv.symm ▸ hy'))
    by_cases hyt : y = A.deleted.t2
    · subst y
      have hx' := old_inner_of_ext_ne_t2 A ((hinner x).mp hx) hxt
      have hv : A.origin x.val = A.origin A.deleted.t2.val := Quotient.sound hh
      exact (h (Or.inr (hv ▸ hx'))).elim
    exact del_inj A.innerDeleteHyp A.innerCarrier_simple x y ((hinner x).mp hx)
      ((hinner y).mp hy) hxt hyt (Quotient.exact he)
  · intro F ho hi
    obtain ⟨x, rfl⟩ := Quotient.exists_rep F
    have hx : ¬ A.deleted.IsExt x := fun hc => hi ((hinner x).mpr hc)
    have ho' : A.leftFace x.val ≠ A.externalFace := fun hc => ho ((houter x).mpr hc)
    have hi' : A.leftFace x.val ≠ A.innerFace :=
      fun hc => hx ((A.deleted_ext x).mpr (Or.inl (Quotient.exact hc).symm))
    have hh := A.triangle _ ho' hi'
    rw [← hh, ← A.deleted_face_size x hx]
    exact Nat.card_congr (Equiv.subtypeEquivRight
      (fun _ => ⟨fun he => (Quotient.exact he).symm, fun he => Quotient.sound he.symm⟩))

/-- Growth adds one inner boundary dart and moves one vertex out of the annular volume. -/
theorem grow_size (h : A.IsGrowth) :
    (A.grow h).innerPerimeter = A.innerPerimeter + 1 ∧
      (A.grow h).perimeter = A.perimeter ∧ (A.grow h).volume + 1 = A.volume := by
  let : Fintype A.Dart := Fintype.ofFinite _
  let B := A.grow h
  have hk : B.innerPerimeter = A.innerPerimeter + 1 := by
    refine Eq.trans (Nat.card_congr (Equiv.subtypeEquivRight ?_)) A.deleted_perim
    intro x
    change B.leftFace x = B.innerFace ↔ A.deleted.IsExt x
    exact ⟨fun hx => (Quotient.exact hx).symm, fun hx => Quotient.sound hx.symm⟩
  have hp : B.perimeter = A.perimeter := by
    change Nat.card {x // B.leftFace x = B.externalFace} = _
    have he (x : A.Remaining) : B.leftFace x = B.externalFace ↔
        A.leftFace x.val = A.externalFace :=
      (show B.leftFace x = B.externalFace ↔ A.deletedOuter.IsExt x from
        ⟨fun hx => (Quotient.exact hx).symm, fun hx => Quotient.sound hx.symm⟩).trans
        (A.deletedOuter_ext x)
    exact Nat.card_congr
      { toFun := fun x => ⟨x.val.val, (he x.val).mp x.property⟩
        invFun := fun x => ⟨⟨x.val, A.outer_survives x.val x.property⟩, (he _).mpr x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hv : Nat.card B.Vertex = Nat.card A.Vertex := del_card_vertex A.innerDeleteHyp
  have ha := A.card_vertices
  have hb := B.card_vertices
  refine ⟨hk, hp, ?_⟩
  change B.volume + 1 = A.volume
  omega

/-- The two-root isomorphism class of the growth child determines its parent. -/
theorem grow_iso {A B : Annulus} {hA : A.IsGrowth} {hB : B.IsGrowth}
    (h : (A.grow hA).Iso (B.grow hB)) : A.Iso B := by
  obtain ⟨e, he⟩ := h
  exact reinsert_iso e.darts e.edge e.vertex he e.root

end StageB.Corollary26.Annulus
end PlanarMapsGrowthFragmentations
