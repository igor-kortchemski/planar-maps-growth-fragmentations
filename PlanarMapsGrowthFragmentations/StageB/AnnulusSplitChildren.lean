/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.AnnulusSplit

/-!
# The annulus and disk produced by a split

The component containing the old outer root retains its marked outer face.
The other component has one boundary and triangular interior faces.
-/

@[expose] public section

open Set Equiv Equiv.Perm BGW.RandomMaps PercolationLooptrees.Peeling
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace StageB.Corollary26.Annulus

variable {A : Annulus} {g : A.Remaining}

/-- The restriction to a component of the split, including its canonical root
on the new inner contour. -/
structure SplitPiece (A : Annulus) (g : A.Remaining) where
  support : A.Remaining → Prop
  carrier : AMap {x // support x}
  valid : carrier.Valid
  simple : carrier.Simple
  edge_val : ∀ x, (carrier.edge x).val = (A.deleted.edge x.val)
  vertex_val : ∀ x, (carrier.vertex x).val = splitV A.deleted g x.val
  vertex_cycle : ∀ x y, carrier.vertex.SameCycle x y ↔
    (splitV A.deleted g).SameCycle x.val y.val
  face_cycle : ∀ x y, carrier.face.SameCycle x y ↔
    (splitM A.deleted g).face.SameCycle x.val y.val
  face_closed : ∀ x y, support x → (splitM A.deleted g).face.SameCycle x y → support y
  external : ∀ x, carrier.IsExt x ↔ A.deleted.IsExt x.val

namespace SplitPiece

/-- The component rooted at the reverse of the third triangle dart. -/
noncomputable def first (h : AnnularSplit.SplitData A.deleted g) : SplitPiece A g := by
  let : Fintype A.Dart := Fintype.ofFinite _
  refine ⟨sP A.deleted g, sT₁ A.deleted g, (AnnularSplit.component₁_valid h).1,
    AnnularSplit.component₁_simple h, fun _ => rfl, fun _ => rfl,
    fun _ _ => Perm.sameCycle_subtypePerm (h := sP_vertex A.deleted g),
    ?_, fun _ _ => sP_sameCycle A.deleted g, ?_⟩
  · intro x y
    rw [sT₁_face, Perm.sameCycle_subtypePerm]
  · intro x
    rw [AnnularSplit.component₁_isExt h, AnnularSplit.split_isExt h]
    exact ⟨Or.inl, fun hx => hx.resolve_right fun he =>
      AnnularSplit.split_not_t1 h (sP_sameCycle A.deleted g x.property he.symm)⟩

/-- The component rooted at the reverse of the second triangle dart. -/
noncomputable def second (h : AnnularSplit.SplitData A.deleted g) : SplitPiece A g := by
  let : Fintype A.Dart := Fintype.ofFinite _
  refine ⟨fun x => ¬ sP A.deleted g x, AnnularSplit.component₂ h,
    (AnnularSplit.component₁_valid h).2, AnnularSplit.component₂_simple h,
    fun _ => rfl, fun _ => rfl,
    fun _ _ => Perm.sameCycle_subtypePerm (h := fun d => (sP_vertex A.deleted g d).not), ?_, ?_, ?_⟩
  · intro x y
    rw [AnnularSplit.component₂_face h, Perm.sameCycle_subtypePerm]
  · intro x y hx hxy hy
    exact hx (sP_sameCycle A.deleted g hy hxy.symm)
  · intro x
    rw [AnnularSplit.component₂_isExt h, AnnularSplit.split_isExt h]
    exact ⟨Or.inr, fun hx => hx.resolve_left fun he =>
      x.property (sP_sameCycle A.deleted g (cls_self _ _ _) he)⟩

variable (P : SplitPiece A g)

/-- Vertex equality in the component implies equality in the original annulus. -/
theorem vertex_to_annulus (h : AnnularSplit.SplitData A.deleted g) {x y}
    (hv : P.carrier.vertex.SameCycle x y) : A.origin x.val.val = A.origin y.val.val := by
  let : Fintype A.Dart := Fintype.ofFinite _
  exact Quotient.sound ((A.deleted_vertex _ _).mp
    (AnnularSplit.split_vertex_imp h ((P.vertex_cycle x y).mp hv)))

/-- Old faces off the contour are retained unchanged in their component. -/
theorem face_size (h : AnnularSplit.SplitData A.deleted g) (x : {x // P.support x})
    (hx : ¬ P.carrier.IsExt x) : Nat.card {y // P.carrier.face.SameCycle x y} =
      {d | A.leftFace d = A.leftFace x.val.val}.ncard := by
  let : Fintype A.Dart := Fintype.ofFinite _
  have hn : ¬ A.deleted.IsExt x.val := fun he => hx ((P.external x).mpr he)
  rw [← A.deleted_face_size x.val hn]
  have hc (y : {y // P.support y}) :
      P.carrier.face.SameCycle x y ↔ A.deleted.face.SameCycle x.val y.val :=
    (P.face_cycle x y).trans (AnnularSplit.split_face_outside h hn y.val)
  have hc' (y : A.Remaining) (hy : A.deleted.face.SameCycle x.val y) : P.support y :=
    P.face_closed _ _ x.property ((AnnularSplit.split_face_outside h hn y).mpr hy)
  refine Nat.card_congr
    { toFun := fun y => ⟨y.val.val, (hc y.val).mp y.property⟩
      invFun := fun y => ⟨⟨y.val, hc' y.val y.property⟩, (hc _).mpr y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem root_support_iff (h : AnnularSplit.SplitData A.deleted g)
    (x : A.Remaining) (hx : A.leftFace x.val = A.externalFace) :
    P.support x ↔ P.support A.remainingOuterRoot := by
  let : Fintype A.Dart := Fintype.ofFinite _
  let y := A.deleted.edge A.remainingOuterRoot
  have hy : A.leftFace y.val = A.externalFace := rfl
  have hx' : A.deleted.face.SameCycle y x := (A.deletedOuter_ext x).mpr hx
  have hh := (AnnularSplit.split_face_outside h (A.outer_not_deleted_ext _ hy) x).mpr hx'
  constructor
  · intro hs
    have hs' := P.face_closed _ _ hs hh.symm
    let d : {d // P.support d} := ⟨y, hs'⟩
    have hval := P.edge_val d
    change (P.carrier.edge d).val = A.deleted.edge (A.deleted.edge A.remainingOuterRoot) at hval
    rw [A.deleted_valid.1] at hval
    exact hval ▸ (P.carrier.edge d).property
  · intro hs
    let d : {d // P.support d} := ⟨A.remainingOuterRoot, hs⟩
    have hval : (P.carrier.edge d).val = y := P.edge_val d
    exact P.face_closed _ _ (hval ▸ (P.carrier.edge d).property) hh

/-- The component without the old outer face is a disk. -/
noncomputable def disk (h : AnnularSplit.SplitData A.deleted g)
    (ho : ¬ P.support A.remainingOuterRoot) : Triangulation := by
  let : Finite {x // P.support x} := inferInstance
  refine RootStep.realize P.carrier P.valid P.simple ((P.carrier.tri_iff).mpr ?_)
  intro x hx
  have hno : A.leftFace x.val.val ≠ A.externalFace :=
    fun he => ho ((P.root_support_iff h x.val he).mp x.property)
  have hni : A.leftFace x.val.val ≠ A.innerFace := by
    intro he
    exact hx ((P.external x).mpr ((A.deleted_ext x.val).mpr (Or.inl (Quotient.exact he).symm)))
  exact (P.face_size h x hx).trans (A.triangle _ hno hni)

/-- Reroot the component containing the old outer root. -/
def outerCarrier (ho : P.support A.remainingOuterRoot) : AMap {x // P.support x} :=
  ⟨P.carrier.edge, P.carrier.vertex, ⟨A.remainingOuterRoot, ho⟩⟩

/-- On the surviving component, the outer-face test is the original test. -/
theorem outer_iff (h : AnnularSplit.SplitData A.deleted g)
    (ho : P.support A.remainingOuterRoot) (x : {x // P.support x}) :
    (P.outerCarrier ho).IsExt x ↔ A.leftFace x.val.val = A.externalFace := by
  let : Fintype A.Dart := Fintype.ofFinite _
  let y := A.deleted.edge A.remainingOuterRoot
  have hy : A.leftFace y.val = A.externalFace := rfl
  change P.carrier.face.SameCycle (P.carrier.edge ⟨A.remainingOuterRoot, ho⟩) x ↔ _
  rw [P.face_cycle, P.edge_val]
  exact (AnnularSplit.split_face_outside h (A.outer_not_deleted_ext _ hy) x.val).trans
    (A.deletedOuter_ext x.val)

theorem inner_origin (h : AnnularSplit.SplitData A.deleted g)
    (x : {x // P.support x}) (hx : P.carrier.IsExt x) :
    A.origin x.val.val ∈ A.innerBoundaryVertices := by
  by_cases ht : x.val = A.deleted.t2
  · have hs : A.origin A.deleted.t2.val = A.origin g.val :=
      Quotient.sound ((A.deleted_vertex _ _).mp h.sc)
    rw [ht, hs]
    exact A.old_inner_of_ext_ne_t2 h.ext h.ne
  · exact A.old_inner_of_ext_ne_t2 ((P.external x).mp hx) ht

/-- Realize the surviving component with the old outer root and the canonical
inner root selected by the split. -/
noncomputable def annulus (h : AnnularSplit.SplitData A.deleted g)
    (ho : P.support A.remainingOuterRoot) : Annulus := by
  let M := RootStep.realizeMap (P.outerCarrier ho) P.valid
  have hext (x : {x // P.support x}) :
      M.leftFace x = M.externalFace ↔ A.leftFace x.val.val = A.externalFace :=
    (show M.leftFace x = M.externalFace ↔ (P.outerCarrier ho).IsExt x from
      ⟨fun he => (Quotient.exact he).symm, fun he => Quotient.sound he.symm⟩).trans
      (P.outer_iff h ho x)
  have hin (x : {x // P.support x}) :
      M.leftFace x = M.leftFace (M.edge P.carrier.root) ↔ P.carrier.IsExt x :=
    ⟨fun he => (Quotient.exact he).symm, fun he => Quotient.sound he.symm⟩
  refine ⟨M, ?_, P.carrier.root, ?_, ?_, ?_, ?_⟩
  · let : Finite M.Dart := inferInstanceAs (Finite {x // P.support x})
    refine ⟨inferInstance, ?_⟩
    have hu := P.valid.2.2.2
    change 2 * (Nat.card M.Vertex + Nat.card M.Face) = Nat.card M.Dart + 4 at hu
    rw [PeelingD2.card_dart] at hu
    omega
  · apply Set.disjoint_left.mpr
    rintro v ⟨x, rfl, hx⟩ ⟨y, hy, hv⟩
    have he := P.vertex_to_annulus h (Quotient.exact hv)
    exact Set.disjoint_left.mp A.disjoint ⟨x.val.val, he.symm, (hext x).mp hx⟩
      (P.inner_origin h y ((hin y).mp hy))
  · intro x hx y hy hv
    exact Subtype.ext (Subtype.ext (A.outerSimple ((hext x).mp hx) ((hext y).mp hy)
      (P.vertex_to_annulus h (Quotient.exact hv))))
  · intro x hx y hy hv
    exact (AMap.simple_iff _).mp P.simple x y ((hin x).mp hx) ((hin y).mp hy)
      (Quotient.exact hv)
  · intro F hno hni
    obtain ⟨x, rfl⟩ := Quotient.exists_rep F
    have hx : ¬ P.carrier.IsExt x := fun he => hni ((hin x).mpr he)
    have he₁ : A.leftFace x.val.val ≠ A.externalFace := fun he => hno ((hext x).mpr he)
    have he₂ : A.leftFace x.val.val ≠ A.innerFace := fun he =>
      hx ((P.external x).mpr ((A.deleted_ext x.val).mpr (Or.inl (Quotient.exact he).symm)))
    rw [← A.triangle _ he₁ he₂, ← P.face_size h x hx]
    exact Nat.card_congr (Equiv.subtypeEquivRight
      (fun _ => ⟨fun he => (Quotient.exact he).symm, fun he => Quotient.sound he.symm⟩))

theorem annulus_innerPerimeter (h : AnnularSplit.SplitData A.deleted g)
    (ho : P.support A.remainingOuterRoot) :
    (P.annulus h ho).innerPerimeter = P.carrier.perim := by
  apply Nat.card_congr (Equiv.subtypeEquivRight _)
  intro x
  exact ⟨fun he => (Quotient.exact he).symm, fun he => Quotient.sound he.symm⟩

theorem annulus_perimeter (h : AnnularSplit.SplitData A.deleted g)
    (ho : P.support A.remainingOuterRoot) :
    (P.annulus h ho).perimeter = A.perimeter := by
  have he (x : {x // P.support x}) :
      (P.annulus h ho).leftFace x = (P.annulus h ho).externalFace ↔
        A.leftFace x.val.val = A.externalFace :=
    (show (P.annulus h ho).leftFace x = (P.annulus h ho).externalFace ↔
      (P.outerCarrier ho).IsExt x from
        ⟨fun hs => (Quotient.exact hs).symm, fun hs => Quotient.sound hs.symm⟩).trans
      (P.outer_iff h ho x)
  let lift (x : {d // A.leftFace d = A.externalFace}) : {x // P.support x} :=
    let y : A.Remaining := ⟨x.val, A.outer_survives x.val x.property⟩
    ⟨y, (P.root_support_iff h y x.property).mpr ho⟩
  apply Nat.card_congr
  exact
    { toFun := fun x => ⟨x.val.val.val, (he x.val).mp x.property⟩
      invFun := fun x => ⟨lift x, (he _).mpr x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem disk_perimeter (h : AnnularSplit.SplitData A.deleted g)
    (ho : ¬ P.support A.remainingOuterRoot) :
    (P.disk h ho).perimeter = P.carrier.perim := by
  rw [← RootStep.carrier_perim (P.disk h ho).toRootedMap]
  rfl

theorem disk_vertices (h : AnnularSplit.SplitData A.deleted g)
    (ho : ¬ P.support A.remainingOuterRoot) :
    Nat.card (OrbitClass P.carrier.vertex) = (P.disk h ho).innerVertices + P.carrier.perim := by
  have hc := P.carrier.card_vertex_eq P.simple
  have hi := RootStep.carrier_inner (P.disk h ho).toRootedMap
  change P.carrier.inner = (P.disk h ho).innerVertices at hi
  rwa [hi] at hc

theorem annulus_vertices (h : AnnularSplit.SplitData A.deleted g)
    (ho : P.support A.remainingOuterRoot) :
    Nat.card (OrbitClass P.carrier.vertex) = (P.annulus h ho).volume +
      P.carrier.perim + A.perimeter := by
  have hc := (P.annulus h ho).card_vertices
  rw [P.annulus_perimeter, P.annulus_innerPerimeter] at hc
  change Nat.card (OrbitClass P.carrier.vertex) = _ at hc
  omega

end SplitPiece
variable (h : AnnularSplit.SplitData A.deleted g)

/-- The two new perimeters sum to one more than the original inner perimeter. -/
theorem split_perimeters :
    (SplitPiece.first h).carrier.perim + (SplitPiece.second h).carrier.perim =
      A.innerPerimeter + 1 := by
  let : Fintype A.Dart := Fintype.ofFinite _
  exact (AnnularSplit.split_perim h).trans A.deleted_perim

theorem split_vertices :
    Nat.card (OrbitClass (SplitPiece.first h).carrier.vertex) +
      Nat.card (OrbitClass (SplitPiece.second h).carrier.vertex) = Nat.card A.Vertex + 1 := by
  let : Fintype A.Dart := Fintype.ofFinite _
  have hs := card_orbit_split (splitV A.deleted g) (sP A.deleted g) (sP_vertex A.deleted g)
  change Nat.card (OrbitClass (splitV A.deleted g)) =
    Nat.card (OrbitClass (SplitPiece.first h).carrier.vertex) +
    Nat.card (OrbitClass (SplitPiece.second h).carrier.vertex) at hs
  have hdel : Nat.card (OrbitClass A.deleted.vertex) = Nat.card A.Vertex :=
    del_card_vertex A.innerDeleteHyp
  rw [AnnularSplit.split_card_vertex h, hdel] at hs
  exact hs.symm

/-- If the left child contains the outer boundary, its volume plus the volume of
the right disk equals the original volume. -/
theorem split_volume_first (ho : (SplitPiece.first h).support A.remainingOuterRoot) :
    ((SplitPiece.first h).annulus h ho).volume +
      ((SplitPiece.second h).disk h (fun hn => hn ho)).innerVertices = A.volume := by
  have hv := split_vertices h
  rw [SplitPiece.annulus_vertices (SplitPiece.first h) h ho,
    SplitPiece.disk_vertices (SplitPiece.second h) h (fun hn => hn ho)] at hv
  have hp := split_perimeters h
  have hc := A.card_vertices
  omega

/-- If the right child contains the outer boundary, the disk and annular volumes
again sum to the original volume. -/
theorem split_volume_second (ho : (SplitPiece.second h).support A.remainingOuterRoot) :
    ((SplitPiece.first h).disk h ho).innerVertices +
      ((SplitPiece.second h).annulus h ho).volume = A.volume := by
  have hv := split_vertices h
  rw [SplitPiece.disk_vertices (SplitPiece.first h) h ho,
    SplitPiece.annulus_vertices (SplitPiece.second h) h ho] at hv
  have hp := split_perimeters h
  have hc := A.card_vertices
  omega

/-- Each child has strictly fewer darts than the original annulus. -/
theorem split_darts_lt (P : SplitPiece A g) :
    Nat.card {x // P.support x} < Nat.card A.Dart := by
  have hD := Nat.card_congr (delE A.innerDeleteHyp)
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hD
  have hle := Nat.card_le_card_of_injective (fun x : {x // P.support x} => x.val)
    Subtype.val_injective
  change Nat.card A.Remaining + 2 = Nat.card A.Dart at hD
  omega

end StageB.Corollary26.Annulus
end PlanarMapsGrowthFragmentations
