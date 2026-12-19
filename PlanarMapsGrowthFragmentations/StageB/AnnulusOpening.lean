/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.AnnulusPeel
public import PlanarMapsGrowthFragmentations.StageB.AnnulusCounting

/-!
# Opening a terminal annular peeling step

The old outer face is unchanged by root-edge deletion. At first contact it meets
the new inner contour at the third vertex of the peeled triangle alone.
-/

@[expose] public section

open Set Equiv Equiv.Perm BGW.RandomMaps PercolationLooptrees.Peeling
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace StageB.Corollary26.Annulus

variable (A : Annulus)

/-- The dart type after deleting the inner root edge. -/
abbrev Remaining := {d // dP A.innerCarrier d}

private noncomputable local instance : Fintype A.Dart := Fintype.ofFinite _
private noncomputable local instance : Fintype A.Remaining := Fintype.ofFinite _

/-- The deletion merges the peeled triangle with the inner face. -/
noncomputable def deleted : AMap A.Remaining := del A.innerDeleteHyp

/-- The third dart of the peeled triangle survives root-edge deletion. -/
theorem deleted_t2_val : A.deleted.t2.val = A.face (A.face A.innerRoot) :=
  congrArg Subtype.val (del_t2 A.innerDeleteHyp)

theorem deleted_t1_val : A.deleted.t1.val = A.face A.innerRoot :=
  congrArg Subtype.val (del_t1 A.innerDeleteHyp)

theorem deleted_valid : A.deleted.Valid := del_valid A.innerDeleteHyp A.innerCarrier_valid

private theorem deleted_t12 : A.deleted.t1 ≠ A.deleted.t2 := del_t12 A.innerDeleteHyp

-- The package states the re-insertion isomorphism existentially. Keep its explicit
-- dart equivalence here so that the original outer root can be tracked.
theorem delE_commutes {D : Type} [DecidableEq D] {M : AMap D} (h : DelHyp M) :
    (∀ d, delE h ((ins (del h)).edge d) = M.edge (delE h d)) ∧
    (∀ d, delE h ((ins (del h)).vertex d) = M.vertex (delE h d)) := by
  have hE : ∀ y, delE h (Perm.sumCongr (del h).vertex 1 y) = delV M (delE h y) := by
    rintro (d | b)
    · rfl
    · cases b
      · exact (delV_A h).symm
      · exact (delV_R h).symm
  have hR : delE h (Sum.inr true) = M.root := rfl
  have hA : delE h (Sum.inr false) = M.edge M.root := rfl
  have hT1 : delE h (Sum.inl (del h).t1) = M.face M.root := by rw [del_t1]; rfl
  have hX : delE h (insX (del h)) = M.vertex M.root := by
    rw [insX_eq, equiv_swap, hA, hT1]
    change Equiv.swap _ _ ((del h).face (del h).t2).1 = _
    rw [del_face_t2_val, Equiv.swap_apply_self]
  constructor
  · rintro (d | b)
    · rfl
    · cases b
      · exact (h.inv M.root).symm
      · rfl
  · intro y
    simp only [ins, ins0, Perm.mul_apply]
    rw [equiv_swap, equiv_swap, hE, hR, hX, hA, hT1]
    simp only [delV, Perm.mul_apply, Equiv.swap_apply_self]

theorem deleted_vertex (x y : A.Remaining) :
    A.deleted.vertex.SameCycle x y ↔ A.vertex.SameCycle x.val y.val := by
  have h := conj_sameCycle (delE A.innerDeleteHyp) (delE_commutes A.innerDeleteHyp).2
    (x := Sum.inl x) (y := Sum.inl y)
  change A.vertex.SameCycle x.val y.val ↔
    (ins A.deleted).vertex.SameCycle (Sum.inl x) (Sum.inl y) at h
  exact (ins_vertex_inl x y).symm.trans h.symm

private theorem insert_face_transport (x y : A.Remaining) :
    ((ins A.deleted).face.SameCycle (Sum.inl x) (Sum.inl y)) ↔
      A.face.SameCycle x.val y.val := by
  have h := delE_commutes A.innerDeleteHyp
  exact (conj_sameCycle (delE A.innerDeleteHyp) (iso_face h.1 h.2)).symm

theorem deleted_ext (x : A.Remaining) :
    A.deleted.IsExt x ↔ A.innerCarrier.IsExt x.val ∨ x = A.deleted.t1 ∨ x = A.deleted.t2 := by
  have h : (ins A.deleted).IsExt (Sum.inl x) ↔ A.innerCarrier.IsExt x.val := by
    have hc := delE_commutes A.innerDeleteHyp
    exact (conj_sameCycle (delE A.innerDeleteHyp) (iso_face hc.1 hc.2)
      (x := Sum.inr false) (y := Sum.inl x)).symm
  rw [← h, ins_isExt A.deleted_t12]
  simp only [Sum.inl_ne_inr, false_or, Sum.inl.injEq]
  by_cases h₁ : x = A.deleted.t1
  · simp [h₁, A.deleted.isExt_t1]
  by_cases h₂ : x = A.deleted.t2
  · simp [h₂, A.deleted.isExt_t2]
  simp [h₁, h₂]

theorem deleted_face (x y : A.Remaining) (hx : ¬ A.deleted.IsExt x) :
    A.deleted.face.SameCycle x y ↔ A.face.SameCycle x.val y.val := by
  rw [← A.insert_face_transport, ins_face_inl A.deleted_t12 hx]
  simp

theorem outer_not_deleted_ext (x : A.Remaining)
    (hx : A.leftFace x.val = A.externalFace) : ¬ A.deleted.IsExt x := by
  intro h
  rcases (A.deleted_ext x).mp h with h | rfl | rfl
  · exact A.externalFace_ne_innerFace (hx.symm.trans (Quotient.sound h.symm))
  · exact A.innerRoot_not_outer ((PeelingD2.leftFace_face A.innerRoot).symm.trans
      (A.deleted_t1_val ▸ hx))
  · exact A.innerRoot_not_outer (((PeelingD2.leftFace_face (A.face A.innerRoot)).trans
      (PeelingD2.leftFace_face A.innerRoot)).symm.trans (A.deleted_t2_val ▸ hx))

/-- First contact means that the corner reached from the inner root is at an outer
boundary vertex. The witness indexes that vertex from the old outer face. -/
structure FirstContact where
  outerCorner : A.Remaining
  outer : A.leftFace outerCorner.val = A.externalFace
  sameVertex : A.vertex.SameCycle A.deleted.t2.val outerCorner.val

theorem deleted_ext_inner_vertex {x : A.Remaining} (hx : A.deleted.IsExt x)
    (ht : x ≠ A.deleted.t2) : A.origin x.val ∈ A.boundaryVerticesᶜ := by
  apply Set.disjoint_left.mp A.disjoint.symm
  rcases (A.deleted_ext x).mp hx with h | rfl | h
  · exact ⟨x.val, Quotient.sound h.symm, rfl⟩
  · refine ⟨A.edge A.innerRoot, rfl, ?_⟩
    rw [A.deleted_t1_val]
    change A.origin (A.edge A.innerRoot) = A.origin (A.vertex (A.edge A.innerRoot))
    exact Quotient.sound (sc_step _ _)
  · exact (ht h).elim

theorem cut_face_left (h : A.FirstContact) :
    ¬ A.deleted.face.SameCycle A.deleted.t2 h.outerCorner := by
  intro hc
  exact A.outer_not_deleted_ext _ h.outer hc

private theorem onOuter_iff (h : A.FirstContact) (x : A.Remaining) :
    A.deleted.face.SameCycle h.outerCorner x ↔ A.leftFace x.val = A.externalFace := by
  rw [A.deleted_face _ _ (A.outer_not_deleted_ext _ h.outer), ← h.outer]
  exact ⟨fun hs => Quotient.sound hs.symm, fun hs => (Quotient.exact hs).symm⟩

theorem cut_touch (h : A.FirstContact) (x y : A.Remaining)
    (hx : A.deleted.IsExt x) (hy : A.deleted.face.SameCycle h.outerCorner y)
    (hxy : A.deleted.vertex.SameCycle x y) : x = A.deleted.t2 ∧ y = h.outerCorner := by
  have hv : A.origin x.val = A.origin y.val := Quotient.sound ((A.deleted_vertex x y).mp hxy)
  have hy' := (A.onOuter_iff h y).mp hy
  have hxt : x = A.deleted.t2 := by
    by_contra ht
    exact A.deleted_ext_inner_vertex hx ht ⟨y.val, hv.symm, hy'⟩
  subst x
  have hw : A.origin A.deleted.t2.val = A.origin h.outerCorner.val :=
    Quotient.sound h.sameVertex
  exact ⟨rfl, Subtype.ext (A.outerSimple hy' h.outer (hv.symm.trans hw))⟩

theorem cut_inner_simple (h : A.FirstContact) (x y : A.Remaining)
    (hx : A.deleted.IsExt x) (hy : A.deleted.IsExt y)
    (hxy : A.deleted.vertex.SameCycle x y) : x = y := by
  by_cases hxt : x = A.deleted.t2
  · subst x
    exact ((A.cut_touch h y h.outerCorner hy (SameCycle.refl _ _)
      (hxy.symm.trans ((A.deleted_vertex _ _).mpr h.sameVertex))).1).symm
  by_cases hyt : y = A.deleted.t2
  · subst y
    exact (A.cut_touch h x h.outerCorner hx (SameCycle.refl _ _)
      (hxy.trans ((A.deleted_vertex _ _).mpr h.sameVertex))).1
  exact del_inj A.innerDeleteHyp A.innerCarrier_simple x y hx hy hxt hyt hxy

theorem cut_outer_simple (h : A.FirstContact) (x y : A.Remaining)
    (hx : A.deleted.face.SameCycle h.outerCorner x) (hy : A.deleted.face.SameCycle h.outerCorner y)
    (hv : A.deleted.vertex.SameCycle x y) : x = y :=
  Subtype.ext (A.outerSimple ((A.onOuter_iff h x).mp hx) ((A.onOuter_iff h y).mp hy)
    (Quotient.sound ((A.deleted_vertex x y).mp hv)))

theorem deleted_face_size (x : A.Remaining) (hx : ¬ A.deleted.IsExt x) :
    Nat.card {y // A.deleted.face.SameCycle x y} =
      {d | A.leftFace d = A.leftFace x.val}.ncard := by
  have hc := delE_commutes A.innerDeleteHyp
  have he : ∀ z, A.leftFace (delE A.innerDeleteHyp z) = A.leftFace x.val ↔
      (ins A.deleted).face.SameCycle (Sum.inl x) z := by
    intro z
    have hh := conj_sameCycle (delE A.innerDeleteHyp) (iso_face hc.1 hc.2)
      (x := Sum.inl x) (y := z)
    exact ⟨fun h => hh.mp (Quotient.exact h).symm, fun h => Quotient.sound (hh.mpr h).symm⟩
  rw [← card_inl_class (β := Bool) (fun y => A.deleted.face.SameCycle x y)]
  exact Nat.card_congr
    ((Equiv.subtypeEquivRight (fun z => (ins_face_inl A.deleted_t12 hx z).symm)).trans
      ((delE A.innerDeleteHyp).subtypeEquiv fun z => (he z).symm))

theorem cut_tri (h : A.FirstContact) (x : A.Remaining) (hx : ¬ A.deleted.IsExt x)
    (ho : ¬ A.deleted.face.SameCycle h.outerCorner x) :
    Nat.card {y // A.deleted.face.SameCycle x y} = 3 := by
  rw [A.deleted_face_size x hx]
  exact A.triangle _ (fun h' => ho ((A.onOuter_iff h _).mpr h'))
    (fun h' => hx ((A.deleted_ext x).mpr (Or.inl (Quotient.exact h').symm)))

/-- The disk obtained by deleting the inner root edge and opening the first contact. -/
noncomputable def openContact (h : A.FirstContact) : Triangulation := by
  letI : Fintype A.Remaining := Fintype.ofFinite _
  exact cutContact_disk A.deleted A.deleted_valid ((A.deleted_vertex _ _).mpr h.sameVertex)
    (A.cut_face_left h) (A.cut_inner_simple h) (A.cut_outer_simple h) (A.cut_touch h) (A.cut_tri h)

theorem outer_survives (d : A.Dart) (hd : A.leftFace d = A.externalFace) :
    dP A.innerCarrier d := by
  refine ⟨?_, ?_⟩
  · intro he
    change d = A.innerRoot at he
    exact A.innerRoot_not_outer (he ▸ hd)
  · intro he
    change d = A.edge A.innerRoot at he
    exact A.externalFace_ne_innerFace (hd.symm.trans (congrArg A.leftFace he))

theorem deleted_outer_size (h : A.FirstContact) :
    {d | A.deleted.face.SameCycle h.outerCorner d}.ncard = A.perimeter := by
  apply Nat.card_congr
  refine
    { toFun := fun x => ⟨x.val.val, (A.onOuter_iff h x.val).mp x.property⟩
      invFun := fun x => ⟨⟨x.val, A.outer_survives x.val x.property⟩,
        (A.onOuter_iff h ⟨x.val, A.outer_survives x.val x.property⟩).mpr x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The opened polygon has the old outer boundary and the enlarged inner boundary. -/
theorem openContact_perimeter (h : A.FirstContact) :
    (A.openContact h).perimeter = A.innerPerimeter + A.perimeter + 1 := by
  rw [← RootStep.carrier_perim (A.openContact h).toRootedMap]
  change (cutContact A.deleted A.deleted.t2 h.outerCorner).perim = _
  rw [cutContact_perim A.deleted (A.cut_face_left h),
    A.deleted_outer_size h]
  have hdel : A.deleted.perim = A.innerCarrier.perim + 1 := del_perim A.innerDeleteHyp
  rw [hdel]
  have hin : A.innerCarrier.perim = A.innerPerimeter := by
    exact Nat.card_congr (Equiv.subtypeEquivRight
      (fun _ => ⟨fun hs => Quotient.sound hs.symm, fun hs => (Quotient.exact hs).symm⟩))
  rw [hin]
  omega

/-- At first contact one edge is deleted, the contact vertex splits, and three
faces (the two boundary faces and the peeled triangle) become one. -/
theorem openContact_euler_counts (h : A.FirstContact) :
    Nat.card (A.openContact h).Vertex = Nat.card A.Vertex + 1 ∧
    Nat.card (A.openContact h).Edge + 1 = Nat.card A.Edge ∧
    Nat.card (A.openContact h).Face + 2 = Nat.card A.Face := by
  have hc := cutContact_counts A.deleted ((A.deleted_vertex _ _).mpr h.sameVertex)
    (A.cut_face_left h)
  have hv := del_card_vertex A.innerDeleteHyp
  have hf := (ins_del_aiso A.innerDeleteHyp).card_face
  rw [ins_card_face (del_t12 A.innerDeleteHyp)] at hf
  have hd := Nat.card_congr (delE A.innerDeleteHyp)
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hd
  change Nat.card A.Remaining + 2 = Nat.card A.Dart at hd
  have he₁ : Nat.card A.Dart = 2 * Nat.card A.Edge := PeelingD2.card_dart A.toRootedMap
  let U := (A.openContact h).toRootedMap
  let : Finite U.Dart := inferInstanceAs (Finite A.Remaining)
  have he₂ := PeelingD2.card_dart U
  change Nat.card A.Remaining = 2 * Nat.card U.Edge at he₂
  change Nat.card U.Vertex = Nat.card (OrbitClass A.deleted.vertex) + 1 ∧
    Nat.card U.Face + 1 = Nat.card (OrbitClass A.deleted.face) at hc
  change Nat.card (OrbitClass A.deleted.vertex) = Nat.card A.Vertex at hv
  change Nat.card (OrbitClass A.deleted.face) + 1 = Nat.card A.Face at hf
  change Nat.card U.Vertex = Nat.card A.Vertex + 1 ∧
    Nat.card U.Edge + 1 = Nat.card A.Edge ∧ Nat.card U.Face + 2 = Nat.card A.Face
  exact ⟨by omega, by omega, by omega⟩

/-- Opening at first contact preserves the number of vertices away from the boundary. -/
theorem openContact_volume (h : A.FirstContact) :
    (A.openContact h).innerVertices = A.volume := by
  let T := A.openContact h
  let : Finite T.Dart := inferInstanceAs (Finite A.Remaining)
  have hc := (RootStep.carrier T.toRootedMap).card_vertex_eq
    ((RootStep.carrier_simple T.toRootedMap).mpr T.simple)
  rw [RootStep.carrier_inner, RootStep.carrier_perim] at hc
  change Nat.card T.Vertex = T.innerVertices + T.perimeter at hc
  have hv : Nat.card T.Vertex = Nat.card A.Vertex + 1 := (A.openContact_euler_counts h).1
  have hp : T.perimeter = A.innerPerimeter + A.perimeter + 1 := A.openContact_perimeter h
  have ha := A.card_vertices
  change T.innerVertices = A.volume
  omega

/-- The enlarged inner boundary has one more dart after revealing the triangle. -/
theorem deleted_perim : A.deleted.perim = A.innerPerimeter + 1 := by
  have hc : A.innerCarrier.perim = A.innerPerimeter :=
    Nat.card_congr (Equiv.subtypeEquivRight
      (fun _ => ⟨fun hs => Quotient.sound hs.symm, fun hs => (Quotient.exact hs).symm⟩))
  exact (del_perim A.innerDeleteHyp).trans (congrArg (· + 1) hc)

/-- The second cut corner is recovered from the rooted opened disk and the old
inner perimeter. -/
theorem openContact_corner (h : A.FirstContact) :
    (((A.openContact h).face ^ (A.innerPerimeter + 1)) A.deleted.t2 : A.Remaining) =
      h.outerCorner := by
  have hc := cutContact_second_corner A.deleted (A.cut_face_left h)
  change ((cutContact A.deleted A.deleted.t2 h.outerCorner).face ^ A.deleted.perim)
    A.deleted.t2 = h.outerCorner at hc
  rw [A.deleted_perim] at hc
  exact hc

/-- The surviving outer root dart, oriented with the outer face on its right. -/
def remainingOuterRoot : A.Remaining := by
  have hd := A.outer_survives (A.edge A.root) rfl
  exact ⟨A.root, (dP_edge A.innerDeleteHyp A.root).mp hd⟩

theorem remainingOuterReverse (h : A.FirstContact) :
    A.deleted.face.SameCycle h.outerCorner (A.deleted.edge A.remainingOuterRoot) :=
  (A.onOuter_iff h _).mpr rfl

/-- The old outer root is specified by one index around the original outer face. -/
noncomputable def openContact_index (h : A.FirstContact) : Fin A.perimeter := by
  have hp := (card_cycle A.deleted.face h.outerCorner).symm.trans (A.deleted_outer_size h)
  exact (finCongr hp) ((cycleIndexEquiv A.deleted.face h.outerCorner).symm
    ⟨A.deleted.edge A.remainingOuterRoot, A.remainingOuterReverse h⟩)

theorem openContact_index_spec (h : A.FirstContact) :
    (A.deleted.face ^ (A.openContact_index h).val) h.outerCorner =
      A.deleted.edge A.remainingOuterRoot := by
  have hh := (cycleIndexEquiv A.deleted.face h.outerCorner).apply_symm_apply
    ⟨A.deleted.edge A.remainingOuterRoot, A.remainingOuterReverse h⟩
  exact congrArg Subtype.val hh

theorem ins_commutes {D E : Type} [DecidableEq D] [DecidableEq E]
    {M : AMap D} {N : AMap E} (e : D ≃ E)
    (he : ∀ x, e (M.edge x) = N.edge (e x))
    (hv : ∀ x, e (M.vertex x) = N.vertex (e x))
    (hr : e M.root = N.root) :
    let E' := Equiv.sumCongr e (Equiv.refl Bool)
    (∀ x, E' ((ins M).edge x) = (ins N).edge (E' x)) ∧
      (∀ x, E' ((ins M).vertex x) = (ins N).vertex (E' x)) := by
  have ht2 := iso_t2 he hr
  have ht1 := iso_t1 he hv hr
  let e' : D ⊕ Bool ≃ E ⊕ Bool := Equiv.sumCongr e (Equiv.refl Bool)
  have hs : ∀ y, e' (Perm.sumCongr M.vertex 1 y) = Perm.sumCongr N.vertex 1 (e' y) := by
    rintro (x | b)
    · exact congrArg Sum.inl (hv x)
    · rfl
  have h0 : ∀ y, e' (ins0 M y) = ins0 N (e' y) := by
    intro y
    simp only [ins0, Perm.mul_apply]
    rw [equiv_swap, hs]
    change Equiv.swap (Sum.inr false) (Sum.inl (e M.t1)) _ = _
    rw [ht1]
  have hX : e' (insX M) = insX N := by
    unfold insX
    rw [h0]
    change ins0 N (Sum.inl (e (M.edge M.t2))) = _
    rw [he, ht2]
  change (∀ x, e' ((ins M).edge x) = (ins N).edge (e' x)) ∧
    (∀ x, e' ((ins M).vertex x) = (ins N).vertex (e' x))
  constructor
  · rintro (x | b)
    · exact congrArg Sum.inl (he x)
    · rfl
  · intro y
    simp only [ins, Perm.mul_apply]
    rw [equiv_swap, h0, hX]
    rfl

/-- Re-inserting the inner root edge transports an isomorphism which respects
both boundary roots of the deleted maps. -/
theorem reinsert_iso {A B : Annulus} (f : A.Remaining ≃ B.Remaining)
    (hedge : ∀ x, f (A.deleted.edge x) = B.deleted.edge (f x))
    (hvertex : ∀ x, f (A.deleted.vertex x) = B.deleted.vertex (f x))
    (hroot : f A.deleted.root = B.deleted.root)
    (hmark : f A.remainingOuterRoot = B.remainingOuterRoot) :
    A.Iso B := by
  let E := Equiv.sumCongr f (Equiv.refl Bool)
  let F : A.Dart ≃ B.Dart := (delE A.innerDeleteHyp).symm.trans (E.trans (delE B.innerDeleteHyp))
  have hF (x : A.Remaining ⊕ Bool) : F (delE A.innerDeleteHyp x) = delE B.innerDeleteHyp (E x) :=
    by simp [F]
  have hE := ins_commutes f hedge hvertex hroot
  change (∀ x, E ((ins (del A.innerDeleteHyp)).edge x) =
      (ins (del B.innerDeleteHyp)).edge (E x)) ∧
    (∀ x, E ((ins (del A.innerDeleteHyp)).vertex x) =
      (ins (del B.innerDeleteHyp)).vertex (E x)) at hE
  have hA := delE_commutes A.innerDeleteHyp
  have hB := delE_commutes B.innerDeleteHyp
  refine ⟨⟨F, ?_, ?_, ?_⟩, ?_⟩
  · change F (delE A.innerDeleteHyp (Sum.inl A.remainingOuterRoot)) = B.root
    rw [hF]
    exact congrArg Subtype.val hmark
  · intro x
    obtain ⟨x, rfl⟩ := (delE A.innerDeleteHyp).surjective x
    change F (A.innerCarrier.edge (delE A.innerDeleteHyp x)) =
      B.innerCarrier.edge (F (delE A.innerDeleteHyp x))
    rw [← hA.1, hF, hF, hE.1, hB.1]
  · intro x
    obtain ⟨x, rfl⟩ := (delE A.innerDeleteHyp).surjective x
    change F (A.innerCarrier.vertex (delE A.innerDeleteHyp x)) =
      B.innerCarrier.vertex (F (delE A.innerDeleteHyp x))
    rw [← hA.2, hF, hF, hE.2, hB.2]
  · change F (delE A.innerDeleteHyp (Sum.inr true)) = B.innerRoot
    rw [hF]
    rfl

/-- The opened rooted disk and the outer index determine the original annulus up
to isomorphism. The old inner perimeter specifies where to join the two corners. -/
theorem openContact_iso {A B : Annulus} {a : A.FirstContact} {b : B.FirstContact}
    (hk : A.innerPerimeter = B.innerPerimeter)
    (hi : (A.openContact_index a).val = (B.openContact_index b).val)
    (e : Counting.MapIso (A.openContact a).toRootedMap (B.openContact b).toRootedMap) :
    A.Iso B := by
  let f : A.Remaining ≃ B.Remaining := e.darts
  have hroot : f A.deleted.root = B.deleted.root := e.root
  have hedge (x : A.Remaining) : f (A.deleted.edge x) = B.deleted.edge (f x) := e.edge x
  have hcorner : f A.deleted.t2 = B.deleted.t2 := iso_t2 hedge hroot
  have hcorner' : f a.outerCorner = b.outerCorner := by
    let L := (cutContact A.deleted A.deleted.t2 a.outerCorner).face
    let R := (cutContact B.deleted B.deleted.t2 b.outerCorner).face
    have hc (x : A.Remaining) : f (L x) = R (f x) := e.face x
    have hl : (L ^ (A.innerPerimeter + 1)) A.deleted.t2 = a.outerCorner :=
      A.openContact_corner a
    have hr : (R ^ (B.innerPerimeter + 1)) B.deleted.t2 = b.outerCorner :=
      B.openContact_corner b
    rw [← hl, ← hr, ← hk]
    have hc' := conj_zpow f hc ((A.innerPerimeter + 1 : ℕ) : ℤ) A.deleted.t2
    simpa only [zpow_natCast, hcorner] using hc'
  have hvertex (x : A.Remaining) : f (A.deleted.vertex x) = B.deleted.vertex (f x) := by
    have hc := e.vertex x
    change f (Equiv.swap A.deleted.t2 a.outerCorner (A.deleted.vertex x)) =
      Equiv.swap B.deleted.t2 b.outerCorner (B.deleted.vertex (f x)) at hc
    rw [equiv_swap, hcorner, hcorner'] at hc
    exact (Equiv.swap B.deleted.t2 b.outerCorner).injective hc
  have hmark : f A.remainingOuterRoot = B.remainingOuterRoot := by
    apply B.deleted.edge.injective
    rw [← hedge, ← A.openContact_index_spec a, ← B.openContact_index_spec b, ← hi]
    have hc := conj_zpow f (iso_face hedge hvertex)
      (((A.openContact_index a).val : ℕ) : ℤ) a.outerCorner
    simpa only [zpow_natCast, hcorner'] using hc
  exact reinsert_iso f hedge hvertex hroot hmark

end StageB.Corollary26.Annulus
end PlanarMapsGrowthFragmentations
