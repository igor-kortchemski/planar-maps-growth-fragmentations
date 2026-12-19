/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.AnnulusConeFilling
public import PlanarMapsGrowthFragmentations.StageB.AnnulusSplitChildren

/-!
# The cone rim in an annular split

The outer rim lies entirely in the surviving annular component, where it
retains its cyclic order.
-/

@[expose] public section

open Set Equiv Equiv.Perm PercolationLooptrees.Peeling
open scoped Classical

namespace PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus

open AnnulusCone

noncomputable section

variable {A : Annulus} {g : A.Remaining}
variable (h : AnnularSplit.SplitData A.deleted g) (P : SplitPiece A g)
variable (ho : P.support A.remainingOuterRoot)

include h ho in
theorem SplitPiece.support_deletedRim (d : Rim A.deletedConeBase) : P.support d.val := by
  have : Fintype A.Remaining := Fintype.ofFinite _
  have hr : P.support (A.deleted.edge A.remainingOuterRoot) := by
    rw [← P.edge_val ⟨A.remainingOuterRoot, ho⟩]
    exact (P.carrier.edge ⟨A.remainingOuterRoot, ho⟩).property
  have hroot : A.leftFace (A.deleted.edge A.remainingOuterRoot).val = A.externalFace := rfl
  have hd : A.leftFace d.val.val = A.externalFace :=
    (A.coneBase_hole _).mp ((A.deletedConeBase_hole _).mp d.property)
  have he := (A.deletedOuter_ext d.val).mpr hd
  change A.deleted.face.SameCycle (A.deleted.edge A.remainingOuterRoot) d.val at he
  exact P.face_closed _ _ hr
    ((AnnularSplit.split_face_outside h (A.outer_not_deleted_ext _ hroot) _).mpr he)

theorem SplitPiece.hole_coneBase_iff (d : (P.annulus h ho).Dart) :
    Hole (P.annulus h ho).coneBase d ↔ Hole A.deletedConeBase d.val := by
  change (P.outerCarrier ho).IsExt d ↔ _
  exact (P.outer_iff h ho d).trans (A.deletedOuter_ext _).symm

/-- Restriction to the surviving component is bijective on the outer corners. -/
def SplitPiece.rimEquiv : Rim (P.annulus h ho).coneBase ≃ Rim A.deletedConeBase where
  toFun d := ⟨d.val.val, (P.hole_coneBase_iff h ho d.val).mp d.property⟩
  invFun d :=
    ⟨⟨d.val, P.support_deletedRim h ho d⟩, (P.hole_coneBase_iff h ho _).mpr d.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem SplitPiece.split_face_val (d : (P.annulus h ho).Dart)
    (hd : Hole (P.annulus h ho).coneBase d) :
    ((P.annulus h ho).face d).val = A.deleted.face d.val := by
  have houter := (P.outer_iff h ho d).mp hd
  have hnot := A.outer_not_deleted_ext _ houter
  have hface := (A.deleted.isExt_face_iff d.val).not.mpr hnot
  have h₁ : A.deleted.face d.val ≠ A.deleted.t2 := fun hd => hface (hd ▸ A.deleted.isExt_t2)
  have h₂ : A.deleted.face d.val ≠ g := fun hd => hface (by rw [hd]; exact h.ext)
  let d' : {x // P.support x} := d
  change (P.carrier.vertex (P.carrier.edge d')).val = _
  rw [P.vertex_val, P.edge_val]
  exact Equiv.swap_apply_of_ne_of_ne h₁ h₂

theorem SplitPiece.rimEquiv_face (d : Rim (P.annulus h ho).coneBase) :
    P.rimEquiv h ho (rimFace (P.annulus h ho).coneBase d) =
      rimFace A.deletedConeBase (P.rimEquiv h ho d) :=
  Subtype.ext (P.split_face_val h ho d.val d.property)

include h in
private theorem split_swap_hole (d : A.Remaining) :
    Hole A.deletedConeBase (Equiv.swap A.deleted.t2 g d) ↔ Hole A.deletedConeBase d := by
  have ho' (x : A.Remaining) (hx : A.deleted.IsExt x) : ¬ Hole A.deletedConeBase x :=
    fun he => A.outer_not_deleted_ext _ ((A.deletedOuter_ext _).mp he) hx
  by_cases h₁ : d = A.deleted.t2
  · subst d
    rw [Equiv.swap_apply_left]
    exact iff_of_false (ho' _ h.ext) (ho' _ A.deleted.isExt_t2)
  by_cases h₂ : d = g
  · subst d
    rw [Equiv.swap_apply_right]
    exact iff_of_false (ho' _ A.deleted.isExt_t2) (ho' _ h.ext)
  rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]

/-- Inclusion of the coned H1 child into the coned deletion carrier. -/
def SplitPiece.embedCone : (P.annulus h ho).ConeDart → Filled A.deletedConeBase :=
  Sum.elim (Sum.elim (fun d => old A.deletedConeBase d.val)
      (spoke A.deletedConeBase ∘ P.rimEquiv h ho))
    (centre A.deletedConeBase ∘ P.rimEquiv h ho)

theorem SplitPiece.embedCone_edge (d : (P.annulus h ho).ConeDart) :
    P.embedCone h ho ((P.annulus h ho).coneDiskCarrier.edge d) =
      (cone A.deletedConeBase).edge (P.embedCone h ho d) := by
  rcases d with (d | d) | d
  · exact congrArg (old A.deletedConeBase) (P.edge_val d)
  · rfl
  · rfl

/-- On the surviving component, the only change in the vertex rotation of the
coned deletion is the swap used to undo the pinch. -/
theorem SplitPiece.embedCone_vertex (d : (P.annulus h ho).ConeDart) :
    P.embedCone h ho ((P.annulus h ho).coneDiskCarrier.vertex d) =
      Equiv.swap (old A.deletedConeBase A.deleted.t2) (old A.deletedConeBase g)
        ((cone A.deletedConeBase).vertex (P.embedCone h ho d)) := by
  let D := P.annulus h ho
  rcases d with (d | d) | d
  · change P.embedCone h ho ((cone D.coneBase).vertex (old D.coneBase d)) =
      Equiv.swap (old A.deletedConeBase A.deleted.t2) (old A.deletedConeBase g)
        ((cone A.deletedConeBase).vertex (old A.deletedConeBase d.val))
    rw [cone_vertex_old, cone_vertex_old]
    have he : (D.vertex d).val = Equiv.swap A.deleted.t2 g (A.deleted.vertex d.val) :=
      P.vertex_val d
    have hr : Hole D.coneBase (D.vertex d) ↔
        Hole A.deletedConeBase (A.deleted.vertex d.val) := by
      rw [P.hole_coneBase_iff h ho, he]
      exact split_swap_hole h _
    change Hole D.coneBase (D.coneBase.vertex d) ↔
      Hole A.deletedConeBase (A.deletedConeBase.vertex d.val) at hr
    by_cases hd : Hole A.deletedConeBase (A.deletedConeBase.vertex d.val)
    · rw [dite_eq_left (hr.mpr hd), dite_eq_left hd,
        Equiv.swap_apply_of_ne_of_ne (by simp [spoke, old]) (by simp [spoke, old])]
      apply congrArg (spoke A.deletedConeBase)
      apply Subtype.ext
      change (D.vertex d).val = _
      have hn : ¬ A.deleted.IsExt (A.deleted.vertex d.val) :=
        A.outer_not_deleted_ext _ ((A.deletedOuter_ext _).mp hd)
      have h₁ : A.deleted.vertex d.val ≠ A.deleted.t2 := fun hd => hn (hd.symm ▸ A.deleted.isExt_t2)
      have h₂ : A.deleted.vertex d.val ≠ g := fun hd => hn (hd.symm ▸ h.ext)
      rw [he, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
      rfl
    · rw [dite_eq_right (mt hr.mp hd), dite_eq_right hd]
      change old A.deletedConeBase (D.vertex d).val = _
      rw [he]
      exact (Function.Injective.swap_apply (f := old A.deletedConeBase)
        (fun _ _ h => Sum.inl_injective (Sum.inl_injective h)) _ _ _).symm
  · change old A.deletedConeBase d.val.val =
      Equiv.swap (old A.deletedConeBase A.deleted.t2) (old A.deletedConeBase g)
        (old A.deletedConeBase d.val.val)
    have hd := (P.hole_coneBase_iff h ho d.val).mp d.property
    have hn := A.outer_not_deleted_ext _ ((A.deletedOuter_ext _).mp hd)
    rw [Equiv.swap_apply_of_ne_of_ne]
    · exact fun he => hn ((Sum.inl_injective (Sum.inl_injective he)).symm ▸ A.deleted.isExt_t2)
    · exact fun he => hn ((Sum.inl_injective (Sum.inl_injective he)).symm ▸ h.ext)
  · change centre A.deletedConeBase (P.rimEquiv h ho ((rimFace D.coneBase).symm d)) =
      Equiv.swap (old A.deletedConeBase A.deleted.t2) (old A.deletedConeBase g)
        (centre A.deletedConeBase ((rimFace A.deletedConeBase).symm (P.rimEquiv h ho d)))
    rw [Equiv.swap_apply_of_ne_of_ne (by simp [centre, old]) (by simp [centre, old])]
    apply congrArg (centre A.deletedConeBase)
    apply (rimFace A.deletedConeBase).injective
    rw [← P.rimEquiv_face h ho, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

include h ho in
theorem embed_disk_vertex {Q : SplitPiece A g}
    (hdisj : ∀ x, P.support x → ¬ Q.support x) (d : {x // Q.support x}) :
    old A.deletedConeBase (Q.carrier.vertex d).val =
      Equiv.swap (old A.deletedConeBase A.deleted.t2) (old A.deletedConeBase g)
        ((cone A.deletedConeBase).vertex (old A.deletedConeBase d.val)) := by
  have hn : ¬ Hole A.deletedConeBase (A.deleted.vertex d.val) := by
    intro hd
    have hs := (split_swap_hole h _).mpr hd
    change Hole A.deletedConeBase (splitV A.deleted g d.val) at hs
    rw [← Q.vertex_val d] at hs
    exact hdisj _ (P.support_deletedRim h ho ⟨_, hs⟩) (Q.carrier.vertex d).property
  rw [cone_vertex_old, dite_eq_right (show ¬ Hole A.deletedConeBase
    (A.deletedConeBase.vertex d.val) from hn), Q.vertex_val]
  exact (Function.Injective.swap_apply (f := old A.deletedConeBase)
    (fun _ _ h => Sum.inl_injective (Sum.inl_injective h)) _ _ _).symm

/-- Move the ordinary sibling's darts beside the old darts of the coned child. -/
def sumConeLeft {X Y R : Type} : ((X ⊕ R) ⊕ R) ⊕ Y ≃ ((X ⊕ Y) ⊕ R) ⊕ R where
  toFun
    | .inl (.inl (.inl d)) => .inl (.inl (.inl d))
    | .inr d => .inl (.inl (.inr d))
    | .inl (.inl (.inr d)) => .inl (.inr d)
    | .inl (.inr d) => .inr d
  invFun
    | .inl (.inl (.inl d)) => .inl (.inl (.inl d))
    | .inl (.inl (.inr d)) => .inr d
    | .inl (.inr d) => .inl (.inl (.inr d))
    | .inr d => .inl (.inr d)
  left_inv := by rintro (((d | d) | d) | d) <;> rfl
  right_inv := by rintro (((d | d) | d) | d) <;> rfl

/-- In the first split orientation, reassemble the darts of the coned and
ordinary children in the coned deletion carrier. -/
def splitConeFirstEquiv (h₁ : (SplitPiece.first h).support A.remainingOuterRoot) :
    (SplitPiece.first h |>.annulus h h₁).ConeDart ⊕ {x // (SplitPiece.second h).support x} ≃
      Filled A.deletedConeBase :=
  sumConeLeft.trans
    (Equiv.sumCongr (Equiv.sumCongr (Equiv.sumCompl (sP A.deleted g))
      ((SplitPiece.first h).rimEquiv h h₁)) ((SplitPiece.first h).rimEquiv h h₁))

/-- In the second split orientation, reassemble the darts with the ordinary
child on the left of the gluing operation. -/
def splitConeSecondEquiv (h₂ : (SplitPiece.second h).support A.remainingOuterRoot) :
    {x // (SplitPiece.first h).support x} ⊕ (SplitPiece.second h |>.annulus h h₂).ConeDart ≃
      Filled A.deletedConeBase :=
  (Equiv.sumComm _ _).trans (sumConeLeft.trans
    (Equiv.sumCongr (Equiv.sumCongr ((Equiv.sumComm _ _).trans (Equiv.sumCompl (sP A.deleted g)))
      ((SplitPiece.second h).rimEquiv h h₂)) ((SplitPiece.second h).rimEquiv h h₂)))

theorem split_second_glue_corner :
    ((SplitPiece.second h).carrier.face (SplitPiece.second h).carrier.t2).val = g := by
  have : Fintype A.Remaining := Fintype.ofFinite _
  change (splitM A.deleted g).face (A.deleted.edge (A.deleted.edge A.deleted.t1)) = g
  rw [h.valid.1, split_face_t1]

theorem SplitPiece.embedCone_t2 :
    P.embedCone h ho (P.annulus h ho).coneDiskCarrier.t2 =
      old A.deletedConeBase P.carrier.t2.val := rfl

theorem SplitPiece.embedCone_face_t2 :
    P.embedCone h ho ((P.annulus h ho).coneDiskCarrier.face
      (P.annulus h ho).coneDiskCarrier.t2) =
      old A.deletedConeBase (P.carrier.face P.carrier.t2).val := by
  let D := P.annulus h ho
  let d : D.Dart := P.carrier.t2
  change P.embedCone h ho ((cone D.coneBase).face (old D.coneBase d)) = _
  rw [cone_face_old, dite_eq_right]
  · rfl
  · intro hn
    have hd := (P.hole_coneBase_iff h ho P.carrier.t2).mp hn
    exact A.outer_not_deleted_ext _ ((A.deletedOuter_ext _).mp hd)
      ((P.external _).mp P.carrier.isExt_t2)

theorem splitConeFirstEquiv_inl (h₁ : (SplitPiece.first h).support A.remainingOuterRoot)
    (d : (SplitPiece.first h |>.annulus h h₁).ConeDart) :
    splitConeFirstEquiv h h₁ (.inl d) = (SplitPiece.first h).embedCone h h₁ d := by
  rcases d with (d | d) | d <;> rfl

theorem splitConeSecondEquiv_inr (h₂ : (SplitPiece.second h).support A.remainingOuterRoot)
    (d : (SplitPiece.second h |>.annulus h h₂).ConeDart) :
    splitConeSecondEquiv h h₂ (.inr d) = (SplitPiece.second h).embedCone h h₂ d := by
  rcases d with (d | d) | d <;> rfl

/-- An isomorphism of carriers with its dart equivalence available for transport. -/
structure ConeGlueIso {L R : Type} (l : AMap L) (r : AMap R) where
  darts : L ≃ R
  edge : ∀ d, darts (l.edge d) = r.edge (darts d)
  vertex : ∀ d, darts (l.vertex d) = r.vertex (darts d)
  root : darts l.root = r.root

/-- Reassemble the coned deletion using the swap at the pinch vertex. -/
def assembleConeGlue {L R : Type} [DecidableEq L] [DecidableEq R]
    (l : AMap L) (r : AMap R) (e : L ⊕ R ≃ Filled A.deletedConeBase)
    (he : ∀ d, e (Perm.sumCongr l.edge r.edge d) = (cone A.deletedConeBase).edge (e d))
    (hv : ∀ d, e (Perm.sumCongr l.vertex r.vertex d) =
      Equiv.swap (old A.deletedConeBase A.deleted.t2) (old A.deletedConeBase g)
        ((cone A.deletedConeBase).vertex (e d)))
    (h₁ : e (Sum.inl l.t2) = old A.deletedConeBase A.deleted.t2)
    (h₂ : e (Sum.inr (r.face r.t2)) = old A.deletedConeBase g)
    (hr : e (Sum.inl l.root) = old A.deletedConeBase A.deleted.root) :
    ConeGlueIso (glue l r) A.coneDeleted := by
  let f := A.coneDeleteEquiv
  refine ⟨e.trans f, ?_, ?_, ?_⟩
  · intro d
    exact (congrArg f (he d)).trans (A.coneDeleteEquiv_edge _)
  · intro d
    have hg : e ((glue l r).vertex d) = (cone A.deletedConeBase).vertex (e d) := by
      simp only [glue, Perm.mul_apply, glueG2_def]
      rw [equiv_swap, h₁, h₂, hv, Equiv.swap_apply_self]
    exact (congrArg f hg).trans (A.coneDeleteEquiv_vertex _)
  · exact (congrArg f hr).trans A.coneDeleteEquiv_root

/-- In the first split orientation the coned child is the left component of
the gluing carrier. -/
def splitConeFirstGlue (h₁ : (SplitPiece.first h).support A.remainingOuterRoot) :
    ConeGlueIso (glue ((SplitPiece.first h |>.annulus h h₁).coneDiskCarrier)
      (SplitPiece.second h).carrier) A.coneDeleted := by
  let P := SplitPiece.first h
  let Q := SplitPiece.second h
  let e := splitConeFirstEquiv h h₁
  have hdisj : ∀ x, P.support x → ¬ Q.support x := fun _ hx hy => hy hx
  refine assembleConeGlue (g := g) _ _ e ?_ ?_ ?_ ?_ ?_
  · rintro (d | d)
    · change e (.inl (P.annulus h h₁ |>.coneDiskCarrier.edge d)) = _
      unfold e
      rw [splitConeFirstEquiv_inl, splitConeFirstEquiv_inl]
      exact P.embedCone_edge h h₁ d
    · exact congrArg (old A.deletedConeBase) (Q.edge_val d)
  · rintro (d | d)
    · change e (.inl (P.annulus h h₁ |>.coneDiskCarrier.vertex d)) = _
      unfold e
      rw [splitConeFirstEquiv_inl, splitConeFirstEquiv_inl]
      exact P.embedCone_vertex h h₁ d
    · exact embed_disk_vertex h P h₁ hdisj d
  · exact (P.embedCone_t2 h h₁).trans (congrArg (old A.deletedConeBase) (h.valid.1 _))
  · exact congrArg (old A.deletedConeBase) (split_second_glue_corner h)
  · exact congrArg (old A.deletedConeBase) (h.valid.1 _)

/-- In the second split orientation the coned child is the right component of
the gluing carrier. -/
def splitConeSecondGlue (h₂ : (SplitPiece.second h).support A.remainingOuterRoot) :
    ConeGlueIso (glue (SplitPiece.first h).carrier
      ((SplitPiece.second h |>.annulus h h₂).coneDiskCarrier)) A.coneDeleted := by
  let P := SplitPiece.second h
  let Q := SplitPiece.first h
  let e := splitConeSecondEquiv h h₂
  have hdisj : ∀ x, P.support x → ¬ Q.support x := fun _ hx hy => hx hy
  refine assembleConeGlue (g := g) _ _ e ?_ ?_ ?_ ?_ ?_
  · rintro (d | d)
    · exact congrArg (old A.deletedConeBase) (Q.edge_val d)
    · change e (.inr (P.annulus h h₂ |>.coneDiskCarrier.edge d)) = _
      unfold e
      rw [splitConeSecondEquiv_inr, splitConeSecondEquiv_inr]
      exact P.embedCone_edge h h₂ d
  · rintro (d | d)
    · exact embed_disk_vertex h P h₂ hdisj d
    · change e (.inr (P.annulus h h₂ |>.coneDiskCarrier.vertex d)) = _
      unfold e
      rw [splitConeSecondEquiv_inr, splitConeSecondEquiv_inr]
      exact P.embedCone_vertex h h₂ d
  · exact congrArg (old A.deletedConeBase) (h.valid.1 _)
  · unfold e
    rw [splitConeSecondEquiv_inr]
    exact (P.embedCone_face_t2 h h₂).trans
      (congrArg (old A.deletedConeBase) (split_second_glue_corner h))
  · exact congrArg (old A.deletedConeBase) (h.valid.1 _)

end
end PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus
