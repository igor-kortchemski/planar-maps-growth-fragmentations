/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.AnnulusConeDisk
public import PlanarMapsGrowthFragmentations.StageB.AnnulusGrowth
public import PlanarMapsGrowthFragmentations.Counting.RootStepInsertion
public import PlanarMapsGrowthFragmentations.Counting.RootStepTransport

/-!
# Coning and deletion of the inner root edge

The old outer rim survives root-edge deletion. The cone can therefore be
carried through the actual growth and split steps using the same dart labels.
-/

@[expose] public section

open Set Equiv Equiv.Perm
open PercolationLooptrees.Peeling
open scoped Classical

namespace PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus

open AnnulusCone PeelingD2

noncomputable section

variable (A : Annulus)

/-- The rotations after deletion, with the old outer root. -/
def deletedConeBase : PercolationLooptrees.Proofs.Cap.AMap A.Remaining :=
  ⟨A.deleted.edge, A.deleted.vertex, A.remainingOuterRoot⟩

theorem deletedConeBase_hole (d : A.Remaining) :
    Hole A.deletedConeBase d ↔ Hole A.coneBase d.val :=
  (A.deletedOuter_ext d).trans (A.coneBase_hole _).symm

/-- Deletion induces the identity on the outer corners. -/
def deletedRim : Rim A.deletedConeBase ≃ Rim A.coneBase where
  toFun d := ⟨d.val.val, (A.deletedConeBase_hole _).mp d.property⟩
  invFun d :=
    let x : A.Remaining := ⟨d.val, A.outer_survives _ ((A.coneBase_hole _).mp d.property)⟩
    ⟨x, (A.deletedConeBase_hole x).mpr d.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The two original inner root darts are the only deleted darts of the cone disk. -/
abbrev ConeRemaining := {x : A.ConeDart // dP A.coneDiskCarrier x}

theorem cone_old_dp (d : A.Dart) :
    dP A.coneDiskCarrier (old A.coneBase d) ↔ dP A.innerCarrier d := by
  constructor
  · intro h
    exact ⟨fun he => h.1 (congrArg (old A.coneBase) he),
      fun he => h.2 (congrArg (old A.coneBase) he)⟩
  · intro h
    exact ⟨fun he => h.1 (Sum.inl_injective (Sum.inl_injective he)),
      fun he => h.2 (Sum.inl_injective (Sum.inl_injective he))⟩

theorem cone_spoke_dp (d : Rim A.coneBase) : dP A.coneDiskCarrier (spoke A.coneBase d) :=
  ⟨fun h => Sum.inr_ne_inl (Sum.inl_injective h),
    fun h => Sum.inr_ne_inl (Sum.inl_injective h)⟩

theorem cone_centre_dp (d : Rim A.coneBase) : dP A.coneDiskCarrier (centre A.coneBase d) :=
  ⟨Sum.inr_ne_inl, Sum.inr_ne_inl⟩

/-- Identify the old retained darts and the unchanged spokes on both sides
of the deletion. -/
def coneDeleteEquiv : Filled A.deletedConeBase ≃ A.ConeRemaining where
  toFun
    | .inl (.inl d) => ⟨old A.coneBase d.val, (A.cone_old_dp d.val).mpr d.property⟩
    | .inl (.inr d) => ⟨spoke A.coneBase (A.deletedRim d), A.cone_spoke_dp _⟩
    | .inr d => ⟨centre A.coneBase (A.deletedRim d), A.cone_centre_dp _⟩
  invFun
    | ⟨.inl (.inl d), hd⟩ => old A.deletedConeBase ⟨d, (A.cone_old_dp d).mp hd⟩
    | ⟨.inl (.inr d), _⟩ => spoke A.deletedConeBase (A.deletedRim.symm d)
    | ⟨.inr d, _⟩ => centre A.deletedConeBase (A.deletedRim.symm d)
  left_inv := by
    rintro ((d | d) | d)
    · rfl
    · exact congrArg (spoke A.deletedConeBase) (A.deletedRim.symm_apply_apply d)
    · exact congrArg (centre A.deletedConeBase) (A.deletedRim.symm_apply_apply d)
  right_inv := by
    rintro ⟨(d | d) | d, hd⟩
    · rfl
    · exact Subtype.ext (congrArg (spoke A.coneBase) (A.deletedRim.apply_symm_apply d))
    · exact Subtype.ext (congrArg (centre A.coneBase) (A.deletedRim.apply_symm_apply d))

theorem cone_face_of_old_off_rim (d : A.Dart) (hd : A.leftFace d ≠ A.externalFace) :
    (cone A.coneBase).face (old A.coneBase d) = old A.coneBase (A.face d) := by
  rw [cone_face_old, dite_eq_right (mt (A.coneBase_hole d).mp hd)]
  rfl

theorem cone_left_innerRoot (d : A.Dart) (hd : A.leftFace d = A.leftFace A.innerRoot) :
    (cone A.coneBase).face (old A.coneBase d) = old A.coneBase (A.face d) :=
  A.cone_face_of_old_off_rim d (fun h => A.innerRoot_not_outer (hd.symm.trans h))

theorem coneDiskDelHyp : DelHyp A.coneDiskCarrier := by
  apply DelHyp.of A.coneDiskCarrier_valid A.coneDisk_tri
  intro hx
  obtain ⟨d, hd, he⟩ := (A.coneDisk_external _).mp hx
  have hh : A.innerRoot = d := Sum.inl_injective (Sum.inl_injective hd)
  have hi : A.leftFace A.innerRoot = A.innerFace := hh.symm ▸ he
  exact A.innerRoot_not_inner (Quotient.exact hi).symm

/-- The deletion carrier of the disk rooted at the old inner root. -/
def coneDeleted : AMap A.ConeRemaining := del A.coneDiskDelHyp

theorem coneDeleteEquiv_edge (d : Filled A.deletedConeBase) :
    A.coneDeleteEquiv ((cone A.deletedConeBase).edge d) =
      A.coneDeleted.edge (A.coneDeleteEquiv d) := by
  rcases d with (d | d) | d <;> rfl

theorem coneDeleteEquiv_root :
    A.coneDeleteEquiv (old A.deletedConeBase A.deleted.root) = A.coneDeleted.root := by
  apply Subtype.ext
  change old A.coneBase (A.edge (A.face (A.face A.innerRoot))) =
    (cone A.coneBase).edge ((cone A.coneBase).face ((cone A.coneBase).face
      (old A.coneBase A.innerRoot)))
  rw [A.cone_left_innerRoot _ rfl, A.cone_left_innerRoot _ (leftFace_face _)]
  rfl

def swaps : Perm A.Dart :=
  Equiv.swap (A.edge A.innerRoot) (A.face A.innerRoot) *
    Equiv.swap A.innerRoot (A.vertex A.innerRoot)

def coneSwaps : Perm A.ConeDart :=
  Equiv.swap (old A.coneBase (A.edge A.innerRoot)) (old A.coneBase (A.face A.innerRoot)) *
    Equiv.swap (old A.coneBase A.innerRoot) (old A.coneBase (A.vertex A.innerRoot))

theorem swaps_fix_outer (d : A.Dart) (hd : A.leftFace d = A.externalFace) :
    A.swaps d = d := by
  have hn : A.leftFace (A.vertex A.innerRoot) = A.innerFace := by
    change A.leftFace (A.vertex A.innerRoot) = A.leftFace (A.edge A.innerRoot)
    rw [vertex_eq_face_edge, leftFace_face]
  have hf : A.leftFace (A.face A.innerRoot) ≠ A.externalFace :=
    fun h => A.innerRoot_not_outer ((leftFace_face A.innerRoot).symm.trans h)
  have hr : d ≠ A.innerRoot := fun he => A.innerRoot_not_outer (he ▸ hd)
  have hv : d ≠ A.vertex A.innerRoot := fun he =>
    A.externalFace_ne_innerFace (hd.symm.trans ((congrArg A.leftFace he).trans hn))
  have he : d ≠ A.edge A.innerRoot := fun he =>
    A.externalFace_ne_innerFace (hd.symm.trans (congrArg A.leftFace he))
  have ht : d ≠ A.face A.innerRoot := fun he => hf (he ▸ hd)
  simp only [swaps, mul_apply, Equiv.swap_apply_of_ne_of_ne hr hv,
    Equiv.swap_apply_of_ne_of_ne he ht]

theorem coneSwaps_old (d : A.Dart) :
    A.coneSwaps (old A.coneBase d) = old A.coneBase (A.swaps d) := by
  have h (x y z : A.Dart) :
      Equiv.swap (old A.coneBase x) (old A.coneBase y) (old A.coneBase z) =
        old A.coneBase (Equiv.swap x y z) := by
    by_cases h : z = x
    · subst z
      simp
    · by_cases h' : z = y
      · subst z
        simp
      · have ho : Function.Injective (old A.coneBase) :=
          fun _ _ he => Sum.inl_injective (Sum.inl_injective he)
        rw [Equiv.swap_apply_of_ne_of_ne h h', Equiv.swap_apply_of_ne_of_ne
          (ho.ne h) (ho.ne h')]
  simp only [coneSwaps, swaps, mul_apply, h]

theorem coneSwaps_spoke (d : Rim A.coneBase) :
    A.coneSwaps (spoke A.coneBase d) = spoke A.coneBase d := by
  have hn (a : A.Dart) : spoke A.coneBase d ≠ old A.coneBase a :=
    fun h => Sum.inr_ne_inl (Sum.inl_injective h)
  simp only [coneSwaps, mul_apply, Equiv.swap_apply_of_ne_of_ne (hn _) (hn _)]

theorem coneSwaps_centre (d : Rim A.coneBase) :
    A.coneSwaps (centre A.coneBase d) = centre A.coneBase d := by
  have hn (a : A.Dart) : centre A.coneBase d ≠ old A.coneBase a := Sum.inr_ne_inl
  simp only [coneSwaps, mul_apply, Equiv.swap_apply_of_ne_of_ne (hn _) (hn _)]

theorem deleted_face_val_eq (d : A.Remaining) :
    (A.deleted.face d).val = A.swaps (A.face d.val) := rfl

theorem deleted_face_val_of_outer (d : A.Remaining) (hd : A.leftFace d.val = A.externalFace) :
    (A.deleted.face d).val = A.face d.val := by
  rw [A.deleted_face_val_eq, A.swaps_fix_outer _ ((leftFace_face d.val).trans hd)]

theorem deletedRim_face (d : Rim A.deletedConeBase) :
    A.deletedRim (rimFace A.deletedConeBase d) = rimFace A.coneBase (A.deletedRim d) := by
  apply Subtype.ext
  exact A.deleted_face_val_of_outer _ ((A.coneBase_hole _).mp (A.deletedRim d).property)

theorem coneDeleted_face_val_eq (d : A.ConeRemaining) :
    (A.coneDeleted.face d).val = A.coneSwaps ((cone A.coneBase).face d.val) := by
  have hh := del_face_val A.coneDiskDelHyp d
  change (A.coneDeleted.face d).val = _ at hh
  rw [hh]
  have hroot : A.coneDiskCarrier.face A.coneDiskCarrier.root =
      old A.coneBase (A.face A.innerRoot) := A.cone_left_innerRoot _ rfl
  have hv : A.coneDiskCarrier.vertex A.coneDiskCarrier.root =
      old A.coneBase (A.vertex A.innerRoot) := by
    change (cone A.coneBase).vertex (old A.coneBase A.innerRoot) =
      old A.coneBase (A.vertex A.innerRoot)
    rw [cone_vertex_old, dite_eq_right]
    · rfl
    · intro he
      have hh : A.leftFace (A.vertex A.innerRoot) = A.innerFace := by
        change A.leftFace (A.vertex A.innerRoot) = A.leftFace (A.edge A.innerRoot)
        rw [vertex_eq_face_edge, leftFace_face]
      exact A.externalFace_ne_innerFace (((A.coneBase_hole _).mp he).symm.trans hh)
  simp only [delV, mul_apply, hroot, hv]
  rfl

/-- Deletion commutes with the face rotation after carrying the cone to the
deleted carrier. -/
theorem coneDeleteEquiv_face (d : Filled A.deletedConeBase) :
    A.coneDeleteEquiv ((cone A.deletedConeBase).face d) =
      A.coneDeleted.face (A.coneDeleteEquiv d) := by
  apply Subtype.ext
  rw [A.coneDeleted_face_val_eq]
  rcases d with (x | x) | x
  · change (A.coneDeleteEquiv ((cone A.deletedConeBase).face (old _ x))).val =
      A.coneSwaps ((cone A.coneBase).face (old _ x.val))
    rw [cone_face_old, cone_face_old]
    by_cases hx : Hole A.deletedConeBase x
    · let y : Rim A.deletedConeBase := ⟨x, hx⟩
      rw [dite_eq_left hx, dite_eq_left ((A.deletedConeBase_hole _).mp hx), A.coneSwaps_spoke]
      exact congrArg (spoke A.coneBase) (A.deletedRim_face y)
    · rw [dite_eq_right hx, dite_eq_right (mt (A.deletedConeBase_hole _).mpr hx),
        A.coneSwaps_old]
      exact congrArg (old A.coneBase) (A.deleted_face_val_eq x)
  · change (A.coneDeleteEquiv ((cone A.deletedConeBase).face (spoke _ x))).val =
      A.coneSwaps ((cone A.coneBase).face (spoke _ (A.deletedRim x)))
    rw [cone_face_spoke, cone_face_spoke, A.coneSwaps_centre]
    apply congrArg (centre A.coneBase)
    apply (rimFace A.coneBase).injective
    rw [← A.deletedRim_face, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · change old A.coneBase x.val.val = A.coneSwaps (old A.coneBase (A.deletedRim x).val)
    rw [A.coneSwaps_old, A.swaps_fix_outer _ ((A.coneBase_hole _).mp (A.deletedRim x).property)]
    rfl

theorem coneDeleteEquiv_vertex (d : Filled A.deletedConeBase) :
    A.coneDeleteEquiv ((cone A.deletedConeBase).vertex d) =
      A.coneDeleted.vertex (A.coneDeleteEquiv d) := by
  have hg (x : A.ConeRemaining) : A.coneDeleted.edge (A.coneDeleted.edge x) = x :=
    Subtype.ext (A.coneDiskDelHyp.inv x.val)
  have h := A.coneDeleteEquiv_face ((cone A.deletedConeBase).edge d)
  have he (d : Filled A.deletedConeBase) :
      (cone A.deletedConeBase).edge ((cone A.deletedConeBase).edge d) = d := by
    apply A.coneDeleteEquiv.injective
    rw [A.coneDeleteEquiv_edge, A.coneDeleteEquiv_edge, hg]
  change A.coneDeleteEquiv ((cone A.deletedConeBase).vertex
    ((cone A.deletedConeBase).edge ((cone A.deletedConeBase).edge d))) =
      A.coneDeleted.face (A.coneDeleteEquiv ((cone A.deletedConeBase).edge d)) at h
  rw [he, A.coneDeleteEquiv_edge, AMap.face_apply, hg] at h
  exact h

theorem grow_coneDisk_perimeter_ge_two (h : A.IsGrowth) :
    2 ≤ (A.grow h).coneDisk.perimeter := by
  rw [coneDisk_perimeter, (A.grow_size h).1]
  have hp : 0 < A.innerPerimeter := by
    rw [← A.coneDisk_perimeter]
    exact A.coneDisk.perimeter_pos
  omega

local instance coneDiskFinite : Finite A.coneDisk.Dart :=
  inferInstanceAs (Finite A.ConeDart)

local instance coneDiskFintype : Fintype A.coneDisk.Dart := Fintype.ofFinite _

local instance coneDiskDecidableEq : DecidableEq A.coneDisk.Dart := Classical.decEq _

/-- Insertion into the coned H1 growth child recovers the parent disk. The map
on the old darts is the inclusion from coned root-edge deletion. -/
def growConeInsertionIso (h : A.IsGrowth) :
    Counting.MapIso
      (RootStep.insertTriangle (A.grow h).coneDisk (A.grow_coneDisk_perimeter_ge_two h)).toRootedMap
      A.coneDisk.toRootedMap := by
  let e := Equiv.sumCongr A.coneDeleteEquiv (Equiv.refl Bool)
  have hi := @ins_commutes (A.grow h).coneDisk.Dart A.ConeRemaining
    (inferInstance : DecidableEq (A.grow h).coneDisk.Dart) inferInstance
    (A.grow h).coneDiskCarrier A.coneDeleted
    A.coneDeleteEquiv A.coneDeleteEquiv_edge A.coneDeleteEquiv_vertex A.coneDeleteEquiv_root
  have hd := delE_commutes A.coneDiskDelHyp
  refine ⟨e.trans (delE A.coneDiskDelHyp), rfl, ?_, ?_⟩
  · intro d
    change delE A.coneDiskDelHyp (e ((ins (A.grow h).coneDiskCarrier).edge d)) =
      A.coneDiskCarrier.edge (delE A.coneDiskDelHyp (e d))
    exact (congrArg (delE A.coneDiskDelHyp) (hi.1 d)).trans (hd.1 (e d))
  · intro d
    change (e.trans (delE A.coneDiskDelHyp))
      ((@ins _ (inferInstance : DecidableEq (A.grow h).coneDisk.Dart)
        (A.grow h).coneDiskCarrier).vertex d) = _
    exact (congrArg (delE A.coneDiskDelHyp) (hi.2 d)).trans (hd.2 (e d))

/-- The old outer root marks the same apex dart before and after the growth peel. -/
theorem growConeInsertionIso_mark (h : A.IsGrowth) :
    (A.growConeInsertionIso h).darts (Sum.inl (A.grow h).coneMark) = A.coneMark := rfl

/-- Peeling the coned parent exposes the coned H1 growth child as its filling. -/
theorem coneDisk_growsTo (h : A.IsGrowth) :
    RootStep.GrowsTo A.coneDisk (A.grow h).coneDisk :=
  RootStep.growsTo_of_iso_insert (A.grow_coneDisk_perimeter_ge_two h)
    ⟨(A.growConeInsertionIso h).darts, (A.growConeInsertionIso h).root,
      fun d => ⟨(A.growConeInsertionIso h).edge d, (A.growConeInsertionIso h).vertex d⟩⟩

end
end PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus
