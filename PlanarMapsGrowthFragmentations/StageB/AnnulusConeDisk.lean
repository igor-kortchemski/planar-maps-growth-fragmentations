/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.AnnulusCone
public import PlanarMapsGrowthFragmentations.StageB.AnnulusPeel

/-!
# The disk obtained by filling the outer annular face

The old inner face becomes the boundary of the disk. Marking one spoke at
the apex keeps the old outer root available for counting.
-/

@[expose] public section

open Set Equiv Equiv.Perm
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace StageB.Corollary26.Annulus

open AnnulusCone
open PercolationLooptrees.Proofs
open PercolationLooptrees.Peeling

variable (A : Annulus)

/-- The annular map rooted at its outer face, in the coning representation. -/
def coneBase : Cap.AMap A.Dart := ⟨A.edge, A.vertex, A.root⟩

/-- The selected coned face is the original outer face. -/
theorem coneBase_hole (d : A.Dart) :
    Hole A.coneBase d ↔ A.leftFace d = A.externalFace :=
  ⟨fun h => Quotient.sound h.symm, fun h => (Quotient.exact h).symm⟩

theorem coneBase_valid : A.coneBase.Valid := A.innerCarrier_valid

/-- Darts of the disk with the outer face filled by the cone. -/
abbrev ConeDart := Filled A.coneBase

/-- The carrier after filling the outer face, rerooted at the old inner root. -/
noncomputable def coneDiskCarrier : AMap A.ConeDart :=
  ⟨(cone A.coneBase).edge, (cone A.coneBase).vertex, old A.coneBase A.innerRoot⟩

theorem coneDiskCarrier_valid : A.coneDiskCarrier.Valid := cone_valid _ A.coneBase_valid

/-- The external face of the cone disk is the old inner face, retaining exactly
its old darts. -/
theorem coneDisk_external (x : A.ConeDart) :
    A.coneDiskCarrier.IsExt x ↔
      ∃ d, x = old A.coneBase d ∧ A.leftFace d = A.innerFace := by
  have hn : ¬ Hole A.coneBase (A.edge A.innerRoot) :=
    fun h => A.externalFace_ne_innerFace ((A.coneBase_hole _).mp h).symm
  change (cone A.coneBase).face.SameCycle (old A.coneBase (A.edge A.innerRoot)) x ↔ _
  rw [cone_face_kept _ _ hn]
  exact exists_congr fun d => and_congr_right fun _ =>
    ⟨fun h => Quotient.sound h.symm, fun h => (Quotient.exact h).symm⟩

theorem coneDisk_simple : A.coneDiskCarrier.Simple := by
  apply (AMap.simple_iff _).mpr
  intro x y hx hy hs
  obtain ⟨d, rfl, hd⟩ := (A.coneDisk_external x).mp hx
  obtain ⟨e, rfl, he⟩ := (A.coneDisk_external y).mp hy
  exact congrArg (old A.coneBase) (A.innerSimple hd he
    (Quotient.sound ((cone_vertex_old_iff A.coneBase d e).mp hs)))

theorem coneDisk_tri : A.coneDiskCarrier.Tri := by
  apply (AMap.tri_iff _).mpr
  intro x hx
  by_cases hn : ∃ d, x = old A.coneBase d ∧ ¬ Hole A.coneBase d
  · obtain ⟨d, rfl, hd⟩ := hn
    have hc : A.leftFace d ≠ A.innerFace := fun he =>
      hx ((A.coneDisk_external _).mpr ⟨d, rfl, he⟩)
    have hcard := A.triangle (A.leftFace d) (fun h => hd ((A.coneBase_hole d).mpr h)) hc
    change Nat.card {y // (cone A.coneBase).face.SameCycle (old A.coneBase d) y} = 3
    rw [cone_face_card_old _ _ hd, ← hcard]
    exact Nat.card_congr (Equiv.subtypeEquivRight
      (fun _ => ⟨fun h => Quotient.sound h.symm, fun h => (Quotient.exact h).symm⟩))
  · exact cone_face_card_new _ _ hn

/-- Fill the outer face and keep the original inner root as the disk root. -/
noncomputable def coneDisk : Triangulation :=
  RootStep.realize A.coneDiskCarrier A.coneDiskCarrier_valid A.coneDisk_simple A.coneDisk_tri

/-- The disk perimeter is the original inner perimeter. -/
theorem coneDisk_perimeter : A.coneDisk.perimeter = A.innerPerimeter := by
  rw [← RootStep.carrier_perim A.coneDisk.toRootedMap]
  change A.coneDiskCarrier.perim = A.innerPerimeter
  apply Nat.card_congr
  refine
    { toFun := fun x => ⟨(A.coneDisk_external x.val).mp x.property |>.choose,
        ((A.coneDisk_external x.val).mp x.property |>.choose_spec).2⟩
      invFun := fun d => ⟨old A.coneBase d.val,
        (A.coneDisk_external _).mpr ⟨d.val, rfl, d.property⟩⟩
      left_inv := fun x => Subtype.ext ((A.coneDisk_external x.val).mp x.property
        |>.choose_spec).1.symm
      right_inv := fun d => Subtype.ext (Sum.inl_injective (Sum.inl_injective
        ((A.coneDisk_external (old A.coneBase d.val)).mp
          ((A.coneDisk_external _).mpr ⟨d.val, rfl, d.property⟩) |>.choose_spec).1)).symm }

/-- The old outer root is recorded by the apex dart whose left face
contains the reverse of the old outer root. -/
noncomputable def coneMark : A.coneDisk.Dart :=
  show A.ConeDart from centre A.coneBase ⟨A.edge A.root, (A.coneBase_hole _).mpr rfl⟩

/-- The cap includes the old vertices, identifying none of them. -/
noncomputable def coneVertex : A.Vertex ↪ A.coneDisk.Vertex := by
  let f : A.Vertex → A.coneDisk.Vertex := Quotient.map (old A.coneBase)
    (fun d e h => (cone_vertex_old_iff A.coneBase d e).mpr h)
  refine ⟨f, ?_⟩
  intro x y
  refine Quotient.inductionOn₂ x y (fun d e he => ?_)
  exact Quotient.sound ((cone_vertex_old_iff A.coneBase d e).mp (Quotient.exact he))

/-- The embedding sends the origin of an old dart to the origin of its copy. -/
theorem coneVertex_origin (d : A.Dart) :
    A.coneVertex (A.origin d) = A.coneDisk.origin (old A.coneBase d) := rfl

/-- The vertex embedding sends the inner root to the disk root. -/
theorem coneVertex_root :
    A.coneVertex (A.origin A.innerRoot) = A.coneDisk.origin A.coneDisk.root := rfl

end StageB.Corollary26.Annulus
end PlanarMapsGrowthFragmentations
