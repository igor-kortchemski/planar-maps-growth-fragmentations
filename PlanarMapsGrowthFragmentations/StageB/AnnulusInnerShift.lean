/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.AnnulusUnconePeel
public import PlanarMapsGrowthFragmentations.StageB.LemmaH1Bounded
public import PlanarMapsGrowthFragmentations.Counting.RootStepReroot

/-!
# Rotating the explored boundary root

A fixed contour index on the inner boundary is an injective change of root
on the bounded annular census. This permits an adaptive peel position fixed
by the preceding history without a perimeter factor.
-/

@[expose] public section

open Set Equiv
open scoped Classical

namespace PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus

open PeelingD2 Counting

private theorem leftFace_advance (A : Annulus) (d : A.Dart) :
    A.leftFace (A.edge (RootStep.advance A.toRootedMap d)) = A.leftFace (A.edge d) := by
  have he : A.face (A.edge (RootStep.advance A.toRootedMap d)) = A.edge d := by
    change A.vertex (A.edge (A.edge (A.vertex.symm (A.edge d)))) = _
    rw [A.edge_edge, Equiv.apply_symm_apply]
  rw [← he, leftFace_face]

/-- Rotate the inner root by a fixed contour index. -/
def shiftInner (A : Annulus) (i : ℕ) : Annulus :=
  A.rerootInner ((RootStep.advance A.toRootedMap)^[i] A.innerRoot) (by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', leftFace_advance, ih])

theorem shiftInner_size (A : Annulus) (i : ℕ) :
    (A.shiftInner i).innerPerimeter = A.innerPerimeter ∧
      (A.shiftInner i).perimeter = A.perimeter ∧
      (A.shiftInner i).volume = A.volume :=
  A.rerootInner_size _ _

/-- Shifting at a fixed index respects two-rooted isomorphisms. -/
theorem shiftInner_iso {A D : Annulus} (h : A.Iso D) (i : ℕ) :
    (A.shiftInner i).Iso (D.shiftInner i) := by
  obtain ⟨f, hf⟩ := h
  have hstep (d : A.Dart) :
      f.darts (RootStep.advance A.toRootedMap d) = RootStep.advance D.toRootedMap (f.darts d) := by
    apply (Equiv.eq_symm_apply _).mpr
    change D.vertex (f.darts (A.vertex.symm (A.edge d))) = D.edge (f.darts d)
    rw [← f.vertex, Equiv.apply_symm_apply, f.edge]
  refine ⟨f, ?_⟩
  change f.darts ((RootStep.advance A.toRootedMap)^[i] A.innerRoot) =
    (RootStep.advance D.toRootedMap)^[i] D.innerRoot
  induction i with
  | zero => exact hf
  | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstep, ih]

/-- A fixed shift of the root loses no information up to two-root isomorphism. -/
theorem iso_of_shiftInner_iso {A D : Annulus} {i : ℕ}
    (h : (A.shiftInner i).Iso (D.shiftInner i)) : A.Iso D := by
  obtain ⟨e, he⟩ := h
  let f : MapIso A.toRootedMap D.toRootedMap := e
  have hstep (d : A.Dart) :
      f.darts (RootStep.advance A.toRootedMap d) = RootStep.advance D.toRootedMap (f.darts d) := by
    apply (Equiv.eq_symm_apply _).mpr
    change D.vertex (f.darts (A.vertex.symm (A.edge d))) = D.edge (f.darts d)
    rw [← f.vertex, Equiv.apply_symm_apply, f.edge]
  have hiter (n : ℕ) :
      f.darts ((RootStep.advance A.toRootedMap)^[n] A.innerRoot) =
        (RootStep.advance D.toRootedMap)^[n] (f.darts A.innerRoot) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstep, ih]
  refine ⟨f, ?_⟩
  have hI : Function.Injective (RootStep.advance D.toRootedMap) :=
    D.vertex.symm.injective.comp D.edge.injective
  apply (hI.iterate i)
  rw [← hiter]
  exact he

/-- Change the root of a bounded census element to a fixed contour position. -/
noncomputable def shiftBoundedInner {m k p : ℕ} (i : ℕ) (a : BoundedAnnuli m k p) :
    BoundedAnnuli m k p := by
  let A := boundedRep a
  obtain ⟨hv, hk, hp⟩ := boundedRep_size a
  obtain ⟨hk', hp', hv'⟩ := A.shiftInner_size i
  exact ⟨a.1, ⟨⟨Quotient.mk _ (A.shiftInner i),
    ⟨A.shiftInner i, ⟨hv'.trans hv, hk'.trans hk, hp'.trans hp⟩, rfl⟩⟩, a.2.2⟩⟩

theorem shiftBoundedInner_injective {m k p : ℕ} (i : ℕ) :
    Function.Injective (shiftBoundedInner (m := m) (k := k) (p := p) i) := by
  intro a b he
  have eqvol := congrArg (fun x : BoundedAnnuli m k p => x.1) he
  have eqclass : Quotient.mk Annulus.isoSetoid ((boundedRep a).shiftInner i) =
      Quotient.mk Annulus.isoSetoid ((boundedRep b).shiftInner i) :=
    congrArg (fun x : BoundedAnnuli m k p => x.2.1.val) he
  have hh := iso_of_shiftInner_iso (Quotient.exact eqclass)
  have he' : a.2.1.val = b.2.1.val :=
    (Quotient.out_eq a.2.1.val).symm.trans ((Quotient.sound hh).trans (Quotient.out_eq b.2.1.val))
  rcases a with ⟨n, x⟩
  rcases b with ⟨j, y⟩
  change n = j at eqvol
  subst j
  exact congrArg (Sigma.mk n) (Subtype.ext (Subtype.ext he'))

/-- Rerooting at a history-determined inner contour index permutes the
bounded census and keeps each volume weight. -/
noncomputable def shiftBoundedInnerEquiv {m k p : ℕ} (i : ℕ) :
    BoundedAnnuli m k p ≃ BoundedAnnuli m k p :=
  Equiv.ofBijective (shiftBoundedInner i)
    ⟨shiftBoundedInner_injective i,
      Finite.injective_iff_surjective.mp (shiftBoundedInner_injective i)⟩

theorem shiftBoundedInnerEquiv_volume {m k p : ℕ} (i : ℕ) (a : BoundedAnnuli m k p) :
    (shiftBoundedInnerEquiv i a).1 = a.1 :=
  rfl

end PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus
