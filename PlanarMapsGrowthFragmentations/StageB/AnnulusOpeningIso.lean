/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaH3Terminal
public import PlanarMapsGrowthFragmentations.StageB.LemmaH3ContactCount

/-!
# Transport of terminal contact openings

The restricted terminal census can test a contact on any rooted annular
representative. The cut preserves the index-one starting vertex by rooted
isomorphism.
-/

@[expose] public section

open Set Equiv Equiv.Perm
open scoped Classical

namespace PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus

open Counting
open PercolationLooptrees.Peeling

/-- An isomorphism of annuli induces an isomorphism of their contact openings. -/
theorem openContact_congr {A D : Annulus} (h : A.Iso D)
    (hA : A.FirstContact) (hD : D.FirstContact) :
    (A.openContact hA).Iso (D.openContact hD) := by
  obtain ⟨e, he⟩ := h
  let f : A.Remaining ≃ D.Remaining := e.darts.subtypeEquiv fun d => by
    change (d ≠ A.innerRoot ∧ d ≠ A.edge A.innerRoot) ↔
      (e.darts d ≠ D.innerRoot ∧ e.darts d ≠ D.edge D.innerRoot)
    rw [← he, ← e.edge]
    exact ⟨fun h => ⟨fun hh => h.1 (e.darts.injective hh), fun hh => h.2 (e.darts.injective hh)⟩,
      fun h => ⟨fun hh => h.1 (congrArg e.darts hh), fun hh => h.2 (congrArg e.darts hh)⟩⟩
  have hedge (d : A.Remaining) : f (A.deleted.edge d) = D.deleted.edge (f d) :=
    Subtype.ext (e.edge d.val)
  have hc : f A.deleted.t2 = D.deleted.t2 := by
    apply Subtype.ext
    have hh := congrArg e.darts A.deleted_t2_val
    rw [e.face, e.face, he, ← D.deleted_t2_val] at hh
    exact hh
  have hroot : f A.deleted.root = D.deleted.root := by
    have hh := hedge A.deleted.t2
    rw [hc] at hh
    change f (A.deleted.edge (A.deleted.edge A.deleted.root)) =
      D.deleted.edge (D.deleted.edge D.deleted.root) at hh
    rw [A.deleted_valid.1, D.deleted_valid.1] at hh
    exact hh
  have hcorner : f hA.outerCorner = hD.outerCorner := by
    apply Subtype.ext
    apply D.outerSimple
    · exact (e.external_iff hA.outerCorner.val).mp hA.outer
    · exact hD.outer
    · have hsc := (MapIso.cycle_iff e.darts e.vertex A.deleted.t2.val hA.outerCorner.val).mp
        hA.sameVertex
      have hh := congrArg Subtype.val hc
      change e.darts A.deleted.t2.val = D.deleted.t2.val at hh
      rw [hh] at hsc
      exact Quotient.sound (hsc.symm.trans hD.sameVertex)
  have hv (d : A.Remaining) : f (A.deleted.vertex d) = D.deleted.vertex (f d) := by
    apply Subtype.ext
    change e.darts (delV A.innerCarrier d.val) = delV D.innerCarrier (e.darts d.val)
    change e.darts (Equiv.swap (A.edge A.innerRoot) (A.face A.innerRoot)
      (Equiv.swap A.innerRoot (A.vertex A.innerRoot) (A.vertex d.val))) =
      Equiv.swap (D.edge D.innerRoot) (D.face D.innerRoot)
        (Equiv.swap D.innerRoot (D.vertex D.innerRoot) (D.vertex (e.darts d.val)))
    rw [equiv_swap, equiv_swap, e.edge, e.face, e.vertex, e.vertex, he]
  refine ⟨f, hroot, fun d => ⟨hedge d, ?_⟩⟩
  change f (Equiv.swap A.deleted.t2 hA.outerCorner (A.deleted.vertex d)) =
    Equiv.swap D.deleted.t2 hD.outerCorner (D.deleted.vertex (f d))
  rw [equiv_swap, hc, hcorner]
  exact congrArg (Equiv.swap D.deleted.t2 hD.outerCorner) (hv (show A.Remaining from d))

/-- A terminal bound on a representative implies the bad-terminal
predicate for its bounded census class. -/
theorem badTerminalBounded_of_representative {m k p r s : ℕ} (a : BoundedAnnuli m k p)
    {A : Annulus} (he : A.Iso (boundedRep a)) (h : A.FirstContact)
    (hb : A.openContact h ∈ LemmaF.boundarySmallBall 1 r s) :
    BadTerminalBounded a r s := by
  obtain ⟨e, he'⟩ := he
  let D := boundedRep a
  have hu : e.darts A.deleted.t2.val = D.deleted.t2.val := by
    rw [A.deleted_t2_val, e.face, e.face, he', D.deleted_t2_val]
  have hv : D.origin D.deleted.t2.val ∈ D.boundaryVertices := by
    refine ⟨e.darts h.outerCorner.val, ?_, (e.external_iff _).mp h.outer⟩
    have hs := (MapIso.cycle_iff e.darts e.vertex _ _).mp h.sameVertex
    rw [hu] at hs
    exact Quotient.sound hs.symm
  have hd := firstContact_of_outer D hv
  let t : terminalCensus a.1.val k p := ⟨a.2.1, hd⟩
  let hD : D.FirstContact := Classical.choice t.property
  refine ⟨hd, ?_⟩
  have hIso : (D.openContact hD).Iso (Quotient.out (terminalRecord t).1.val) :=
    Quotient.exact (Quotient.out_eq (terminalRecord t).1.val).symm
  exact boundarySmallBall_of_iso hIso (boundarySmallBall_of_iso
    (openContact_congr ⟨e, he'⟩ h hD) hb)

end PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus
