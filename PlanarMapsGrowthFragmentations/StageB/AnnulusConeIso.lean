/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.AnnulusConeRecovery

/-!
# Transport of coning under a two-root annular isomorphism
-/

@[expose] public section

open Set Equiv Equiv.Perm
open scoped Classical

namespace PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus

open AnnulusCone Counting

variable {A D : Annulus} (e : MapIso A.toRootedMap D.toRootedMap)

private theorem rim_iff (d : A.Dart) :
    Hole A.coneBase d ↔ Hole D.coneBase (e.darts d) :=
  (A.coneBase_hole d).trans ((e.external_iff d).trans (D.coneBase_hole _).symm)

private def rimIso : Rim A.coneBase ≃ Rim D.coneBase :=
  e.darts.subtypeEquiv (rim_iff e)

private theorem rimIso_face (d : Rim A.coneBase) :
    rimIso e (rimFace A.coneBase d) = rimFace D.coneBase (rimIso e d) :=
  Subtype.ext (e.face d.val)

private def coneDartsIso : A.ConeDart ≃ D.ConeDart :=
  Equiv.sumCongr (Equiv.sumCongr e.darts (rimIso e)) (rimIso e)

/-- Coning transports an isomorphism of annuli to an isomorphism of the
marked disks. -/
theorem exists_coneIso_of_iso (h : A.Iso D) :
    ∃ f : MapIso A.coneDisk.toRootedMap D.coneDisk.toRootedMap,
      f.darts A.coneMark = D.coneMark := by
  obtain ⟨e, he⟩ := h
  let f : A.coneDisk.Dart ≃ D.coneDisk.Dart := coneDartsIso e
  have hedge (d : A.coneDisk.Dart) :
      f (A.coneDisk.edge d) = D.coneDisk.edge (f d) := by
    rcases d with (d | d) | d
    · exact congrArg (old D.coneBase) (e.edge d)
    · rfl
    · rfl
  have hface (d : A.coneDisk.Dart) :
      f (A.coneDisk.face d) = D.coneDisk.face (f d) := by
    change f ((cone A.coneBase).face d) = (cone D.coneBase).face (f d)
    rcases d with (d | d) | d
    · change f ((cone A.coneBase).face (old A.coneBase d)) =
        (cone D.coneBase).face (old D.coneBase (e.darts d))
      rw [cone_face_old, cone_face_old]
      by_cases h : Hole A.coneBase d
      · rw [dite_eq_left h, dite_eq_left ((rim_iff e d).mp h)]
        exact congrArg (spoke D.coneBase) (rimIso_face e ⟨d, h⟩)
      · rw [dite_eq_right h, dite_eq_right (mt (rim_iff e d).mpr h)]
        exact congrArg (old D.coneBase) (e.face d)
    · change f ((cone A.coneBase).face (spoke A.coneBase d)) =
        (cone D.coneBase).face (spoke D.coneBase (rimIso e d))
      rw [cone_face_spoke, cone_face_spoke]
      apply congrArg (centre D.coneBase)
      apply (rimFace D.coneBase).injective
      rw [← rimIso_face, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · rfl
  refine ⟨⟨f, congrArg (old D.coneBase) he, hedge, ?_⟩, ?_⟩
  · intro d
    have hh := hface (A.coneDisk.edge d)
    change f (A.coneDisk.face (A.coneDisk.edge d)) =
      D.coneDisk.face (f (A.coneDisk.edge d)) at hh
    rw [hedge, ← PeelingD2.vertex_eq_face_edge, ← PeelingD2.vertex_eq_face_edge] at hh
    exact hh
  · apply congrArg (centre D.coneBase)
    apply Subtype.ext
    change e.darts (A.edge A.root) = D.edge D.root
    rw [e.edge, e.root]

end PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus
