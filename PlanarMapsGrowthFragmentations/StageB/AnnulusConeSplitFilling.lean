/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.AnnulusConeSplit

/-!
# Rooted fillings after splitting a coned annulus

Reinserting the deleted triangle identifies the ordered holes with the two
rooted fillings and locates the apex mark on the surviving side.
-/

@[expose] public section

open Equiv PercolationLooptrees.Peeling
open scoped Classical

namespace PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus

open PeelingD2 WithHoles Counting RootStep

noncomputable section

variable {A : Annulus} {s t : Triangulation}

/-- Insertion extends the explicit isomorphism of the glued children to the
parent disk. -/
def splitConeInsertionIso [Fintype s.Dart] [Fintype t.Dart] [DecidableEq s.Dart]
    [DecidableEq t.Dart]
    (f : ConeGlueIso (glue (carrier t.toRootedMap) (carrier s.toRootedMap)) A.coneDeleted) :
    MapIso (splitTriangle s t).toRootedMap A.coneDisk.toRootedMap := by
  let e := Equiv.sumCongr f.darts (Equiv.refl Bool)
  have hi := ins_commutes f.darts f.edge f.vertex f.root
  have hd := delE_commutes A.coneDiskDelHyp
  refine ⟨e.trans (delE A.coneDiskDelHyp), rfl, ?_, ?_⟩
  · intro d
    exact (congrArg (delE A.coneDiskDelHyp) (hi.1 d)).trans (hd.1 (e d))
  · intro d
    exact (congrArg (delE A.coneDiskDelHyp) (hi.2 d)).trans (hd.2 (e d))

/-- The two explicit dart inclusions of a split are filling maps on the
ordered successor contours. -/
theorem splitTriangle_fillings [Fintype s.Dart] [Fintype t.Dart] [DecidableEq s.Dart]
    [DecidableEq t.Dart] {U : Triangulation} [Finite U.Dart]
    (e : MapIso (splitTriangle s t).toRootedMap U.toRootedMap) :
    let g₁ : s.Dart → U.Dart := e.darts ∘ (Sum.inl ∘ Sum.inr)
    let g₂ : t.Dart → U.Dart := e.darts ∘ (Sum.inl ∘ Sum.inl)
    ∃ c₁ c₂, ((start U.toRootedMap).peel U.root).holes = [c₁, c₂] ∧
      FillingMap c₁ s g₁ ∧ FillingMap c₂ t g₂ := by
  obtain ⟨_, hh⟩ := map_root_peel e
  obtain ⟨_, hholes⟩ := splitTriangle_contours s t
  rw [hholes] at hh
  dsimp only
  refine ⟨_, _, hh.symm, ?_, ?_⟩
  · refine fillingMap_of_embedding
      (e.darts.injective.comp (Sum.inl_injective.comp Sum.inr_injective)) List.map_map.symm
      (fun d => e.edge (Sum.inl (Sum.inr d))) ?_
    intro d hd
    have hn : ¬ (carrier s.toRootedMap).IsExt d := fun h => hd ((carrier_external _ _).mp h)
    have hng : ¬ (glue (carrier t.toRootedMap) (carrier s.toRootedMap)).IsExt (Sum.inr d) := by
      rw [glue_isExt]
      simpa using hn
    have hface := (insert_face_of_internal hng).trans (congrArg Sum.inl (glue_face_right hn))
    exact (congrArg e.darts hface).symm.trans (e.face _)
  · refine fillingMap_of_embedding
      (e.darts.injective.comp (Sum.inl_injective.comp Sum.inl_injective)) List.map_map.symm
      (fun d => e.edge (Sum.inl (Sum.inl d))) ?_
    intro d hd
    have hn : ¬ (carrier t.toRootedMap).IsExt d := fun h => hd ((carrier_external _ _).mp h)
    have hng : ¬ (glue (carrier t.toRootedMap) (carrier s.toRootedMap)).IsExt (Sum.inl d) := by
      rw [glue_isExt]
      simpa using hn
    have hface := (insert_face_of_internal hng).trans (congrArg Sum.inl (glue_face_left hn))
    exact (congrArg e.darts hface).symm.trans (e.face _)

variable {g : A.Remaining} (h : AnnularSplit.SplitData A.deleted g)

/-- In the first split orientation the second hole contains the coned H1
child, and its mark maps to the parent's mark. -/
theorem coneDisk_split_first (ho : (SplitPiece.first h).support A.remainingOuterRoot) :
    let D := (SplitPiece.first h).annulus h ho
    let S := (SplitPiece.second h).disk h (fun hn => hn ho)
    ∃ (c₁ c₂ : List A.coneDisk.Dart) (G : D.coneDisk.Dart → A.coneDisk.Dart),
      ((start A.coneDisk.toRootedMap).peel A.coneDisk.root).holes = [c₁, c₂] ∧
      A.coneDisk.IsFilling c₁ S ∧ FillingMap c₂ D.coneDisk G ∧ G D.coneMark = A.coneMark := by
  let D := (SplitPiece.first h).annulus h ho
  let S := (SplitPiece.second h).disk h (fun hn => hn ho)
  have : Finite A.coneDisk.Dart := inferInstanceAs (Finite A.ConeDart)
  have : Finite D.coneDisk.Dart := inferInstanceAs (Finite D.ConeDart)
  have : Finite S.Dart := inferInstanceAs (Finite {x // ¬ sP A.deleted g x})
  have : Fintype D.coneDisk.Dart := Fintype.ofFinite _
  have : Fintype S.Dart := Fintype.ofFinite _
  let dD : DecidableEq D.ConeDart := inferInstance
  let dS : DecidableEq {x // ¬ sP A.deleted g x} := inferInstance
  let e := @splitConeInsertionIso A S D.coneDisk _ _ dS dD (splitConeFirstGlue h ho)
  obtain ⟨c₁, c₂, hc, h₁, h₂⟩ := @splitTriangle_fillings S D.coneDisk _ _ dS dD _ _ e
  exact ⟨c₁, c₂, _, hc, h₁.isFilling, h₂, rfl⟩

/-- In the second split orientation the first hole contains the coned H1
child, and its mark maps to the parent's mark. -/
theorem coneDisk_split_second (ho : (SplitPiece.second h).support A.remainingOuterRoot) :
    let D := (SplitPiece.second h).annulus h ho
    let S := (SplitPiece.first h).disk h (fun hn => ho hn)
    ∃ (c₁ c₂ : List A.coneDisk.Dart) (G : D.coneDisk.Dart → A.coneDisk.Dart),
      ((start A.coneDisk.toRootedMap).peel A.coneDisk.root).holes = [c₁, c₂] ∧
      FillingMap c₁ D.coneDisk G ∧ G D.coneMark = A.coneMark ∧ A.coneDisk.IsFilling c₂ S := by
  let D := (SplitPiece.second h).annulus h ho
  let S := (SplitPiece.first h).disk h (fun hn => ho hn)
  have : Finite A.coneDisk.Dart := inferInstanceAs (Finite A.ConeDart)
  have : Finite D.coneDisk.Dart := inferInstanceAs (Finite D.ConeDart)
  have : Finite S.Dart := inferInstanceAs (Finite {x // sP A.deleted g x})
  have : Fintype D.coneDisk.Dart := Fintype.ofFinite _
  have : Fintype S.Dart := Fintype.ofFinite _
  let dD : DecidableEq D.ConeDart := inferInstance
  let dS : DecidableEq {x // sP A.deleted g x} := inferInstance
  let e := @splitConeInsertionIso A D.coneDisk S _ _ dD dS (splitConeSecondGlue h ho)
  obtain ⟨c₁, c₂, hc, h₁, h₂⟩ := @splitTriangle_fillings D.coneDisk S _ _ dD dS _ _ e
  exact ⟨c₁, c₂, _, hc, h₁, rfl, h₂.isFilling⟩

end
end PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus
