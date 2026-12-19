/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.AnnulusSplitRecovery

/-!
# The oriented outcome of an annular split

The orientation records which of the two canonically rooted components
contains the old outer boundary, including when both perimeters agree.
-/

@[expose] public section

open Set PercolationLooptrees.Peeling
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace StageB.Corollary26.Annulus

variable {A B : Annulus} {g : A.Remaining} {g' : B.Remaining}

/-- The two-rooted child obtained by retaining the outer face. -/
noncomputable def splitAnnulus (h : AnnularSplit.SplitData A.deleted g) : Annulus :=
  if ho : sP A.deleted g A.remainingOuterRoot then (SplitPiece.first h).annulus h ho
  else (SplitPiece.second h).annulus h ho

/-- The ordinary disk swallowed by the split. -/
noncomputable def splitDisk (h : AnnularSplit.SplitData A.deleted g) : Triangulation :=
  if ho : sP A.deleted g A.remainingOuterRoot then
    (SplitPiece.second h).disk h (fun hn => hn ho)
  else (SplitPiece.first h).disk h ho

theorem splitDisk_finite (h : AnnularSplit.SplitData A.deleted g) :
    Finite (splitDisk h).Dart := by
  unfold splitDisk
  split
  · exact inferInstanceAs (Finite {x // (SplitPiece.second h).support x})
  · exact inferInstanceAs (Finite {x // (SplitPiece.first h).support x})

/-- The oriented split preserves the outer perimeter and the total volume. -/
theorem split_sizes (h : AnnularSplit.SplitData A.deleted g) :
    (splitAnnulus h).perimeter = A.perimeter ∧
      (splitDisk h).perimeter + (splitAnnulus h).innerPerimeter = A.innerPerimeter + 1 ∧
      (splitAnnulus h).volume + (splitDisk h).innerVertices = A.volume ∧
      Nat.card (splitAnnulus h).Dart < Nat.card A.Dart := by
  by_cases ho : sP A.deleted g A.remainingOuterRoot
  · unfold splitAnnulus splitDisk
    rw [dite_eq_left ho, dite_eq_left ho]
    refine ⟨(SplitPiece.first h).annulus_perimeter h ho, ?_, split_volume_first h ho, ?_⟩
    · have h₁ := (SplitPiece.first h).annulus_innerPerimeter h ho
      have h₂ := (SplitPiece.second h).disk_perimeter h (fun hn => hn ho)
      exact (congrArg₂ (· + ·) h₂ h₁).trans ((Nat.add_comm _ _).trans (split_perimeters h))
    · exact split_darts_lt (SplitPiece.first h)
  · unfold splitAnnulus splitDisk
    rw [dite_eq_right ho, dite_eq_right ho]
    refine ⟨(SplitPiece.second h).annulus_perimeter h ho, ?_, ?_, ?_⟩
    · have h₁ := (SplitPiece.first h).disk_perimeter h ho
      have h₂ := (SplitPiece.second h).annulus_innerPerimeter h ho
      exact (congrArg₂ (· + ·) h₁ h₂).trans (split_perimeters h)
    · rw [add_comm]
      exact split_volume_second h ho
    · exact split_darts_lt (SplitPiece.second h)

/-- The annular child, the disk and the orientation determine the parent. -/
theorem split_iso {h : AnnularSplit.SplitData A.deleted g}
    {h' : AnnularSplit.SplitData B.deleted g'}
    (hor : sP A.deleted g A.remainingOuterRoot ↔ sP B.deleted g' B.remainingOuterRoot)
    (han : (splitAnnulus h).Iso (splitAnnulus h')) (hd : (splitDisk h).Iso (splitDisk h')) :
    A.Iso B := by
  by_cases ho : sP A.deleted g A.remainingOuterRoot
  · have ho' := hor.mp ho
    unfold splitAnnulus at han
    unfold splitDisk at hd
    rw [dite_eq_left ho, dite_eq_left ho'] at han hd
    obtain ⟨e₁, he₁⟩ := SplitPiece.annulus_iso han
    obtain ⟨e₂⟩ := Counting.iso_mapIso hd
    apply SplitPiece.split_recover e₁ e₂
    exact (SplitPiece.gluedEquiv_first e₁ e₂ ⟨A.remainingOuterRoot, ho⟩).trans
      (congrArg Subtype.val he₁)
  · have ho' := fun hb => ho (hor.mpr hb)
    unfold splitAnnulus at han
    unfold splitDisk at hd
    rw [dite_eq_right ho, dite_eq_right ho'] at han hd
    obtain ⟨e₁⟩ := Counting.iso_mapIso hd
    obtain ⟨e₂, he₂⟩ := SplitPiece.annulus_iso han
    apply SplitPiece.split_recover e₁ e₂
    exact (SplitPiece.gluedEquiv_second e₁ e₂ ⟨A.remainingOuterRoot, ho⟩).trans
      (congrArg Subtype.val he₂)

end StageB.Corollary26.Annulus
end PlanarMapsGrowthFragmentations
