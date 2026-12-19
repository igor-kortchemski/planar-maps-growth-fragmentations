/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.AnnulusGrowth

/-!
# Counting the annular growth step

The new inner perimeter is larger by one. The new boundary vertex was
previously counted in the volume.
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace StageB.Corollary26.Annulus

/-- The subcensus in which peeling the inner root discovers a vertex on neither boundary. -/
def growthCensus (n k p : ℕ) : Set (census n k p) :=
  {a | (Quotient.out a.val).IsGrowth}

private noncomputable def growthChild {n k p : ℕ} (a : growthCensus (n + 1) k p) :
    census n (k + 1) p := by
  let A := Quotient.out a.val.val
  let B := A.grow a.property
  obtain ⟨hv, hk, hp⟩ := census_out a.val
  obtain ⟨hk', hp', hv'⟩ := A.grow_size a.property
  change B.volume + 1 = A.volume at hv'
  change A.volume = n + 1 at hv
  exact ⟨Quotient.mk _ B, ⟨B, ⟨by omega, hk'.trans (congrArg (· + 1) hk), hp'.trans hp⟩, rfl⟩⟩

/-- The child in a growth step determines the parent at fixed perimeters and volume. -/
theorem growthCensus_card_le (n k p : ℕ) :
    (growthCensus (n + 1) k p).ncard ≤ (census n (k + 1) p).ncard := by
  let : Finite ↑(census n (k + 1) p) := census_finite _ _ _
  apply Nat.card_le_card_of_injective (@growthChild n k p)
  intro a b hab
  have h := congrArg Subtype.val hab
  have he : ((Quotient.out a.val.val).grow a.property).Iso
      ((Quotient.out b.val.val).grow b.property) := Quotient.exact h
  exact Subtype.ext (Subtype.ext ((Quotient.out_eq a.val.val).symm.trans
    ((Quotient.sound (grow_iso he)).trans (Quotient.out_eq b.val.val))))

/-- A growth step requires a vertex counted in the original annular volume. -/
theorem growthCensus_zero (k p : ℕ) : growthCensus 0 k p = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  intro a h
  have he := ((Quotient.out a.val).grow_size h).2.2
  rw [(census_out a).1] at he
  omega

end StageB.Corollary26.Annulus
end PlanarMapsGrowthFragmentations
