/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.AnnulusOpening
public import PlanarMapsGrowthFragmentations.Counting.BGWTransport

/-!
# Counting terminal annular peeling steps

The opened polygon has unchanged volume. Its root and an index on the old
outer face suffice to reconstruct the annulus.
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace StageB.Corollary26.Annulus

/-- The subcensus in which peeling the inner root makes contact with the outer face. -/
def terminalCensus (n k p : ℕ) : Set (census n k p) :=
  {a | Nonempty (Quotient.out a.val).FirstContact}

/-- Encode a terminal annulus by its opened disk and old outer index. -/
noncomputable def terminalRecord {n k p : ℕ} (a : terminalCensus n k p) :
    triangulations n (k + p + 1) × Fin p := by
  let A := Quotient.out a.val.val
  let h : A.FirstContact := Classical.choice a.property
  obtain ⟨hv, hk, hp⟩ := census_out a.val
  let T := A.openContact h
  have hfin : Finite T.Dart := inferInstanceAs (Finite A.Remaining)
  have hn : T.innerVertices = n := (A.openContact_volume h).trans hv
  have hper : T.perimeter = k + p + 1 := (A.openContact_perimeter h).trans (by rw [hk, hp])
  exact ⟨⟨Quotient.mk _ T, ⟨T, ⟨hfin, hper, hn⟩, rfl⟩⟩,
    finCongr hp (A.openContact_index h)⟩

/-- Terminal annuli are recovered from their rooted disk and marked outer index. -/
theorem terminalRecord_injective (n k p : ℕ) : Function.Injective (@terminalRecord n k p) := by
  intro a b hab
  let A := Quotient.out a.val.val
  let B := Quotient.out b.val.val
  let hA : A.FirstContact := Classical.choice a.property
  let hB : B.FirstContact := Classical.choice b.property
  have himg := congrArg (fun x : triangulations n (k + p + 1) × Fin p => x.1.val) hab
  change Quotient.mk Triangulation.isoSetoid (A.openContact hA) =
    Quotient.mk Triangulation.isoSetoid (B.openContact hB) at himg
  obtain ⟨e⟩ := Counting.iso_mapIso (Quotient.exact himg)
  have hidx := congrArg (fun x : triangulations n (k + p + 1) × Fin p => x.2.val) hab
  change (A.openContact_index hA).val = (B.openContact_index hB).val at hidx
  have hk : A.innerPerimeter = B.innerPerimeter :=
    (census_out a.val).2.1.trans (census_out b.val).2.1.symm
  have h := openContact_iso hk hidx e
  exact Subtype.ext (Subtype.ext ((Quotient.out_eq a.val.val).symm.trans
    ((Quotient.sound h).trans (Quotient.out_eq b.val.val))))

/-- Terminal annuli inject into ordinary polygons with a mark among the `p` old outer darts. -/
theorem terminalCensus_card_le (n k p : ℕ) :
    (terminalCensus n k p).ncard ≤ p * (triangulations n (k + p + 1)).ncard := by
  let : Finite ↑(triangulations n (k + p + 1)) := Enumeration.finite_triangulations _ _
  have h := Nat.card_le_card_of_injective _ (terminalRecord_injective n k p)
  rw [Nat.card_prod, Nat.card_fin, mul_comm] at h
  exact h

end StageB.Corollary26.Annulus
end PlanarMapsGrowthFragmentations
