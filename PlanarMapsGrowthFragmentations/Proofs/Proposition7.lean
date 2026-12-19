/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.MartingaleInputs
public import PlanarMapsGrowthFragmentations.Proofs.MartingaleDrift

/-!
# Proof of Proposition 7: auxiliary results
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace PlanarMapsGrowthFragmentations
namespace MartingaleNode

/-- Proposition 7 given history measurability and the cycle weight identities. -/
theorem proposition7_of_weights
    (hmeas : ∀ (A : PeelingAlgorithm) (T₀ : Triangulation) (n : ℕ),
      MeasurableSet {T : Triangulation | (A.explore T₀ n).Same (A.explore T n)})
    (hpos : ∀ m, 1 ≤ m → 0 < cycleWeight m)
    (hrec : ∀ m, 1 ≤ m → bNew m * cycleWeight (m + 1) +
      ∑ k ∈ Finset.range m, bSplit m k * (cycleWeight (k + 1) + cycleWeight (m - k)) =
        cycleWeight m) : Proposition7 := by
  intro A p hp
  have he : observable 0 cycleWeight A = A.M := by
    funext n T
    simp [observable, PeelingAlgorithm.M]
  refine ⟨?_, ?_, ?_⟩
  · rw [← he]
    exact observable_nonneg le_rfl hpos A
  · intro T hT
    rw [← he, observable_zero, hT]
  · rw [← he]
    exact observable_martingale hmeas le_rfl hpos (by simpa only [zero_add] using hrec) A p hp

end MartingaleNode
end PlanarMapsGrowthFragmentations
