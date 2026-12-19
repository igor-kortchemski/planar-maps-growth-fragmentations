/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.MartingaleInputs
public import PlanarMapsGrowthFragmentations.Proofs.MartingaleVolume
public import PlanarMapsGrowthFragmentations.Results.Proposition5
public import PlanarMapsGrowthFragmentations.Results.PartitionFunction
public import PlanarMapsGrowthFragmentations.Weights.Comparisons
public import PlanarMapsGrowthFragmentations.Weights.Transitions

/-!
# Proof of Proposition 6: auxiliary results
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace PlanarMapsGrowthFragmentations
namespace MartingaleNode

/-- The nonnegative volume martingale, with its initial value, given the volume balance equation. -/
theorem volume_martingale_of_weights
    (hmeas : ∀ (A : PeelingAlgorithm) (T₀ : Triangulation) (n : ℕ),
      MeasurableSet {T : Triangulation | (A.explore T₀ n).Same (A.explore T n)})
    (hpos : ∀ m, 1 ≤ m → 0 < volumeWeight m)
    (hrec : ∀ m, 1 ≤ m → bNew m * (1 + volumeWeight (m + 1)) +
      ∑ k ∈ Finset.range m, bSplit m k * (volumeWeight (k + 1) + volumeWeight (m - k)) =
        volumeWeight m) (A : PeelingAlgorithm) (p : ℕ) (hp : 1 ≤ p) :
    (∀ n T, 0 ≤ A.V n T) ∧ (∀ T : Triangulation, T.perimeter = p → A.V 0 T = volumeWeight p) ∧
      Martingale A.V A.filtration (boltzmann p) := by
  have he : observable 1 volumeWeight A = A.V := by
    funext n T
    simp [observable, PeelingAlgorithm.V]
  refine ⟨?_, ?_, ?_⟩
  · rw [← he]
    exact observable_nonneg zero_le_one hpos A
  · intro T hT
    rw [← he, observable_zero, hT]
  · rw [← he]
    exact observable_martingale hmeas zero_le_one hpos hrec A p hp

/-- Proposition 6 given the volume identities, Proposition 5, and history measurability. -/
theorem proposition6_of_weights
    (hmeas : ∀ (A : PeelingAlgorithm) (T₀ : Triangulation) (n : ℕ),
      MeasurableSet {T : Triangulation | (A.explore T₀ n).Same (A.explore T n)})
    (hpos : ∀ m, 1 ≤ m → 0 < volumeWeight m)
    (hrec : ∀ m, 1 ≤ m → bNew m * (1 + volumeWeight (m + 1)) +
      ∑ k ∈ Finset.range m, bSplit m k * (volumeWeight (k + 1) + volumeWeight (m - k)) =
        volumeWeight m) (h5 : Proposition5) : Proposition6 := by
  intro A p hp
  let := boltzmannProbability p hp
  obtain ⟨hn, hzero, hm⟩ := volume_martingale_of_weights hmeas hpos hrec A p hp
  refine ⟨hn, hzero, hm, (uniformIntegrable_congr_ae (volume_ae_condExp h5 hpos A p hp hm)).mpr ?_⟩
  exact (integrable_innerVertices h5 p hp).uniformIntegrable_condExp_filtration

end MartingaleNode
end PlanarMapsGrowthFragmentations
