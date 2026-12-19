/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Statements.Discrete
public import PlanarMapsGrowthFragmentations.Peeling.ReachableRegions
public import PlanarMapsGrowthFragmentations.Proofs.Proposition3Finite
public import PlanarMapsGrowthFragmentations.Proofs.Proposition3InfiniteStep
public import PlanarMapsGrowthFragmentations.Results.PartitionFunction
public import PlanarMapsGrowthFragmentations.Weights.Transitions

/-!
# Proof of Proposition 3

The finite half is `proposition3_finite`, and the infinite half is
`Proposition3Infinite.infiniteLaw`. Their inputs are the existence of the regions of the reachable
states and the harmonicity of `f`.
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations

namespace Proposition3Infinite

/-- The finite half of Proposition 3, in the form used for the infinite half. -/
theorem finiteLaw : FiniteLaw := by
  intro A T₀ n
  have h := Proposition3Finite.proposition3_finite PeelingD2.reachableRegions A T₀ n
  dsimp only at h ⊢
  refine ⟨h.1, fun B hB => ?_⟩
  rw [h.2 B hB, h.1]

/-- The harmonicity of `f`. -/
theorem cycleHarmonic : CycleHarmonic := fun _ hm =>
  K1Weights.cycleWeight_mean partitionFunction hm

/-- The infinite half of Proposition 3. -/
theorem infiniteLaw_holds : InfiniteLaw :=
  infiniteLaw PeelingD2.reachableRegions finiteLaw cycleHarmonic

end Proposition3Infinite

end PlanarMapsGrowthFragmentations
