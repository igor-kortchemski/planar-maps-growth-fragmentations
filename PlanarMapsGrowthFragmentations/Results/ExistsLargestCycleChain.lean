/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.ExistsLargestCycleChain

/-!
# `ExistsLargestCycleChain`
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations

/-- Companion result: the statement is `ExistsLargestCycleChain`. -/
theorem existsLargestCycleChain : ExistsLargestCycleChain := by
  exact ExistsLargestCycleChainProof.existsLargestCycleChain_proof

end PlanarMapsGrowthFragmentations
