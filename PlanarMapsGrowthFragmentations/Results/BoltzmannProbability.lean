/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.BoltzmannProbability

/-!
# `BoltzmannProbability`
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations

/-- Companion result: the statement is `BoltzmannProbability`. -/
theorem boltzmannProbability : BoltzmannProbability := by
  exact BoltzmannProbability.of_partitionFunction PartitionFunction.main

end PlanarMapsGrowthFragmentations
