/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition6

/-!
# Proposition 6
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations

/-- **Proposition 6**: the statement is `Proposition6`. -/
theorem proposition6 : Proposition6 := by
  exact MartingaleNode.proposition6_of_weights MartingaleNode.measurableSet_history
    (fun _ hm => K1Weights.volumeWeight_pos hm)
    (fun _ hm => K1Weights.volumeWeight_mean partitionFunction hm) proposition5

end PlanarMapsGrowthFragmentations
