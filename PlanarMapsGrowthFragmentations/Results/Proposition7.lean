/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition7

/-!
# Proposition 7
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations

/-- **Proposition 7**: the statement is `Proposition7`. -/
theorem proposition7 : Proposition7 := by
  exact MartingaleNode.proposition7_of_weights MartingaleNode.measurableSet_history
    (fun _ => MartingaleNode.cycleWeight_pos) fun _ => K1Weights.cycleWeight_mean partitionFunction

end PlanarMapsGrowthFragmentations
