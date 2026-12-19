/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition11

/-!
# Proposition 11
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations

/-- **Proposition 11**: the statement is `Proposition11`. -/
theorem proposition11 : Proposition11 := by
  exact MartingaleNode.proposition11_of_uipt_history MartingaleNode.measurableSet_history
    MartingaleNode.uipt_history fun _ => MartingaleNode.cycleWeight_pos

end PlanarMapsGrowthFragmentations
