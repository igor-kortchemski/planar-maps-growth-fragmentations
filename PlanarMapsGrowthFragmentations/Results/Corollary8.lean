/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary8

/-!
# Corollary 8
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations

/-- **Corollary 8**: the statement is `Corollary8`. -/
theorem corollary8 : Corollary8 := by
  exact MartingaleNode.corollary8_of_uipt_history MartingaleNode.measurableSet_history
    MartingaleNode.uipt_history fun _ => MartingaleNode.cycleWeight_pos

end PlanarMapsGrowthFragmentations
