/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary4

/-!
# Corollary 4
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations

/-- **Corollary 4**: the statement is `Corollary4`. -/
theorem corollary4 : Corollary4 := by
  exact MartingaleNode.corollary4_of_uipt_history MartingaleNode.measurableSet_history
    MartingaleNode.uipt_history

end PlanarMapsGrowthFragmentations
