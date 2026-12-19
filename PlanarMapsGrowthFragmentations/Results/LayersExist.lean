/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.LayersExist

/-!
# `LayersExist`
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations

/-- Companion result: the statement is `LayersExist`. -/
theorem layersExist : LayersExist := by
  exact layersExist_of PeelingD2.reachableRegions

end PlanarMapsGrowthFragmentations
