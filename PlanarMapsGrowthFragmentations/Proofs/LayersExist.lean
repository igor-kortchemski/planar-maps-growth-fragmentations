/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Peeling.ReachableRegions
public import PlanarMapsGrowthFragmentations.Layers.Algorithm
public import PlanarMapsGrowthFragmentations.Statements.Discrete

/-!
# Proof of `LayersExist`: auxiliary results

The existence of the regions of the holes, `ReachableRegions`, is a hypothesis.
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations

open PeelingD2

/-- There is a peeling by layers frozen below each level, if the holes have regions. -/
theorem layersExist_of (hR : ReachableRegions) : LayersExist :=
  fun c => ⟨layersAlgorithm hR c, layersAlgorithm_isLayers hR c⟩

end PlanarMapsGrowthFragmentations
