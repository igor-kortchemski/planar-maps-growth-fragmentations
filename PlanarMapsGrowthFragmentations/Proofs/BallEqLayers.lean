/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Peeling.ReachableRegions
public import PlanarMapsGrowthFragmentations.Layers.Ball
public import PlanarMapsGrowthFragmentations.Statements.Discrete

/-!
# Proof of `BallEqLayers`: auxiliary results

The existence of the regions of the holes, `ReachableRegions`, is a hypothesis.
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations

open PeelingD2

/-- Equation (27), if the holes have regions. -/
theorem ballEqLayers_of (hR : ReachableRegions) : BallEqLayers := by
  intro A hA T r
  obtain ⟨n, ht, he, hb⟩ := ballState_theta hR hA T r
  have hh := explore_reachable A T n
  have hv := valid_of_reachable hh
  obtain ⟨R, hr⟩ := hR T _ hh
  refine ⟨by rw [ht]; exact WithTop.coe_ne_top, ?_⟩
  rw [he]
  exact ⟨hb.faces_eq hr hv, hr.nodup_dartSets hv, hb.holes_eq hr hv⟩

end PlanarMapsGrowthFragmentations
