/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition3

/-!
# Proposition 3
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations

/-- **Proposition 3**: the statement is `Proposition3`. -/
theorem proposition3 : Proposition3 := by
  intro A T₀ n
  exact ⟨Proposition3Finite.proposition3_finite PeelingD2.reachableRegions A T₀ n,
    Proposition3Infinite.infiniteLaw_holds A T₀ n⟩

end PlanarMapsGrowthFragmentations
