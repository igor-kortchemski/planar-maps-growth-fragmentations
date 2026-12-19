/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.ExistsCellSystem

/-!
# `ExistsCellSystem`
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations

/-- Companion result: the statement is `ExistsCellSystem`. -/
theorem existsCellSystem : ExistsCellSystem := by
  exact Xi.exists_driving

end PlanarMapsGrowthFragmentations
