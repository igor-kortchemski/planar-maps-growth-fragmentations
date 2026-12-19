/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Theorem2

/-!
# Theorem 2
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations

/-- **Theorem 2**: the statement is `Theorem2`. -/
theorem theorem2 : Theorem2 := by
  exact T2b.theorem2_proof

end PlanarMapsGrowthFragmentations
