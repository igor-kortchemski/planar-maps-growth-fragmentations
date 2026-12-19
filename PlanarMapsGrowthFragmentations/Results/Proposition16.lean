/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition16

/-!
# Proposition 16
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations

/-- **Proposition 16**: the statement is `Proposition16`. -/
theorem proposition16 : Proposition16 := by
  exact T2b.proposition16_proof

end PlanarMapsGrowthFragmentations
