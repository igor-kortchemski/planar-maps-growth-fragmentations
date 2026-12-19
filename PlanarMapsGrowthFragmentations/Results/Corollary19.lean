/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary19

/-!
# Corollary 19
-/

@[expose] public section

universe u

namespace PlanarMapsGrowthFragmentations

/-- **Corollary 19**: the statement is `Corollary19`. -/
theorem corollary19 : Corollary19.{u} := by
  exact Corollary19Node.corollary19_of_twigStoppedHeightApproximation
    Corollary18Node.twigStoppedHeightApproximation

end PlanarMapsGrowthFragmentations
