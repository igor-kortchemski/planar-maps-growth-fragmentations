/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary18

/-!
# Corollary 18
-/

@[expose] public section

universe u

namespace PlanarMapsGrowthFragmentations

/-- **Corollary 18**: the statement is `Corollary18`. -/
theorem corollary18 : Corollary18.{u} := by
  exact Corollary18Node.corollary18_of_chronological

end PlanarMapsGrowthFragmentations
