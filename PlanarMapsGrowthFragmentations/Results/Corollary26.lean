/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary26

/-!
# Corollary 26
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations

/-- **Corollary 26**. -/
theorem corollary26 : Corollary26 := by
  exact StageB.Corollary26.corollary26_of_h2 h2

end PlanarMapsGrowthFragmentations
