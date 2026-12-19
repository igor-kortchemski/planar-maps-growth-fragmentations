/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma24

/-!
# Lemma 24
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations

/-- **Lemma 24**. -/
theorem lemma24 : Lemma24 := by
  exact lemma24_of_proposition23 proposition23

end PlanarMapsGrowthFragmentations
