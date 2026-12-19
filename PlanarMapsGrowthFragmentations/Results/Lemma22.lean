/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma22

/-!
# Lemma 22
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations

/-- **Lemma 22**: the statement is `Lemma22`. -/
theorem lemma22 : Lemma22 := by
  exact lemma22_of_corollaries corollary18 corollary19

end PlanarMapsGrowthFragmentations
