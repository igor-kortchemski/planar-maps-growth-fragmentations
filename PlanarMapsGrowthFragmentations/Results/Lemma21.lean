/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma21

/-!
# Lemma 21
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations

/-- **Lemma 21**: the statement is `Lemma21`. -/
theorem lemma21 : Lemma21 := by
  exact lemma21_of_corollary18 corollary18

end PlanarMapsGrowthFragmentations
