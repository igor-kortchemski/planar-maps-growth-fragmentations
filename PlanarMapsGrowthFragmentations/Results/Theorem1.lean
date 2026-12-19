/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Theorem1

/-!
# Theorem 1
-/

@[expose] public section

universe u

namespace PlanarMapsGrowthFragmentations

/-- **Theorem 1**: the statement is `Theorem1`. -/
theorem theorem1 : Theorem1.{u} := by
  exact theorem1_of_inputs
    { corollary19 := corollary19, lemma22 := lemma22, summability := bertoinUniformSummability }

end PlanarMapsGrowthFragmentations
