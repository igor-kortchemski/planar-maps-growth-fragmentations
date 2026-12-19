/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.PsiDrift

/-!
# `PsiDrift`
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations

/-- Companion result: the statement is `PsiDrift`. -/
theorem psiDrift : PsiDrift := by
  exact K2.psiDrift_proof

end PlanarMapsGrowthFragmentations
