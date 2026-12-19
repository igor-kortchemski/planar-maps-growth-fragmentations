/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition12

/-!
# Proposition 12
-/

@[expose] public section

universe u

namespace PlanarMapsGrowthFragmentations

/-- **Proposition 12**: the statement is `Proposition12`. -/
theorem proposition12 : Proposition12.{u} := by
  exact proposition12_of_lemma13 lemma13

end PlanarMapsGrowthFragmentations
