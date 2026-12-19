/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition9

/-!
# Proposition 9
-/

@[expose] public section

universe u v

namespace PlanarMapsGrowthFragmentations

/-- **Proposition 9**: the statement is `Proposition9`. -/
theorem proposition9 : Proposition9.{u, v} := by
  exact D61.proposition9_proof

end PlanarMapsGrowthFragmentations
