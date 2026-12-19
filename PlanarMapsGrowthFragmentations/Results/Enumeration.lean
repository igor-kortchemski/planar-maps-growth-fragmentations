/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Enumeration

/-!
# `Enumeration`
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations

/-- Companion result: the statement is `Enumeration`. -/
theorem enumeration : Enumeration := by
  exact Enumeration.main

end PlanarMapsGrowthFragmentations
