/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.UIPTExists

/-!
# `UIPTExists`
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations

/-- Companion result: the statement is `UIPTExists`. -/
theorem uiptExists : UIPTExists := by
  exact UIPT.Transfer.exists_polygon_uipt

end PlanarMapsGrowthFragmentations
