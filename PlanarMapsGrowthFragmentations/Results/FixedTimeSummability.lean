/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.FixedTimeSummability

/-!
# `FixedTimeSummability`
-/

@[expose] public section

universe u

namespace PlanarMapsGrowthFragmentations

/-- Companion result: the statement is `FixedTimeSummability`. -/
theorem fixedTimeSummability : FixedTimeSummability.{u} := by
  exact FixedTime.fixedTimeSummability_proved

end PlanarMapsGrowthFragmentations
