/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.FiniteExtinction

/-!
# `FiniteExtinction`
-/

@[expose] public section

universe u

namespace PlanarMapsGrowthFragmentations

/-- Companion result: the statement is `FiniteExtinction`. -/
theorem finiteExtinction : FiniteExtinction.{u} := by
  intro Ω _ μ _ ξ hξ
  exact Generations.finiteExtinction_of_inputs hξ zero_lt_one
    (CellCanonical.cellGenerationLaw hξ (by norm_num) zero_lt_one) Generations.kappaNegative

end PlanarMapsGrowthFragmentations
