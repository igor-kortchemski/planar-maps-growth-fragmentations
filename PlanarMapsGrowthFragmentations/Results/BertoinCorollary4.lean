/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.BertoinCorollary4

/-!
# `BertoinCorollary4`
-/

@[expose] public section

universe u

namespace PlanarMapsGrowthFragmentations

/-- Companion result: the statement is `BertoinCorollary4`. -/
theorem bertoinCorollary4 : BertoinCorollary4.{u} := by
  intro γ c hγ hc Ω _ μ _ ξ hξ
  exact Generations.bertoinCorollary4_of_inputs hξ hγ hc
    (CellCanonical.cellGenerationLaw hξ hγ hc) Generations.kappaNegative

end PlanarMapsGrowthFragmentations
