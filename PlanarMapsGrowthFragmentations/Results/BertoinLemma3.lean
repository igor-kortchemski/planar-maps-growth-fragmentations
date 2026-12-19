/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.BertoinLemma3

/-!
# `BertoinLemma3`
-/

@[expose] public section

universe u

namespace PlanarMapsGrowthFragmentations

/-- Companion result: the statement is `BertoinLemma3`. -/
theorem bertoinLemma3 : BertoinLemma3.{u} := by
  intro γ c hγ hc Ω _ μ _ ξ hξ q hq
  exact Generations.bertoinLemma3_of_inputs hξ (CellCanonical.cellGenerationLaw hξ hγ hc)
    Generations.kappaNegative hq

end PlanarMapsGrowthFragmentations
