/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.ExponentsGammaSign

/-!
# Proof of `KappaFormula`: auxiliary results

The Beta computation, the dislocation-measure formulas, and the sign determination are combined.
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations

/-- The formulas and sign set for the exponent `κ`. -/
theorem kappaFormula_proof : KappaFormula := by
  refine ⟨?_, ?_, K2.set_pos_kappa_nonpos⟩
  · intro q hq
    exact ⟨K2.kappa_eq_integral hq, K2.kappa_eq_gamma hq⟩
  · intro q hq
    exact K2.kappa_eq_top_of_le hq

end PlanarMapsGrowthFragmentations
