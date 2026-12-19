/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Statements.Limit

/-!
# The fixed-time square input

The `q = 2` case in Section 4.1 uses the many-to-one martingale with Laplace exponent `κ`
and `κ(2) = 0`. This is the fixed-time estimate that argument supplies.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

universe u

namespace PlanarMapsGrowthFragmentations

/-- The fixed-time sum of squared cell sizes has expectation at most `1` (and its nonnegative
series is measurable). This is the `q = 2` consequence of the many-to-one argument in Section
4.1, using `κ(2) = 0`; it is an input to the reduction to Corollary 4 for `q > 2`. -/
def FixedTimeSquareBound : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : Ω → Ulam → ℝ≥0 → ℝ), IsDriving ξ μ → ∀ t : ℝ≥0,
      AEMeasurable (fun ω => ∑' u,
        ENNReal.ofReal (cellAt (1 / 2) 1 (ξ ω) u t ^ (2 : ℝ))) μ ∧
      ∫⁻ ω, ∑' u, ENNReal.ofReal (cellAt (1 / 2) 1 (ξ ω) u t ^ (2 : ℝ)) ∂μ ≤ 1

end PlanarMapsGrowthFragmentations
