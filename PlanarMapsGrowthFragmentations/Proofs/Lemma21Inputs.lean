/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Statements.Scaling

/-!
# Limit-system inputs for Lemmas 21 and 22
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations

/-- Finite-family convergence and the birth-perimeter estimates used in Lemma 21. -/
structure Lemma21Inputs (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : Ω → Ulam → ℝ≥0 → ℝ) : Prop where
  corollary18 : Corollary18.{0}
  driving : IsDriving ξ μ
  birth_atomless : ∀ u : Ulam, u ≠ [] → ∀ ε : ℝ, 0 < ε →
    μ {ω | cell (1 / 2) (2 * tTri / aTri) (ξ ω) u 0 = ε} = 0
  birth_summable : ∀ᵐ ω ∂μ, (∑' u,
    ENNReal.ofReal (cell (1 / 2) (2 * tTri / aTri) (ξ ω) u 0 ^ 3)) ≠ ⊤

/-- The extra finite-family convergence and summability inputs used in Lemma 22. -/
structure Lemma22Inputs (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : Ω → Ulam → ℝ≥0 → ℝ) extends Lemma21Inputs Ω μ ξ where
  corollary19 : Corollary19.{0}
  supremum_summable : ∀ᵐ ω ∂μ, (∑' u, ⨆ t,
    ENNReal.ofReal (cellAt (1 / 2) (2 * tTri / aTri) (ξ ω) u t ^ 3)) ≠ ⊤

end PlanarMapsGrowthFragmentations
