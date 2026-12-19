/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Statements.Scaling

/-!
# Inputs to the proof of Theorem 1

The three inputs are Corollary 19, Lemma 22, and the uniform `q`-summability supplied by
Bertoin's Corollary 4.  The last input is phrased with real suprema of the relative cell paths;
this is equivalent to the extended-real formulation on the almost-sure event on which the cells
are regular.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

universe u

namespace PlanarMapsGrowthFragmentations

/-- The uniform summability conclusion of Bertoin's Corollary 4, at every positive cell speed. -/
def BertoinUniformSummability : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : Ω → Ulam → ℝ≥0 → ℝ), IsDriving ξ μ → ∀ c : ℝ≥0, 0 < c →
    ∃ q ∈ Ioo (2 : ℝ) 3, ∀ᵐ ω ∂μ, Summable fun u => ⨆ t, cell (1 / 2) c (ξ ω) u t ^ q

/-- Exactly the three external inputs used in the assembly of Theorem 1. -/
structure Theorem1Inputs : Prop where
  /-- Finite-family common-clock convergence of absolute-height perimeter paths. -/
  corollary19 : Corollary19.{u}
  /-- The uniform discrete cubic tail estimate. -/
  lemma22 : Lemma22
  /-- Bertoin's uniform `q`-summability for some `2 < q < 3`. -/
  summability : BertoinUniformSummability.{u}

end PlanarMapsGrowthFragmentations
