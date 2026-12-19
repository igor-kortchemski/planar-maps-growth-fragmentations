/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TimeChange.AbsorptionTail

/-!
# Maximal inequality for a bad-twig estimate

This is the measure-theoretic part of Lemma B3.1, phrased for any event contained in a crossing of
a nonnegative real supermartingale.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations
namespace BadTwigs

/-- A nonnegative supermartingale bounds the measure of every event on which it crosses `B`.
The initial integral on the right is deliberately not normalized: `μ` need only be finite. -/
theorem measure_le_initial_integral_div {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {Z : ℕ → Ω → ℝ} (hZ : Supermartingale Z ℱ μ) (hnonneg : 0 ≤ Z)
    {B : ℝ} (hB : 0 < B) {E : Set Ω}
    (hE : ∀ ω ∈ E, ∃ n, B ≤ Z n ω) :
    μ E ≤ ENNReal.ofReal ((∫ ω, Z 0 ω ∂μ) / B) := by
  have hmax := BGW.Probability.TimeChange.mul_measureReal_exists_le_le_integral hZ hnonneg B
  have hreal : μ.real E ≤ (∫ ω, Z 0 ω ∂μ) / B := by
    apply (le_div_iff₀ hB).2
    simpa only [mul_comm] using
      (mul_le_mul_of_nonneg_left (measureReal_mono hE) hB.le).trans hmax
  calc
    μ E = ENNReal.ofReal (μ.real E) := (ENNReal.ofReal_toReal (measure_ne_top μ E)).symm
    _ ≤ ENNReal.ofReal ((∫ ω, Z 0 ω ∂μ) / B) := ENNReal.ofReal_le_ofReal hreal

/-- The same crossing bound with a separate upper bound for the initial expectation. -/
theorem measure_le_of_initial_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {Z : ℕ → Ω → ℝ} (hZ : Supermartingale Z ℱ μ) (hnonneg : 0 ≤ Z)
    {B I : ℝ} (hB : 0 < B) (hI : (∫ ω, Z 0 ω ∂μ) ≤ I) {E : Set Ω}
    (hE : ∀ ω ∈ E, ∃ n, B ≤ Z n ω) : μ E ≤ ENNReal.ofReal (I / B) := by
  refine (measure_le_initial_integral_div hZ hnonneg hB hE).trans ?_
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hI hB.le)

end BadTwigs
end PlanarMapsGrowthFragmentations
