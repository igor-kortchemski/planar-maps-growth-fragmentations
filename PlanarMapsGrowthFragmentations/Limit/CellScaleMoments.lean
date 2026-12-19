/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.CellScale
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Product-measure form of cell scaling

Initial-size factors separate under a product measure, ready for induction over generations.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Function Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.CellScale

open PlanarMapsGrowthFragmentations.LampertiPath

variable {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
  {μ : Measure A} {ν : Measure Ω} [IsProbabilityMeasure ν]
  {γ : ℝ} {x : A → ℝ≥0} {y : Ω → ℝ≥0 → ℝ}

/-- Product-law form of the `q`-moment of a scaled cell supremum. -/
theorem lintegral_prod_iSup_scaled_rpow (hx : ∀ a, 0 < x a) {c : ℝ≥0} (hc : 0 < c)
    {q : ℝ} (hq : 0 ≤ q)
    (hxm : AEMeasurable (fun a => ENNReal.ofReal ((x a : ℝ) ^ q)) μ)
    (hym : AEMeasurable (fun z => ENNReal.ofReal ((⨆ s, (lamperti γ (y z) s) ^ q))) ν) :
    (∫⁻ z, ENNReal.ofReal ((⨆ t, (scaled γ (y z.2) (x z.1) c t) ^ q)) ∂μ.prod ν) =
      (∫⁻ a, ENNReal.ofReal ((x a : ℝ) ^ q) ∂μ) *
        ∫⁻ z, ENNReal.ofReal ((⨆ s, (lamperti γ (y z) s) ^ q)) ∂ν := by
  rw [← lintegral_prod_mul hxm hym]
  apply lintegral_congr
  rintro ⟨a, z⟩
  rw [iSup_scaled_rpow (hx a) hc hq]
  exact ENNReal.ofReal_mul (Real.rpow_nonneg (hx a).le q)

/-- Product-law form of the total real power of the jumps of a scaled cell. -/
theorem lintegral_prod_tsum_drop_scaled_rpow (hy : ∀ z, IsCadlag (y z))
    (hdecay : ∀ z, Tendsto (y z) atTop atBot)
    (hnonneg : ∀ z t, 0 ≤ drop (lamperti γ (y z)) t)
    (hx : ∀ a, 0 < x a) {c : ℝ≥0} (hc : 0 < c) {q : ℝ}
    (hxm : AEMeasurable (fun a => ENNReal.ofReal ((x a : ℝ) ^ q)) μ)
    (hym : AEMeasurable (fun z => ENNReal.ofReal (∑' s, (drop (lamperti γ (y z)) s) ^ q)) ν) :
    (∫⁻ z, ENNReal.ofReal (∑' t, (drop (scaled γ (y z.2) (x z.1) c) t) ^ q) ∂μ.prod ν) =
      (∫⁻ a, ENNReal.ofReal ((x a : ℝ) ^ q) ∂μ) *
        ∫⁻ z, ENNReal.ofReal (∑' s, (drop (lamperti γ (y z)) s) ^ q) ∂ν := by
  rw [← lintegral_prod_mul hxm hym]
  apply lintegral_congr
  rintro ⟨a, z⟩
  rw [tsum_drop_scaled_rpow (hy z) (hdecay z) (hx a) hc (hnonneg z)]
  exact ENNReal.ofReal_mul (Real.rpow_nonneg (hx a).le q)

/-- Product-law form of the fifth power of a scaled cell's first-zero time. -/
theorem lintegral_prod_absorptionTime_scaled_five (hy : ∀ z, IsCadlag (y z))
    (hlife : ∀ z, lifetime γ (y z) ≠ ⊤)
    (hx : ∀ a, 0 < x a) {c : ℝ≥0} (hc : 0 < c)
    (hxm : AEMeasurable (fun a => ENNReal.ofReal (((x a ^ γ / c : ℝ≥0) : ℝ) ^ 5)) μ)
    (hym : AEMeasurable (fun z => ENNReal.ofReal (((lifetime γ (y z)).toNNReal : ℝ) ^ 5)) ν) :
    (∫⁻ z, ENNReal.ofReal ((absorptionTime (scaled γ (y z.2) (x z.1) c) : ℝ) ^ 5)
      ∂μ.prod ν) =
      (∫⁻ a, ENNReal.ofReal (((x a ^ γ / c : ℝ≥0) : ℝ) ^ 5) ∂μ) *
        ∫⁻ z, ENNReal.ofReal (((lifetime γ (y z)).toNNReal : ℝ) ^ 5) ∂ν := by
  rw [← lintegral_prod_mul hxm hym]
  apply lintegral_congr
  rintro ⟨a, z⟩
  rw [absorptionTime_scaled' (hy z) (hlife z) (hx a) hc]
  push_cast
  rw [mul_pow, ENNReal.ofReal_mul (by positivity)]

end PlanarMapsGrowthFragmentations.CellScale
