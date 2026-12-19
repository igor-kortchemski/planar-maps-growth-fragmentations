/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.CellLifetime
public import PlanarMapsGrowthFragmentations.Limit.CellScaleMoments
public import PlanarMapsGrowthFragmentations.Limit.CellSupMoments
public import PlanarMapsGrowthFragmentations.Limit.ExponentsGammaSign

/-!
# Independence inputs for sums over generations of a cell system

The identities below are the concrete consequences of independence between the driver of a cell
and the drivers of its strict ancestors used in the generation estimates.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.Generations

/-- The sign of `kappa` needed in Lemmas 3 and 20 and Corollaries 3 and 4. -/
def KappaNegative : Prop := ∀ q ∈ Ioo (2 : ℝ) 3, kappa q < 0

/-- The explicit Gamma formula gives strict negativity in the interior of `[2, 3]`. -/
theorem kappaNegative : KappaNegative := by
  intro q hq
  rw [K2.kappa_eq_gamma (by linarith [hq.1] : 3 / 2 < q)]
  apply EReal.coe_lt_coe_iff.mpr
  apply mul_neg_of_pos_of_neg (by positivity)
  apply div_neg_of_pos_of_neg
  · exact Real.Gamma_pos_of_pos (by linarith [hq.1])
  · exact K2.Gamma_q_sub_three_neg_of_between hq.1 hq.2

/-- The finite family of cell functionals whose expectations factor from one generation to the
next. The three factorization identities are instances of independence of the driver of a cell
from the drivers of its strict ancestors. -/
structure CellGenerationLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : Ω → Ulam → ℝ≥0 → ℝ) (γ : ℝ) (c : ℝ≥0) : Prop where
  aemeasurable_zero (u : Ulam) :
    AEMeasurable (fun ω => cell γ c (ξ ω) u 0) μ
  aemeasurable_zero_rpow (u : Ulam) (q : ℝ) :
    AEMeasurable (fun ω => ENNReal.ofReal (cell γ c (ξ ω) u 0 ^ q)) μ
  aemeasurable_iSup_rpow (u : Ulam) (q : ℝ) (hq : 0 < q) :
    AEMeasurable (fun ω => ⨆ t, ENNReal.ofReal (cell γ c (ξ ω) u t ^ q)) μ
  aemeasurable_absorptionTime_five (u : Ulam) :
    AEMeasurable (fun ω => ENNReal.ofReal
      ((CellScale.absorptionTime (cell γ c (ξ ω) u) : ℝ) ^ 5)) μ
  lintegral_zero_cons (u : Ulam) (q : ℝ) (hq : q ∈ Ioo (2 : ℝ) 3) :
    (∫⁻ ω, ∑' j, ENNReal.ofReal (cell γ c (ξ ω) (j :: u) 0 ^ q) ∂μ) =
      ENNReal.ofReal (CellMoments.daughterMoment q) *
        ∫⁻ ω, ENNReal.ofReal (cell γ c (ξ ω) u 0 ^ q) ∂μ
  lintegral_iSup_cons (u : Ulam) (q : ℝ) (hq : q ∈ Ioo (2 : ℝ) 3) :
    (∫⁻ ω, ∑' j, ⨆ t, ENNReal.ofReal (cell γ c (ξ ω) (j :: u) t ^ q) ∂μ) =
      ENNReal.ofReal (CellMoments.daughterMoment q) *
        (∫⁻ ω, ENNReal.ofReal (cell γ c (ξ ω) u 0 ^ q) ∂μ) *
        ∫⁻ ω, ⨆ t, ENNReal.ofReal (cell γ c (ξ ω) [] t ^ q) ∂μ
  lintegral_absorptionTime_cons (u : Ulam) (hγ : 5 * γ ∈ Ioo (2 : ℝ) 3) :
    (∫⁻ ω, ∑' j, ENNReal.ofReal
      ((CellScale.absorptionTime (cell γ c (ξ ω) (j :: u)) : ℝ) ^ 5) ∂μ) =
      ENNReal.ofReal (CellMoments.daughterMoment (5 * γ)) *
        (∫⁻ ω, ENNReal.ofReal (cell γ c (ξ ω) u 0 ^ (5 * γ)) ∂μ) *
        ∫⁻ ω, ENNReal.ofReal
          ((CellScale.absorptionTime (cell γ c (ξ ω) []) : ℝ) ^ 5) ∂μ

end PlanarMapsGrowthFragmentations.Generations
