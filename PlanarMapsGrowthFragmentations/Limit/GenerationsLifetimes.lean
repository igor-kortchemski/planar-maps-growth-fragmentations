/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.GenerationsSummability
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Absorption times summed over cell generations

The fifth-moment recursion and the geometric bounds needed for Corollary 3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.Generations

open CellScale LampertiPath

/-- The absorption time as a nonnegative extended real. -/
noncomputable def absorptionMoment {Ω : Type*} [MeasurableSpace Ω]
    (ξ : Ω → Ulam → ℝ≥0 → ℝ) (γ : ℝ) (c : ℝ≥0) (u : Ulam) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (absorptionTime (cell γ c (ξ ω) u) : ℝ)

/-- The fifth power of the absorption time as a nonnegative extended real. -/
noncomputable def absorptionFiveMoment {Ω : Type*} [MeasurableSpace Ω]
    (ξ : Ω → Ulam → ℝ≥0 → ℝ) (γ : ℝ) (c : ℝ≥0) (u : Ulam) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal ((absorptionTime (cell γ c (ξ ω) u) : ℝ) ^ 5)

/-- The root absorption fifth moment. -/
noncomputable def rootAbsorptionFiveMoment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : Ω → Ulam → ℝ≥0 → ℝ) (γ : ℝ) (c : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ ω, absorptionFiveMoment ξ γ c [] ω ∂μ

/-- The supremum of the absorption times in one generation. -/
noncomputable def generationAbsorptionSup {Ω : Type*} [MeasurableSpace Ω]
    (ξ : Ω → Ulam → ℝ≥0 → ℝ) (γ : ℝ) (c : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ u : generation n, absorptionMoment ξ γ c u.1 ω

private theorem aemeasurable_absorptionMoment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} {γ : ℝ} {c : ℝ≥0}
    (hgen : CellGenerationLaw μ ξ γ c) (u : Ulam) :
    AEMeasurable (absorptionMoment ξ γ c u) μ := by
  have hm := (hgen.aemeasurable_absorptionTime_five u).pow
    (aemeasurable_const (b := (1 / 5 : ℝ)))
  apply hm.congr
  filter_upwards with ω
  rw [ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ absorptionTime (cell γ c (ξ ω) u)), ←
    ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  change _ = ENNReal.ofReal (absorptionTime (cell γ c (ξ ω) u) : ℝ)
  exact ENNReal.ofReal_coe_nnreal.symm

theorem aemeasurable_generationAbsorptionSup {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : Ω → Ulam → ℝ≥0 → ℝ} {γ : ℝ} {c : ℝ≥0}
    (hgen : CellGenerationLaw μ ξ γ c) (n : ℕ) :
    AEMeasurable (generationAbsorptionSup ξ γ c n) μ :=
  AEMeasurable.iSup fun u => aemeasurable_absorptionMoment hgen u.1

/-- The root cell has finite absorption fifth moment. -/
theorem rootAbsorptionFiveMoment_lt_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    {c : ℝ≥0} (hc : 0 < c) : rootAbsorptionFiveMoment μ ξ (1 / 2) c < ⊤ := by
  have hl := CellLifetime.lintegral_lifetime_one_half_five_lt_top (hξ.isXi [])
  have hpoint : (fun ω => absorptionFiveMoment ξ (1 / 2) c [] ω) =ᵐ[μ]
      fun ω => (c : ℝ≥0∞)⁻¹ ^ 5 * lifetime (1 / 2) (ξ ω []) ^ 5 := by
    filter_upwards [(hξ.isXi []).cadlag,
      CellMoments.ae_lifetime_lt_top (hξ.isXi []) (by norm_num : (0 : ℝ) < 1 / 2)] with ω hγ hlife
    have habs : absorptionTime (cell (1 / 2) c (ξ ω) []) =
        (lifetime (1 / 2) (ξ ω [])).toNNReal / c := by
      rw [show cell (1 / 2) c (ξ ω) [] = LampertiPath.scaled (1 / 2) (ξ ω []) 1 c from
        funext CellScale.cell_nil_eq_scaled, CellScale.absorptionTime_scaled' hγ hlife.ne
          zero_lt_one hc]
      simp [div_eq_inv_mul]
    rw [absorptionFiveMoment, habs]
    simp only [NNReal.coe_div, one_div]
    rw [div_pow, ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity)]
    rw [div_eq_mul_inv, ENNReal.inv_pow, ENNReal.ofReal_coe_nnreal]
    have hto : (↑(lifetime (1 / 2) (ξ ω [])).toNNReal : ℝ≥0∞) =
        lifetime (1 / 2) (ξ ω []) := ENNReal.coe_toNNReal hlife.ne
    norm_num only [one_div] at hto ⊢
    rw [hto, ENNReal.ofReal_coe_nnreal]
    ac_rfl
  rw [rootAbsorptionFiveMoment, lintegral_congr_ae hpoint,
    lintegral_const_mul' _ _ (by finiteness)]
  exact ENNReal.mul_lt_top (by finiteness) hl

/-- The absorption fifth moment is the root fifth moment in generation zero. -/
theorem lintegral_absorptionFive_generation_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} {c : ℝ≥0} (hgen : CellGenerationLaw μ ξ (1 / 2) c) :
    (∫⁻ ω, ∑' u : generation 0, absorptionFiveMoment ξ (1 / 2) c u.1 ω ∂μ) =
      rootAbsorptionFiveMoment μ ξ (1 / 2) c := by
  calc
    _ = ∑' u : generation 0, ∫⁻ ω, absorptionFiveMoment ξ (1 / 2) c u.1 ω ∂μ :=
      lintegral_tsum fun u => hgen.aemeasurable_absorptionTime_five u.1
    _ = _ := by
      apply tsum_eq_single default
      intro u hu
      exact (hu (Unique.eq_default u)).elim

/-- The absorption fifth moments in generation `n + 1` form a geometric sequence. -/
theorem lintegral_absorptionFive_generation_succ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    {c : ℝ≥0} (hgen : CellGenerationLaw μ ξ (1 / 2) c) (n : ℕ) :
    (∫⁻ ω, ∑' u : generation (n + 1), absorptionFiveMoment ξ (1 / 2) c u.1 ω ∂μ) =
      ENNReal.ofReal (CellMoments.daughterMoment (5 / 2 : ℝ)) ^ (n + 1) *
        rootAbsorptionFiveMoment μ ξ (1 / 2) c := by
  calc
    _ = ∫⁻ ω, ∑' u : generation n, ∑' j,
        absorptionFiveMoment ξ (1 / 2) c (j :: u.1) ω ∂μ :=
      lintegral_congr fun ω => tsum_generation_succ (n := n)
        (fun u => absorptionFiveMoment ξ (1 / 2) c u ω)
    _ = ∑' u : generation n, ∫⁻ ω, ∑' j,
        absorptionFiveMoment ξ (1 / 2) c (j :: u.1) ω ∂μ :=
      lintegral_tsum (fun u : generation n => AEMeasurable.tsum fun j =>
        hgen.aemeasurable_absorptionTime_five (j :: u.1))
    _ = ∑' u : generation n, ENNReal.ofReal (CellMoments.daughterMoment (5 / 2 : ℝ)) *
        zeroMoment μ ξ (1 / 2) c u.1 (5 / 2 : ℝ) *
          rootAbsorptionFiveMoment μ ξ (1 / 2) c := by
      apply tsum_congr
      intro u
      have h := hgen.lintegral_absorptionTime_cons u.1
        (by norm_num : 5 * (1 / 2 : ℝ) ∈ Ioo 2 3)
      rw [show 5 * (1 / 2 : ℝ) = 5 / 2 by norm_num] at h
      exact h
    _ = ENNReal.ofReal (CellMoments.daughterMoment (5 / 2 : ℝ)) *
        (∑' u : generation n, zeroMoment μ ξ (1 / 2) c u.1 (5 / 2 : ℝ)) *
          rootAbsorptionFiveMoment μ ξ (1 / 2) c := by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    _ = _ := by
      simp only [zeroMoment]
      rw [← lintegral_tsum (fun u : generation n =>
        hgen.aemeasurable_zero_rpow u.1 (5 / 2 : ℝ)),
        lintegral_zero_generation hξ hgen (5 / 2 : ℝ) n (by norm_num), pow_succ]
      ac_rfl

end PlanarMapsGrowthFragmentations.Generations
