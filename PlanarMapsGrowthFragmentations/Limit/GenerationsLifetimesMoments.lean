/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.GenerationsLifetimes

/-!
# Fifth-root bounds for generation suprema of absorption times
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.Generations

open CellScale LampertiPath

private theorem lintegral_le_fifth_root {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω → ℝ≥0∞} (hF : AEMeasurable F μ) :
    (∫⁻ ω, F ω ∂μ) ≤ (∫⁻ ω, F ω ^ (5 : ℝ) ∂μ) ^ (1 / 5 : ℝ) := by
  have hcomp := eLpNorm_le_eLpNorm_of_exponent_le (f := F) (μ := μ)
    (p := 1) (q := 5) (by norm_num)
  have hone := eLpNorm_one_eq_lintegral_enorm hF.aestronglyMeasurable
  have hfive := eLpNorm_eq_lintegral_rpow_enorm_toReal (f := F) (μ := μ)
    (p := 5) (by norm_num) (by norm_num) hF.aestronglyMeasurable
  simp only [enorm_eq_self, ENNReal.toReal_ofNat, one_div] at hone hfive
  rw [hone, hfive] at hcomp
  simpa only [one_div] using hcomp

private theorem generationAbsorptionSup_five_le {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} {c : ℝ≥0} (n : ℕ) (ω : Ω) :
    generationAbsorptionSup ξ (1 / 2) c n ω ^ (5 : ℝ) ≤
      ∑' u : generation n, absorptionFiveMoment ξ (1 / 2) c u.1 ω := by
  rw [generationAbsorptionSup]
  have hmono : Monotone fun x : ℝ≥0∞ => x ^ (5 : ℝ) := fun _ _ h =>
    ENNReal.rpow_le_rpow h (by norm_num)
  have hmap := Monotone.map_iSup_of_continuousAt
    (f := fun x : ℝ≥0∞ => x ^ (5 : ℝ)) ENNReal.continuous_rpow_const.continuousAt hmono
    (g := fun u : generation n => absorptionMoment ξ (1 / 2) c u.1 ω) (by norm_num)
  rw [hmap]
  apply iSup_le
  intro u
  have hle : absorptionFiveMoment ξ (1 / 2) c u.1 ω ≤
      ∑' u : generation n, absorptionFiveMoment ξ (1 / 2) c u.1 ω :=
    ENNReal.le_tsum (f := fun u : generation n => absorptionFiveMoment ξ (1 / 2) c u.1 ω) u
  calc
    absorptionMoment ξ (1 / 2) c u.1 ω ^ (5 : ℝ) =
        absorptionFiveMoment ξ (1 / 2) c u.1 ω := by
      calc
        absorptionMoment ξ (1 / 2) c u.1 ω ^ (5 : ℝ) =
            absorptionMoment ξ (1 / 2) c u.1 ω ^ 5 := ENNReal.rpow_natCast _ 5
        _ = _ := by rw [absorptionMoment, absorptionFiveMoment,
          ENNReal.ofReal_pow (by positivity)]
    _ ≤ _ := hle

/-- The root absorption supremum has expectation at most the fifth root of `C`. -/
theorem lintegral_generationAbsorptionSup_zero_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ}
    {c : ℝ≥0} (hgen : CellGenerationLaw μ ξ (1 / 2) c) :
    (∫⁻ ω, generationAbsorptionSup ξ (1 / 2) c 0 ω ∂μ) ≤
      rootAbsorptionFiveMoment μ ξ (1 / 2) c ^ (1 / 5 : ℝ) := by
  calc
    _ ≤ (∫⁻ ω, generationAbsorptionSup ξ (1 / 2) c 0 ω ^ (5 : ℝ) ∂μ) ^ (1 / 5 : ℝ) :=
      lintegral_le_fifth_root (aemeasurable_generationAbsorptionSup hgen 0)
    _ ≤ (∫⁻ ω, ∑' u : generation 0, absorptionFiveMoment ξ (1 / 2) c u.1 ω ∂μ) ^
        (1 / 5 : ℝ) := by
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      exact lintegral_mono fun ω => generationAbsorptionSup_five_le 0 ω
    _ = _ := by rw [lintegral_absorptionFive_generation_zero hgen]

/-- The expectation of the supremum in generation `n + 1` is at most the fifth root of
`m(5/2)^n` times the root fifth moment. -/
theorem lintegral_generationAbsorptionSup_succ_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    {c : ℝ≥0} (hgen : CellGenerationLaw μ ξ (1 / 2) c)
    (hκ : KappaNegative) (n : ℕ) :
    (∫⁻ ω, generationAbsorptionSup ξ (1 / 2) c (n + 1) ω ∂μ) ≤
      (ENNReal.ofReal (CellMoments.daughterMoment (5 / 2 : ℝ)) ^ n *
        rootAbsorptionFiveMoment μ ξ (1 / 2) c) ^ (1 / 5 : ℝ) := by
  calc
    _ ≤ (∫⁻ ω, generationAbsorptionSup ξ (1 / 2) c (n + 1) ω ^ (5 : ℝ) ∂μ) ^ (1 / 5 : ℝ) :=
      lintegral_le_fifth_root (aemeasurable_generationAbsorptionSup hgen (n + 1))
    _ ≤ (∫⁻ ω, ∑' u : generation (n + 1), absorptionFiveMoment ξ (1 / 2) c u.1 ω ∂μ) ^
        (1 / 5 : ℝ) := by
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      exact lintegral_mono fun ω => generationAbsorptionSup_five_le (n + 1) ω
    _ = (ENNReal.ofReal (CellMoments.daughterMoment (5 / 2 : ℝ)) ^ (n + 1) *
        rootAbsorptionFiveMoment μ ξ (1 / 2) c) ^ (1 / 5 : ℝ) := by
      rw [lintegral_absorptionFive_generation_succ hξ hgen n]
    _ ≤ (ENNReal.ofReal (CellMoments.daughterMoment (5 / 2 : ℝ)) ^ n *
        rootAbsorptionFiveMoment μ ξ (1 / 2) c) ^ (1 / 5 : ℝ) := by
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      apply mul_le_mul_of_nonneg_right _ bot_le
      apply pow_le_pow_of_le_one bot_le _ (Nat.le_succ n)
      exact ENNReal.ofReal_le_one.mpr (CellMoments.daughterMoment_lt_one
        CellSup.psi_five_halves_neg (hκ (5 / 2 : ℝ) (by norm_num))).le

private theorem absorption_geometric_summand {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : Ω → Ulam → ℝ≥0 → ℝ) (c : ℝ≥0) (n : ℕ) :
    (ENNReal.ofReal (CellMoments.daughterMoment (5 / 2 : ℝ)) ^ n *
        rootAbsorptionFiveMoment μ ξ (1 / 2) c) ^ (1 / 5 : ℝ) =
      rootAbsorptionFiveMoment μ ξ (1 / 2) c ^ (1 / 5 : ℝ) *
        (ENNReal.ofReal (CellMoments.daughterMoment (5 / 2 : ℝ)) ^ (1 / 5 : ℝ)) ^ n := by
  have hpow : (ENNReal.ofReal (CellMoments.daughterMoment (5 / 2 : ℝ)) ^ n) ^ (1 / 5 : ℝ) =
      (ENNReal.ofReal (CellMoments.daughterMoment (5 / 2 : ℝ)) ^ (1 / 5 : ℝ)) ^ n := by
    calc
      _ = ENNReal.ofReal (CellMoments.daughterMoment (5 / 2 : ℝ)) ^ ((n : ℝ) * (1 / 5 : ℝ)) := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      _ = ENNReal.ofReal (CellMoments.daughterMoment (5 / 2 : ℝ)) ^ ((1 / 5 : ℝ) * (n : ℝ)) := by
        congr 1
        ring
      _ = _ := by rw [ENNReal.rpow_mul, ENNReal.rpow_natCast]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hpow]
  exact mul_comm _ _

set_option maxHeartbeats 600000 in
/-- Almost surely, the suprema of absorption times over successive generations have a
finite sum. -/
theorem ae_tsum_generationAbsorptionSup_lt_top_of_inputs {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    {c : ℝ≥0} (hc : 0 < c) (hgen : CellGenerationLaw μ ξ (1 / 2) c) (hκ : KappaNegative) :
    ∀ᵐ ω ∂μ, ∑' n, generationAbsorptionSup ξ (1 / 2) c n ω < ⊤ := by
  have hΨ := CellSup.psi_five_halves_neg
  have hm1 : CellMoments.daughterMoment (5 / 2 : ℝ) < 1 :=
    CellMoments.daughterMoment_lt_one hΨ (hκ (5 / 2) (by norm_num))
  have hM1 : ENNReal.ofReal (CellMoments.daughterMoment (5 / 2 : ℝ)) < 1 :=
    ENNReal.ofReal_lt_one.mpr hm1
  have hr : ENNReal.ofReal (CellMoments.daughterMoment (5 / 2 : ℝ)) ^ (1 / 5 : ℝ) < 1 :=
    ENNReal.rpow_lt_one hM1 (by norm_num)
  have hfin : (∫⁻ ω, ∑' n, generationAbsorptionSup ξ (1 / 2) c n ω ∂μ) < ⊤ := by
    rw [lintegral_tsum fun n => aemeasurable_generationAbsorptionSup hgen n]
    rw [tsum_eq_zero_add' (ENNReal.summable (f := fun n =>
      ∫⁻ ω, generationAbsorptionSup ξ (1 / 2) c (n + 1) ω ∂μ))]
    calc
      _ ≤ rootAbsorptionFiveMoment μ ξ (1 / 2) c ^ (1 / 5 : ℝ) +
          ∑' n, rootAbsorptionFiveMoment μ ξ (1 / 2) c ^ (1 / 5 : ℝ) *
            (ENNReal.ofReal (CellMoments.daughterMoment (5 / 2 : ℝ)) ^ (1 / 5 : ℝ)) ^ n := by
        apply add_le_add (lintegral_generationAbsorptionSup_zero_le hgen)
        apply ENNReal.tsum_le_tsum
        intro n
        exact (lintegral_generationAbsorptionSup_succ_le hξ hgen hκ n).trans_eq
          (absorption_geometric_summand μ ξ c n)
      _ = rootAbsorptionFiveMoment μ ξ (1 / 2) c ^ (1 / 5 : ℝ) +
          rootAbsorptionFiveMoment μ ξ (1 / 2) c ^ (1 / 5 : ℝ) *
            ∑' n, (ENNReal.ofReal (CellMoments.daughterMoment (5 / 2 : ℝ)) ^ (1 / 5 : ℝ)) ^ n := by
        rw [ENNReal.tsum_mul_left]
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨
        ENNReal.rpow_lt_top_of_nonneg (by norm_num) (rootAbsorptionFiveMoment_lt_top hξ hc).ne,
        ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (rootAbsorptionFiveMoment_lt_top hξ hc).ne)
          (tsum_geometric_lt_top.mpr hr)⟩
  exact ae_lt_top' (AEMeasurable.tsum fun n => aemeasurable_generationAbsorptionSup hgen n)
    hfin.ne

end PlanarMapsGrowthFragmentations.Generations
