/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Statements.Limit
public import PlanarMapsGrowthFragmentations.Limit.XiExponent
public import PlanarMapsGrowthFragmentations.Limit.XiTransform

/-!
# Proof of `XiCharacteristicFunction`: auxiliary results
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
universe u

namespace PlanarMapsGrowthFragmentations.Xi

/-- The complex transform of every increment has the prescribed exponent. -/
theorem complexMGF_increment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    EqOn (complexMGF (fun ω => ξ ω t - ξ ω s) μ)
      (fun z => Complex.exp (((t : ℝ) - s : ℝ) * exponent z)) {z | 0 ≤ z.re} := by
  apply eqOn_complexMGF_of_nonneg ((hξ.measurable t).sub (hξ.measurable s))
  · intro q hq
    by_contra hn
    exact (Real.exp_ne_zero _) ((hξ.laplace s t hst q hq).symm.trans (mgf_undef hn))
  · have hd := Complex.differentiable_exp.comp
      (differentiable_exponent.const_mul (↑((t : ℝ) - s) : ℂ))
    exact (hd.differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ _)
  · exact (Complex.continuous_exp.comp
      (differentiable_exponent.continuous.const_mul _)).continuousOn
  · intro q hq
    rw [complexMGF_ofReal]
    change (↑(mgf (fun ω => ξ ω t - ξ ω s) μ q) : ℂ) = _
    rw [hξ.laplace s t hst q hq.le, exponent_ofReal]
    simp

/-- The characteristic function of ξ at a fixed time is the Lévy–Khinchin formula. -/
theorem characteristicFunction : XiCharacteristicFunction.{u} := by
  intro Ω _ μ _ ξ hξ t l
  have h := complexMGF_increment hξ (show 0 ≤ t from zero_le)
    (show (Complex.I * l).re ≥ 0 by simp [Complex.mul_re])
  dsimp only at h
  rw [exponent_imaginary] at h
  have hzero : (fun ω => Complex.exp (Complex.I * l * (ξ ω t - ξ ω 0))) =ᵐ[μ]
      (fun ω => Complex.exp (Complex.I * l * ξ ω t)) := by
    filter_upwards [hξ.zero] with ω hω
    simp [hω]
  exact (integral_congr_ae hzero.symm).trans
    (by simpa [complexMGF] using h)

/-- Two drivers have identically distributed increments at every pair of fixed times. -/
theorem incrementLaw_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {ξ : Ω → ℝ≥0 → ℝ} {ξ' : Ω' → ℝ≥0 → ℝ}
    (hξ : IsXi ξ μ) (hξ' : IsXi ξ' μ') {s t : ℝ≥0} (hst : s ≤ t) :
    μ.map (fun ω => ξ ω t - ξ ω s) = μ'.map (fun ω => ξ' ω t - ξ' ω s) := by
  apply Measure.ext_of_charFun
  funext l
  have hm : Measurable (fun ω => ξ ω t - ξ ω s) := (hξ.measurable t).sub (hξ.measurable s)
  have hm' : Measurable (fun ω => ξ' ω t - ξ' ω s) :=
    (hξ'.measurable t).sub (hξ'.measurable s)
  rw [← complexMGF_mul_I hm.aemeasurable, ← complexMGF_mul_I hm'.aemeasurable]
  have hl : (l * Complex.I).re ≥ 0 := by simp [Complex.mul_re]
  exact (complexMGF_increment hξ hst hl).trans (complexMGF_increment hξ' hst hl).symm

end PlanarMapsGrowthFragmentations.Xi
