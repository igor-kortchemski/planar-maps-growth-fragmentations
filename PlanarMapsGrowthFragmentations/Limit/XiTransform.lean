/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Moments.ComplexMGF

/-!
# Uniqueness from a one-sided Laplace transform
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open Complex

namespace PlanarMapsGrowthFragmentations.Xi

/-- Positive exponential moments give a continuous transform on the closed right half-plane. -/
theorem continuousOn_complexMGF {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    (h : ∀ q : ℝ, 0 ≤ q → Integrable (fun ω => Real.exp (q * X ω)) μ) :
    ContinuousOn (complexMGF X μ) {z | 0 ≤ z.re} := by
  intro z hz
  apply tendsto_integral_filter_of_dominated_convergence
    (bound := fun ω => 1 + Real.exp ((z.re + 1) * X ω))
  · exact Eventually.of_forall fun w => by fun_prop
  · have hlo : ∀ᶠ w : ℂ in 𝓝[{w : ℂ | 0 ≤ w.re}] z, 0 ≤ w.re := self_mem_nhdsWithin
    have hhi : ∀ᶠ w : ℂ in 𝓝[{w : ℂ | 0 ≤ w.re}] z, w.re < z.re + 1 :=
      nhdsWithin_le_nhds (continuous_re.continuousAt.eventually_lt
        continuousAt_const (by linarith))
    filter_upwards [hlo, hhi] with w hw hw'
    refine ae_of_all _ fun ω => ?_
    rw [norm_exp, mul_re]
    simp only [ofReal_re, ofReal_im, mul_zero, sub_zero]
    by_cases hω : 0 ≤ X ω
    · have hle := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hw'.le hω)
      linarith
    · have hle := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hw (le_of_not_ge hω))
      linarith [Real.exp_pos ((z.re + 1) * X ω)]
  · exact (integrable_const 1).add (h _ (by change 0 ≤ z.re at hz; linarith))
  · exact ae_of_all _ fun ω =>
      ((continuous_exp.comp (continuous_id.mul continuous_const)).continuousWithinAt :
        ContinuousWithinAt (fun w : ℂ => exp (w * (X ω : ℂ))) _ z)

/-- A holomorphic expression agreeing with the Laplace transform determines its boundary values. -/
theorem eqOn_complexMGF_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    (hi : ∀ q : ℝ, 0 ≤ q → Integrable (fun ω => Real.exp (q * X ω)) μ)
    {F : ℂ → ℂ} (ha : AnalyticOnNhd ℂ F {z | 0 < z.re})
    (hc : ContinuousOn F {z | 0 ≤ z.re})
    (heq : ∀ q : ℝ, 0 < q → complexMGF X μ q = F q) :
    EqOn (complexMGF X μ) F {z | 0 ≤ z.re} := by
  have hsub : Ioi (0 : ℝ) ⊆ interior (integrableExpSet X μ) :=
    interior_maximal (fun q hq => hi q hq.le) isOpen_Ioi
  have hA : AnalyticOnNhd ℂ (complexMGF X μ) {z | 0 < z.re} :=
    analyticOnNhd_complexMGF.mono (fun _ hz => hsub hz)
  have hopen : EqOn (complexMGF X μ) F {z | 0 < z.re} := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hA ha
      ((convex_Ioi (0 : ℝ)).linear_preimage reLm).isPreconnected (z₀ := 1)
      (by simp) ?_
    have hreal : ∃ᶠ q : ℝ in 𝓝[≠] (1 : ℝ), complexMGF X μ q = F q := by
      have hpos : ∀ᶠ q : ℝ in 𝓝[≠] (1 : ℝ), 0 < q :=
        nhdsWithin_le_nhds (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num))
      exact hpos.frequently.mono fun q hq => heq q hq
    rw [frequently_iff_seq_forall] at hreal ⊢
    obtain ⟨xs, hx, he⟩ := hreal
    refine ⟨fun n => (xs n : ℂ), ?_, he⟩
    rw [tendsto_nhdsWithin_iff] at hx ⊢
    exact ⟨by simpa [Function.comp_def] using continuous_ofReal.continuousAt.tendsto.comp hx.1,
      by simpa using hx.2⟩
  have hclosure := closure_setOfPred_lt_re (0 : ℝ)
  exact hopen.of_subset_closure (continuousOn_complexMGF hX hi) hc
    (fun _ hz => show _ ≤ _ from le_of_lt hz) (by rw [hclosure])

end PlanarMapsGrowthFragmentations.Xi
