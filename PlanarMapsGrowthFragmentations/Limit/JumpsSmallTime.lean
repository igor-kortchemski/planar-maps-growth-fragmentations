/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.Levy.FellerCore
public import PlanarMapsGrowthFragmentations.Proofs.XiCharacteristicFunction
public import PlanarMapsGrowthFragmentations.Limit.JumpsBasic

/-!
# Small-time increments of the driving Lévy process
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ZeroAtInfty
open BGW.Probability.Levy

namespace PlanarMapsGrowthFragmentations.Xi

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → ℝ≥0 → ℝ}

/-- The increment law belongs to the convolution semigroup of the driving Lévy triple. -/
theorem map_increment_eq_semigroup (hξ : IsXi ξ μ) {ν : ℝ≥0 → ProbabilityMeasure ℝ}
    (hν : HasLevyExponent triple ν) {s t : ℝ≥0} (hst : s ≤ t) :
    μ.map (fun ω => ξ ω t - ξ ω s) = (ν (t - s) : Measure ℝ) := by
  let := isProbabilityMeasure hξ
  apply Measure.ext_of_charFun
  funext l
  have hm : Measurable (fun ω => ξ ω t - ξ ω s) := (hξ.measurable t).sub (hξ.measurable s)
  rw [← complexMGF_mul_I hm.aemeasurable, hν, levyExponent_triple, NNReal.coe_sub hst]
  have h := complexMGF_increment hξ hst
    (show (l * Complex.I).re ≥ 0 by simp [Complex.mul_re])
  simpa only [mul_comm (l : ℂ) Complex.I, exponent_imaginary] using h

/-- Smooth compactly supported tests vanishing near zero recover the Lévy measure
from the infinitesimal increment law. -/
theorem tendsto_smallTime_integral (hξ : IsXi ξ μ) (f : C₀(ℝ, ℝ))
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f : ℝ → ℝ)) (hc : HasCompactSupport (f : ℝ → ℝ))
    (hz : (f : ℝ → ℝ) =ᶠ[𝓝 0] 0) :
    Tendsto (fun h : ℝ => h⁻¹ * ∫ ω, f (ξ ω h.toNNReal) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ y, f y ∂levyMeasure)) := by
  obtain ⟨ν, hsg, hν⟩ := exists_levy_convolution_semigroup triple valid_triple
  obtain ⟨S, A, _, _, _, hS, hcore, hA, _⟩ :=
    exists_levyFellerCore triple valid_triple ν hsg hν
  have hf := mem_levyCore_of_mem_levyTestSet f ⟨hs, hc⟩
  have hev : Continuous (fun g : C₀(ℝ, ℝ) => g 0) :=
    (BoundedContinuousFunction.lipschitz_eval_const 0).continuous.comp
      ZeroAtInftyContinuousMap.isometry_toBCF.continuous
  have hd := hev.continuousAt.tendsto.comp (hcore.semigroup_derivative f hf)
  have hf0 : f 0 = 0 := hz.self_of_nhds
  have hderiv : deriv (f : ℝ → ℝ) 0 = 0 := by
    simpa using hz.deriv_eq
  have hA0 : A f 0 = ∫ y, f y ∂levyMeasure := by
    rw [hA f hf]
    simp [levyGenerator, hf0, hderiv, triple]
  rw [hA0] at hd
  refine hd.congr' (Eventually.of_forall fun h => ?_)
  have hmap : μ.map (fun ω => ξ ω h.toNNReal) = (ν h.toNNReal : Measure ℝ) := by
    have he : (fun ω => ξ ω h.toNNReal - ξ ω 0) =ᵐ[μ] fun ω => ξ ω h.toNNReal :=
      hξ.zero.mono fun ω hω => by simp [hω]
    simpa only [tsub_zero, Measure.map_congr he] using
      map_increment_eq_semigroup hξ hν (zero_le (a := h.toNNReal))
  change h⁻¹ * (S.op h.toNNReal f 0 - f 0) = _
  rw [hf0, sub_zero, hS, ← hmap]
  simp only [zero_add]
  rw [integral_map (hξ.measurable _).aemeasurable (map_continuous f).aestronglyMeasurable]

end PlanarMapsGrowthFragmentations.Xi
