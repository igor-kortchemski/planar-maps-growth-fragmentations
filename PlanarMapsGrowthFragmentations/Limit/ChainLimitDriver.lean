/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.ChainLimitCharacteristics
public import PlanarMapsGrowthFragmentations.Limit.ExponentsDrift
public import PlanarMapsGrowthFragmentations.Limit.LampertiPath
public import PlanarMapsGrowthFragmentations.Limit.XiDrift
public import PlanarMapsGrowthFragmentations.Paths.LawBorel

/-!
# The accelerated Lévy driver and its Lamperti transform
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.D61

/-- The factor converting the Lévy time to the time scale of the perimeter chain. -/
noncomputable def speed : ℝ≥0 := 2 * tTri

theorem speed_pos : 0 < speed := by
  unfold speed tTri
  have hp : 0 < NNReal.pi := Real.pi_pos
  positivity

theorem isLevyMeasure : SelfSimilarMarkovChains.IsLevyMeasure jumpMeasure := by
  have h := Xi.isLevyMeasure
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [jumpMeasure, Measure.smul_apply, h.zero]
  · simp [jumpMeasure, Measure.smul_apply, h.neg_one]
  · simp [jumpMeasure, Measure.smul_apply, h.one]
  · rw [jumpMeasure, lintegral_smul_measure]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top h.lintegral_lt_top

private theorem scaled_drift : (speed : ℝ) * Xi.drift = drift := by
  have hlog :
      (∫ y, (Real.exp y - 1 - y) ∂levyMeasure) =
        -(∫ x, (1 - x + Real.log x) ∂nu) := by
    rw [levyMeasure, integral_map Real.measurable_log.aemeasurable (by fun_prop),
      ← integral_neg]
    apply integral_congr_ae
    filter_upwards [Xi.ae_mem_nu] with x hx
    rw [Real.exp_log (by linarith [hx.1])]
    ring
  rw [Xi.drift, hlog, K2.integral_drift_nu]
  unfold speed drift
  push_cast
  ring

private theorem scaled_charExponent (l : ℝ) :
    SelfSimilarMarkovChains.charExponent 0 drift jumpMeasure l =
      (speed : ℝ) * SelfSimilarMarkovChains.charExponent 0 Xi.drift levyMeasure l := by
  unfold SelfSimilarMarkovChains.charExponent
  rw [← scaled_drift]
  rw [show jumpMeasure = speed • levyMeasure from rfl, integral_smul_nnreal_measure]
  have hs (z : ℂ) : speed • z = ((speed : ℝ) : ℂ) * z := rfl
  simp only [hs, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_div, neg_zero,
    Complex.ofReal_zero, zero_add, Complex.ofReal_mul]
  ring

/-- Speeding up the driver gives the triplet of the limiting perimeter process. -/
theorem exists_accelerated_driver {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ) :
    ∃ Z : ℝ≥0 → Ω → ℝ, (∀ᵐ ω ∂μ, ∀ t, Z t ω = ξ ω (speed * t)) ∧
      SelfSimilarMarkovChains.IsLevy 0 drift jumpMeasure Z μ ∧
      SelfSimilarMarkovChains.DriftsToBot Z μ := by
  obtain ⟨W, hW, hlevy⟩ := Xi.exists_isLevy_modification hξ
  have hm : Monotone (fun t : ℝ≥0 => speed * t) := fun _ _ h => mul_le_mul_right h _
  refine ⟨fun t ω => W (speed * t) ω, hW.mono (fun _ hw t => hw _), ?_, ?_⟩
  · refine ⟨fun t => hlevy.measurable _, fun ω =>
      isCadlag_comp_monotone (hlevy.cadlag ω) (by fun_prop) hm, ?_, ?_, ?_⟩
    · intro ω
      simpa only [mul_zero] using hlevy.zero ω
    · intro n t ht
      exact hlevy.indep n (fun i => speed * t i) (hm.comp ht)
    · intro s t hst l
      rw [hlevy.charFun_increment _ _ (hm hst), scaled_charExponent]
      congr 1
      push_cast
      ring
  · filter_upwards [hW, Xi.ae_tendsto_atBot hξ] with ω hw hω
    simpa only [Function.comp_def, id_eq, hw] using
      hω.comp ((tendsto_const_mul_atTop_of_pos speed_pos).2 tendsto_id)

private theorem scaled_clock {c : ℝ≥0} (hc : 0 < c) {y : ℝ≥0 → ℝ}
    (hy : IsCadlag y) (γ : ℝ) (u : ℝ≥0) :
    (c : ℝ≥0∞) * clock γ (fun t => y (c * t)) u = clock γ y (c * u) := by
  let f (s : ℝ) := ENNReal.ofReal (Real.exp (γ * y s.toNNReal))
  have hyMeas : Measurable y := BGW.Skorokhod.DLoc.measurable_eval₂.comp
    ((measurable_const (a := (⟨y, hy⟩ : BGW.Skorokhod.DLoc))).prodMk measurable_id)
  have hf : Measurable f :=
    (Real.measurable_exp.comp
      ((hyMeas.comp continuous_real_toNNReal.measurable).const_mul γ)).ennreal_ofReal
  let g (s : ℝ) := (c : ℝ) * s
  have hg : Measurable g := measurable_const_mul _
  have hc' : (0 : ℝ) < c := hc
  have hpre : g ⁻¹' Ioc 0 ((c * u : ℝ≥0) : ℝ) = Ioc 0 (u : ℝ) := by
    ext x
    simp [g, hc', mul_div_cancel_left₀ _ hc'.ne']
  have hmap : (c : ℝ≥0∞) • (volume.restrict (Ioc 0 (u : ℝ))).map g =
      volume.restrict (Ioc 0 ((c * u : ℝ≥0) : ℝ)) := by
    rw [← hpre, ← Measure.restrict_map hg measurableSet_Ioc, ← Measure.restrict_smul]
    congr 1
    simpa [g, abs_of_pos hc', ENNReal.ofReal_coe_nnreal] using
      Real.smul_map_volume_mul_left hc'.ne'
  change (c : ℝ≥0∞) * (∫⁻ s in Ioc 0 (u : ℝ),
    ENNReal.ofReal (Real.exp (γ * y (c * s.toNNReal)))) = _
  rw [clock, ← hmap, lintegral_smul_measure, lintegral_map hf hg]
  congr 1
  apply lintegral_congr
  intro s
  simp [f, g, Real.toNNReal_mul (NNReal.coe_nonneg c)]

/-- Scaling the time of the driving path scales the Lamperti time by the same factor. -/
theorem lamperti_accelerate {c : ℝ≥0} (hc : 0 < c) {y : ℝ≥0 → ℝ}
    (hy : IsCadlag y) (γ : ℝ) (t : ℝ≥0) :
    SelfSimilarMarkovChains.lamperti γ (fun u => y (c * u)) t = lamperti γ y (c * t) := by
  change lamperti γ (fun u => y (c * u)) t = _
  let z : ℝ≥0 → ℝ := fun u => y (c * u)
  have hz : IsCadlag z := isCadlag_comp_monotone hy (by fun_prop)
    (fun _ _ h => mul_le_mul_right h _)
  have hl : (c : ℝ≥0∞) * lifetime γ z = lifetime γ y := by
    apply tendsto_nhds_unique
      (((ENNReal.continuous_const_mul ENNReal.coe_ne_top).tendsto _).comp
        (LampertiPath.tendsto_clock_atTop hz))
    exact ((LampertiPath.tendsto_clock_atTop hy).comp
      ((tendsto_const_mul_atTop_of_pos hc).2 tendsto_id)).congr
        (fun u => (scaled_clock hc hy γ u).symm)
  have hcn : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  have hct : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  by_cases ht : (t : ℝ≥0∞) < lifetime γ z
  · have ht' : ((c * t : ℝ≥0) : ℝ≥0∞) < lifetime γ y := by
      rw [← hl, ENNReal.coe_mul]
      exact ENNReal.mul_lt_mul_right hcn hct ht
    rw [LampertiPath.lamperti_eq_exp hz ht, LampertiPath.lamperti_eq_exp hy ht']
    have hi : LampertiPath.inverseClock γ y (c * t) =
        c * LampertiPath.inverseClock γ z t := by
      apply LampertiPath.inverseClock_eq_of_clock_eq hy ht'
      rw [← scaled_clock hc hy, LampertiPath.clock_inverseClock hz ht, ENNReal.coe_mul]
    rw [hi]
  · have ht' : lifetime γ y ≤ ((c * t : ℝ≥0) : ℝ≥0∞) := by
      rw [← hl, ENNReal.coe_mul]
      exact mul_le_mul_right (not_lt.mp ht) _
    rw [LampertiPath.lamperti_eq_zero (not_lt.mp ht), LampertiPath.lamperti_eq_zero ht']

end PlanarMapsGrowthFragmentations.D61
