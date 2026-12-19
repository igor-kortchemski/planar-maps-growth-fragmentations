/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.CellSup
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import PlanarMapsGrowthFragmentations.Limit.CellMeasurable

/-!
# Moments of the supremum of one cell

The cubic crossing tail gives the required `q`-moments by the layer-cake formula.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.CellSup

/-- The `q`-moment of the exponential running supremum is bounded by `3 / (3 - q)`. -/
theorem lintegral_iSup_exp_rpow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ)
    {q : ℝ} (hq : 0 < q) (hq3 : q < 3) :
    (∫⁻ ω, ENNReal.ofReal ((⨆ t, Real.exp (ξ ω t)) ^ q) ∂μ) ≤
      ENNReal.ofReal (3 / (3 - q)) := by
  let S (ω : Ω) : ℝ := ⨆ t, Real.exp (ξ ω t)
  have hS_meas : AEMeasurable S μ := by
    apply aemeasurable_iSup_of_rightContinuous
    · intro r
      exact (hξ.measurable (r : ℝ≥0)).exp.aemeasurable
    · exact hξ.cadlag.mono fun ω hω =>
      by simpa only [Function.comp_def] using hω.1.continuous_comp Real.continuous_exp
  have hS_nonneg : 0 ≤ᵐ[μ] S :=
    ae_of_all _ fun ω => Real.iSup_nonneg fun t => (Real.exp_pos _).le
  let F (t : ℝ) : ℝ≥0∞ := μ {ω | t ≤ S ω} * ENNReal.ofReal (t ^ (q - 1))
  have hsmall : (∫⁻ t in Ioc (0 : ℝ) 1, F t) ≤ ENNReal.ofReal (1 / q) := by
    have hInt : IntegrableOn (fun t => t ^ (q - 1)) (Ioc (0 : ℝ) 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun t => t ^ (q - 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact Real.rpow_nonneg ht.1.le _
    have hcalc : (∫ t in Ioc (0 : ℝ) 1, t ^ (q - 1)) = 1 / q := by
      rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith)),
        show q - 1 + 1 = q by ring, Real.one_rpow, Real.zero_rpow hq.ne']
      simp
    calc
      _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (q - 1)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        calc
          μ {ω | t ≤ S ω} * ENNReal.ofReal (t ^ (q - 1)) ≤
              1 * ENNReal.ofReal (t ^ (q - 1)) := by
            gcongr
            calc
              μ {ω | t ≤ S ω} ≤ μ Set.univ := measure_mono (subset_univ _)
              _ = 1 := measure_univ
          _ = _ := one_mul _
      _ = ENNReal.ofReal (∫ t in Ioc (0 : ℝ) 1, t ^ (q - 1)) :=
        (ofReal_integral_eq_lintegral_ofReal hInt hnn).symm
      _ = _ := by rw [hcalc]
  have hbig : (∫⁻ t in Ioi (1 : ℝ), F t) ≤ ENNReal.ofReal (1 / (3 - q)) := by
    have hInt : IntegrableOn (fun t => t ^ (q - 4)) (Ioi (1 : ℝ)) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] fun t => t ^ (q - 4) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact Real.rpow_nonneg (zero_le_one.trans ht.le) _
    have hcalc : (∫ t in Ioi (1 : ℝ), t ^ (q - 4)) = 1 / (3 - q) := by
      rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, show q - 4 + 1 = q - 3 by ring,
        Real.one_rpow]
      field_simp [show q - 3 ≠ 0 by linarith, show 3 - q ≠ 0 by linarith]
      ; ring
    calc
      _ ≤ ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (q - 4)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := zero_lt_one.trans ht
        have htail : μ {ω | t ≤ S ω} ≤ ENNReal.ofReal (t ^ (-3 : ℝ)) := by
          rw [← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal (measureReal_le_exp_iSup_le_inv_pow_three hξ ht0)
        calc
          F t ≤ ENNReal.ofReal (t ^ (-3 : ℝ)) * ENNReal.ofReal (t ^ (q - 1)) := by
            dsimp only [F]
            exact mul_le_mul_left htail _
          _ = ENNReal.ofReal (t ^ (-3 : ℝ) * t ^ (q - 1)) :=
            (ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _)).symm
          _ = _ := by
            congr 1
            rw [← Real.rpow_add ht0]
            congr 1
            ring
      _ = ENNReal.ofReal (∫ t in Ioi (1 : ℝ), t ^ (q - 4)) :=
        (ofReal_integral_eq_lintegral_ofReal hInt hnn).symm
      _ = _ := by rw [hcalc]
  rw [MeasureTheory.lintegral_rpow_eq_lintegral_meas_le_mul μ hS_nonneg hS_meas hq]
  change ENNReal.ofReal q * (∫⁻ t in Ioi (0 : ℝ), F t) ≤ _
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, lintegral_union measurableSet_Ioi
    (Ioc_disjoint_Ioi le_rfl)]
  calc
    _ ≤ ENNReal.ofReal q * (ENNReal.ofReal (1 / q) + ENNReal.ofReal (1 / (3 - q))) :=
      mul_le_mul_right (add_le_add hsmall hbig) _
    _ = ENNReal.ofReal (q * (1 / q + 1 / (3 - q))) := by
      rw [ENNReal.ofReal_mul hq.le, ENNReal.ofReal_add (by positivity) (by positivity)]
    _ = _ := by
      congr 1
      field_simp [hq.ne', show 3 - q ≠ 0 by linarith]
      ; ring

private theorem bddAbove_exp_of_isCadlag_atBot {y : ℝ≥0 → ℝ}
    (hy : IsCadlag y) (hdecay : Tendsto y atTop atBot) :
    BddAbove (Set.range fun t => Real.exp (y t)) := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hdecay.eventually_le_atBot 0)
  have hbdd : BddAbove (y '' Set.Icc 0 T) :=
    isBounded_iff_bddBelow_bddAbove.mp
      (isBounded_image_of_isCadlag_of_isCompact hy isCompact_Icc) |>.2
  obtain ⟨B, hB⟩ := hbdd
  refine ⟨max (Real.exp B) 1, ?_⟩
  rintro _ ⟨s, rfl⟩
  by_cases hs : (s : ℝ) ≤ T
  · apply le_max_of_le_left
    rw [Real.exp_le_exp]
    apply hB
    exact ⟨s, ⟨bot_le, hs⟩, rfl⟩
  · apply le_max_of_le_right
    rw [Real.exp_le_one_iff]
    exact hT s (le_of_not_ge hs)

private theorem lamperti_rpow_le {γ : ℝ} {y : ℝ≥0 → ℝ}
    (hb : BddAbove (Set.range fun s => Real.exp (y s))) {q : ℝ} (hq : 0 ≤ q) (t : ℝ≥0) :
    (lamperti γ y t) ^ q ≤ (⨆ s, Real.exp (y s)) ^ q := by
  have hnonneg : 0 ≤ lamperti γ y t := by
    classical
    rw [lamperti]
    split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  apply Real.rpow_le_rpow hnonneg _ hq
  by_cases ht : (t : ℝ≥0∞) < lifetime γ y
  · rw [lamperti, ite_eq_left ht]
    exact le_ciSup hb _
  · rw [lamperti, ite_eq_right ht]
    exact Real.iSup_nonneg fun s => (Real.exp_pos _).le

/-- Lamperti powers have the same a.e.-measurable running supremum as the driving path. -/
theorem aemeasurable_iSup_lamperti_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ)
    {γ q : ℝ} (hq : 0 < q) :
    AEMeasurable (fun ω => ⨆ t, (lamperti γ (ξ ω) t) ^ q) μ := by
  obtain ⟨Z, hZ, hv⟩ := Xi.exists_measurable_cadlag_version hξ.measurable hξ.cadlag
  have hcont : Continuous (fun x : ℝ => x ^ q) :=
    continuous_id.rpow continuous_const fun _ => Or.inr hq
  apply aemeasurable_iSup_of_rightContinuous
  · intro r
    have hm : Measurable (fun ω => lamperti γ (Z ω).1 r) := by
      have hj := CellMeasurable.measurable_lamperti (fun ω => (Z ω).2)
        (fun u => (BGW.Skorokhod.DLoc.measurable_eval u).comp hZ) γ
      exact hj.comp (measurable_id.prodMk measurable_const)
    apply (hcont.measurable.comp hm).aemeasurable.congr
    filter_upwards [hv] with ω hω
    change (lamperti γ (Z ω).1 r) ^ q = (lamperti γ (ξ ω) r) ^ q
    rw [hω]
  · filter_upwards [hξ.cadlag, Xi.ae_tendsto_atBot hξ] with ω hcad hdecay
    exact (LampertiPath.isCadlag_lamperti hcad hdecay).1.continuous_comp hcont

/-- The `q`-moment of the Lamperti running supremum obeys the same `3 / (3 - q)` bound. -/
theorem lintegral_iSup_lamperti_rpow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ)
    {γ q : ℝ} (hq : 0 < q) (hq3 : q < 3) :
    (∫⁻ ω, ENNReal.ofReal ((⨆ t, (lamperti γ (ξ ω) t) ^ q)) ∂μ) ≤
      ENNReal.ofReal (3 / (3 - q)) := by
  apply (lintegral_mono_ae ?_).trans (lintegral_iSup_exp_rpow_le hξ hq hq3)
  filter_upwards [hξ.cadlag, Xi.ae_tendsto_atBot hξ] with ω hcad hdecay
  exact ENNReal.ofReal_le_ofReal (ciSup_le fun t =>
    lamperti_rpow_le (bddAbove_exp_of_isCadlag_atBot hcad hdecay) hq.le t)

/-- The ancestor-cell supremum is a.e. measurable in the same form. -/
theorem aemeasurable_iSup_cell_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    {γ q : ℝ} {c : ℝ≥0} (hc : 0 < c) (hq : 0 < q) :
    AEMeasurable (fun ω => ⨆ t, (cell γ c (ξ ω) [] t) ^ q) μ := by
  apply (aemeasurable_iSup_lamperti_rpow (hξ.isXi []) (γ := γ) hq).congr
  filter_upwards with ω
  have heq : cell γ c (ξ ω) [] = LampertiPath.scaled γ (ξ ω []) 1 c :=
    funext (CellScale.cell_nil_eq_scaled (γ := γ) (c := c) (y := ξ ω))
  rw [heq, CellScale.iSup_scaled_rpow zero_lt_one hc hq.le]
  simp only [NNReal.coe_one, Real.one_rpow, one_mul]

/-- The ancestor-cell supremum has `q`-moment at most `3 / (3 - q)`. -/
theorem lintegral_iSup_ancestor_cell_rpow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    {γ q : ℝ} {c : ℝ≥0} (hc : 0 < c) (hq : 0 < q) (hq3 : q < 3) :
    (∫⁻ ω, ENNReal.ofReal ((⨆ t, (cell γ c (ξ ω) [] t) ^ q)) ∂μ) ≤
      ENNReal.ofReal (3 / (3 - q)) := by
  calc
    _ = ∫⁻ ω, ENNReal.ofReal ((⨆ t, (lamperti γ (ξ ω []) t) ^ q)) ∂μ := by
      apply lintegral_congr
      intro ω
      have heq : cell γ c (ξ ω) [] = LampertiPath.scaled γ (ξ ω []) 1 c :=
        funext (CellScale.cell_nil_eq_scaled (γ := γ) (c := c) (y := ξ ω))
      rw [heq, CellScale.iSup_scaled_rpow zero_lt_one hc hq.le]
      simp only [NNReal.coe_one, Real.one_rpow, one_mul]
    _ ≤ _ := lintegral_iSup_lamperti_rpow_le (hξ.isXi []) hq hq3

end PlanarMapsGrowthFragmentations.CellSup
