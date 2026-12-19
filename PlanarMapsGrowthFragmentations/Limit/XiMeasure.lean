/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import PlanarMapsGrowthFragmentations.Defs.CellSystem

/-!
# Support and second moment of the jump measure of ξ
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations.Xi

/-- The dislocation measure is carried by its defining interval. -/
theorem ae_mem_nu : ∀ᵐ x ∂nu, x ∈ Ico (1 / 2) 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ico)

/-- All logarithmic jumps lie between `-1` and `0`, with strict inequalities. -/
theorem ae_mem_levyMeasure : ∀ᵐ y ∂levyMeasure, y ∈ Ioo (-1 : ℝ) 0 := by
  rw [levyMeasure, ae_map_iff Real.measurable_log.aemeasurable
    (show MeasurableSet {y : ℝ | y ∈ Ioo (-1 : ℝ) 0} from measurableSet_Ioo)]
  filter_upwards [ae_mem_nu] with x hx
  have hx0 : 0 < x := by linarith [hx.1]
  refine ⟨?_, Real.log_neg hx0 hx.2⟩
  have hhalf : -1 < Real.log (1 / 2 : ℝ) := by
    have hexp : 2 < Real.exp 1 := by
      convert Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num) using 1; norm_num
    rw [Real.lt_log_iff_exp_lt (by norm_num), Real.exp_neg]
    exact (inv_lt_comm₀ (Real.exp_pos _) (by norm_num)).2 (by simpa using hexp)
  exact hhalf.trans_le (Real.strictMonoOn_log.monotoneOn (by norm_num) hx0 hx.1)

private theorem norm_log_le {x : ℝ} (hx : x ∈ Ico (1 / 2 : ℝ) 1) :
    ‖Real.log x‖ ≤ 2 * (1 - x) := by
  have hx0 : 0 < x := by linarith [hx.1]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx0)
  rw [Real.log_inv] at h
  rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos hx0.le hx.2.le)]
  calc
    -Real.log x ≤ x⁻¹ - 1 := h
    _ = (1 - x) * x⁻¹ := by field_simp
    _ ≤ (1 - x) * 2 := by
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hx.2.le)
      rw [inv_le_iff_one_le_mul₀ hx0]
      linarith [hx.1]
    _ = _ := mul_comm _ _

/-- The logarithmic jump measure has finite second moment. -/
theorem integrable_sq : Integrable (fun y : ℝ => y ^ 2) levyMeasure := by
  rw [levyMeasure, integrable_map_measure (by fun_prop) Real.measurable_log.aemeasurable]
  unfold nu
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)]
  have h : IntervalIntegrable (fun x : ℝ => x ^ (-1 / 2 : ℝ)) volume 0 (1 / 2) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h' := h.comp_sub_left 1
  norm_num at h'
  have hib : IntegrableOn (fun x : ℝ => (1 - x) ^ (-1 / 2 : ℝ))
      (Ico (1 / 2) 1) := by
    rw [integrableOn_Ico_iff_integrableOn_Ioo]
    convert h'.2.mono_set Ioo_subset_Ioc_self using 1; norm_num
  refine (hib.const_mul (32 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ico] with x hx
  have hx0 : 0 < x := by linarith [hx.1]
  have hd : 0 < 1 - x := sub_pos.mpr hx.2
  have hxpow : x ^ (-5 / 2 : ℝ) ≤ 8 := calc
    x ^ (-5 / 2 : ℝ) ≤ x ^ (-3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hx0 hx.2.le (by norm_num)
    _ = (x ^ 3)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_num
    _ ≤ 8 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hx.1 3]
  have hlog : Real.log x ^ 2 ≤ 4 * (1 - x) ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_log_le hx) 2
    simpa [Real.norm_eq_abs, sq_abs, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using hsq
  simp only [Function.comp_apply, smul_eq_mul, Real.norm_eq_abs]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) _), abs_of_nonneg (by positivity)]
  rw [Real.mul_rpow hx0.le hd.le]
  calc
    _ ≤ (8 * (1 - x) ^ (-5 / 2 : ℝ)) * (4 * (1 - x) ^ 2) := by
      gcongr
    _ = 32 * (1 - x) ^ (-1 / 2 : ℝ) := by
      rw [show (1 - x) ^ (2 : ℕ) = (1 - x) ^ (2 : ℝ) by norm_num,
        show (8 * (1 - x) ^ (-5 / 2 : ℝ)) * (4 * (1 - x) ^ (2 : ℝ)) =
          32 * ((1 - x) ^ (-5 / 2 : ℝ) * (1 - x) ^ (2 : ℝ)) by ring,
        ← Real.rpow_add hd]
      norm_num

/-- The logarithmic jump measure has no atoms. -/
theorem levyMeasure_nullSingleton : NullSingletonClass levyMeasure := by
  constructor
  intro y
  rw [levyMeasure, Measure.map_apply Real.measurable_log (measurableSet_singleton y)]
  have hs : Real.log ⁻¹' ({y} : Set ℝ) ∩ Ico (1 / 2) 1 ⊆ {Real.exp y} := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.2.1]
    have hlog : Real.log x = y := hx.1
    rw [← hlog, Real.exp_log hx0]
    rfl
  have hn : nu {Real.exp y} = 0 := by
    unfold nu
    exact withDensity_absolutelyContinuous _ _ (by simp)
  have he : Real.log ⁻¹' ({y} : Set ℝ) =ᵐ[nu]
      Real.log ⁻¹' ({y} : Set ℝ) ∩ Ico (1 / 2) 1 :=
    ae_mem_nu.mono fun _ hx => propext (and_iff_left hx).symm
  rw [measure_congr he]
  exact measure_mono_null hs hn

/-- The density of the dislocation measure has infinite mass near one. -/
theorem levyMeasure_univ : levyMeasure univ = ∞ := by
  rw [levyMeasure, Measure.map_apply Real.measurable_log MeasurableSet.univ]
  change nu univ = ∞
  by_contra hf
  unfold nu at hf
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hf
  have hi : IntegrableOn (fun x : ℝ => (1 - x) ^ (-5 / 2 : ℝ)) (Ico (1 / 2) 1) := by
    have hp : ∀ᵐ x ∂volume.restrict (Ico (1 / 2 : ℝ) 1), 0 ≤ (1 - x) ^ (-5 / 2 : ℝ) := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ico] with x hx
      exact Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _
    have hc : ContinuousOn (fun x : ℝ => (1 - x) ^ (-5 / 2 : ℝ)) (Ico (1 / 2) 1) :=
      ContinuousOn.rpow_const (by fun_prop) fun _ hx => .inl (sub_pos.mpr hx.2).ne'
    refine ⟨hc.aestronglyMeasurable measurableSet_Ico, (hasFiniteIntegral_iff_ofReal hp).mpr ?_⟩
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) (lt_top_iff_ne_top.mpr hf)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ico] with x hx
    apply ENNReal.ofReal_le_ofReal
    have hd := sub_pos.mpr hx.2
    exact Real.rpow_le_rpow_of_nonpos (mul_pos (by linarith [hx.1]) hd)
      (by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2.le) hd.le]) (by norm_num)
  have hu : IntervalIntegrable (fun x : ℝ => (1 - x) ^ (-5 / 2 : ℝ)) volume (1 / 2) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
    exact hi.mono_set Ioo_subset_Ico_self
  have hv := hu.comp_sub_left 1
  have hw : IntegrableOn (fun x : ℝ => x ^ (-5 / 2 : ℝ)) (Ioo 0 (1 / 2)) := by
    have hw' := hv.2.mono_set Ioo_subset_Ioc_self
    convert hw' using 1 <;> norm_num
  have h := (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp hw
  norm_num at h

end PlanarMapsGrowthFragmentations.Xi
