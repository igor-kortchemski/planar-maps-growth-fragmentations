/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import PlanarMapsGrowthFragmentations.Weights.StepConvergence

/-!
# Limits of quadratic tests of the one-step perimeter ratio
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations
namespace K1Weights

open Filter MeasureTheory Set Topology intervalIntegral

private lemma weighted_integrable {F : ℝ → ℝ} (hF : Measurable F) {M : ℝ}
    (_hM : 0 ≤ M) (hq : ∀ y ∈ Icc (1 / 2 : ℝ) 1, |F y| ≤ M * (1 - y) ^ 2) :
    IntervalIntegrable (fun x => (x * (1 - x)) ^ (-5 / 2 : ℝ) * F x)
      volume (1 / 2) 1 := by
  rw [← K2.integrable_nu_iff F]
  apply (K2.integrable_sq_nu.const_mul M).mono' hF.aestronglyMeasurable
  filter_upwards [K2.ae_nu_mem] with x hx
  simpa only [Real.norm_eq_abs] using hq x ⟨hx.1, hx.2.le⟩

private lemma integral_reflected {F : ℝ → ℝ} (hF : Measurable F) {M : ℝ} (hM : 0 ≤ M)
    (hq : ∀ y ∈ Icc (1 / 2 : ℝ) 1, |F y| ≤ M * (1 - y) ^ 2) :
    (∫ x in Ioo (0 : ℝ) 1,
      ((tTri : ℝ) * (x * (1 - x)) ^ (-5 / 2 : ℝ)) * F (max x (1 - x))) =
      2 * tTri * ∫ x, F x ∂nu := by
  let f (x : ℝ) := (x * (1 - x)) ^ (-5 / 2 : ℝ) * F x
  let g (x : ℝ) := (x * (1 - x)) ^ (-5 / 2 : ℝ) * F (max x (1 - x))
  have hf : IntervalIntegrable f volume (1 / 2) 1 := weighted_integrable hF hM hq
  have heq₁ : EqOn g (fun x => f (1 - x)) (Icc 0 (1 / 2)) := by
    intro x hx
    dsimp [g, f]
    rw [max_eq_right (by linarith [hx.2]), show 1 - (1 - x) = x by ring, mul_comm (1 - x) x]
  have heq₂ : EqOn g f (Icc (1 / 2) 1) := by
    intro x hx
    dsimp [g, f]
    rw [max_eq_left (by linarith [hx.1])]
  have hf₁ : IntervalIntegrable (fun x => f (1 - x)) volume 0 (1 / 2) := by
    have h := (hf.comp_sub_left 1).symm
    rw [sub_self, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
    exact h
  have hg₁ : IntervalIntegrable g volume 0 (1 / 2) :=
    hf₁.congr fun x hx => (heq₁ (x := x) (by
      have hh := uIoc_subset_uIcc hx
      rwa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hh)).symm
  have hg₂ : IntervalIntegrable g volume (1 / 2) 1 :=
    hf.congr fun x hx => (heq₂ (x := x) (by
      have hh := uIoc_subset_uIcc hx
      rwa [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hh)).symm
  have h₁ : (∫ x in (0 : ℝ)..(1 / 2), g x) = ∫ x in (1 / 2 : ℝ)..1, f x := by
    rw [intervalIntegral.integral_congr (fun x hx => heq₁
      (by rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx; exact hx)),
      intervalIntegral.integral_comp_sub_left]
    norm_num
  have h₂ : (∫ x in (1 / 2 : ℝ)..1, g x) = ∫ x in (1 / 2 : ℝ)..1, f x :=
    intervalIntegral.integral_congr fun x hx => heq₂
      (by rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx; exact hx)
  simp_rw [mul_assoc]
  change (∫ x in Ioo (0 : ℝ) 1, (tTri : ℝ) * g x) = _
  rw [MeasureTheory.integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← integral_add_adjacent_intervals hg₁ hg₂, h₁, h₂, K2.nu_integral]
  change (tTri : ℝ) * ((∫ x in (1 / 2 : ℝ)..1, f x) +
    ∫ x in (1 / 2 : ℝ)..1, f x) = _
  ring

private lemma bNew_le_one (hZ : PartitionFunction) {p : ℕ} (hp : 3 ≤ p) :
    bNew p ≤ 1 := by
  have h := peeling_probabilities hZ (show 1 ≤ p by omega)
  simp only [show p ≠ 2 by omega, ite_false, add_zero] at h
  have hs : 0 ≤ ∑ k ∈ Finset.range p, bSplit p k :=
    Finset.sum_nonneg fun k hk => bSplit_nonneg hZ (by omega) (Finset.mem_range.mp hk)
  linarith

private lemma tendsto_creation (hZ : PartitionFunction) {F : ℝ → ℝ} {M : ℝ}
    (_hM : 0 ≤ M) (hquad : ∀ y ∈ Icc (1 / 2 : ℝ) 2, |F y| ≤ M * (1 - y) ^ 2) :
    Tendsto (fun p : ℕ => (p : ℝ) ^ (3 / 2 : ℝ) * bNew p * F ((p + 1 : ℝ) / p))
      atTop (𝓝 0) := by
  have hz : Tendsto (fun p : ℕ => M * (p : ℝ) ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul M
  apply squeeze_zero_norm' _ hz
  filter_upwards [eventually_ge_atTop 3] with p hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hp2 : (1 / 2 : ℝ) ≤ ((p : ℝ) + 1) / p :=
    (le_div_iff₀ hp0).mpr (by linarith)
  have hp3 : ((p : ℝ) + 1) / p ≤ 2 := (div_le_iff₀ hp0).mpr (by linarith)
  have hF := hquad _ ⟨hp2, hp3⟩
  have hr : 1 - ((p : ℝ) + 1) / p = -(p : ℝ)⁻¹ := by field_simp; ring
  rw [hr, neg_sq] at hF
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (mul_nonneg (by positivity) (bNew_nonneg hZ (by omega)))]
  calc
    _ ≤ ((p : ℝ) ^ (3 / 2 : ℝ) * 1) * (M * ((p : ℝ)⁻¹) ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (bNew_le_one hZ hp) (by positivity))
        hF (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [show -(1 / 2 : ℝ) = 3 / 2 + -2 by norm_num, Real.rpow_add hp0,
        Real.rpow_neg hp0.le, Real.rpow_two, inv_pow]
      ring

/-- For a ratio test with a quadratic bound near one, the rescaled logarithmic step-law
integral of that test composed with the exponential converges to the dislocation integral. -/
theorem tendsto_ratio_test (hZ : PartitionFunction) (F : ℝ → ℝ) (hm : Measurable F)
    (hc : ∀ y ∈ Ioo (0 : ℝ) 1, ContinuousAt F y) {M : ℝ} (hM : 0 ≤ M)
    (hquad : ∀ y ∈ Icc (1 / 2 : ℝ) 2, |F y| ≤ M * (1 - y) ^ 2) :
    Tendsto (fun p : ℕ => (p : ℝ) ^ (3 / 2 : ℝ) * ∫ x, F (Real.exp x) ∂logStepLaw p)
      atTop (𝓝 (2 * tTri * ∫ x, F x ∂nu)) := by
  have hq : ∀ y ∈ Icc (1 / 2 : ℝ) 1, |F y| ≤ M * (1 - y) ^ 2 :=
    fun y hy => hquad y ⟨hy.1, hy.2.trans (by norm_num)⟩
  have hs := tendsto_splitSum hZ F hc hM hq
  rw [show -(5 / 2 : ℝ) = -5 / 2 by ring] at hs
  rw [integral_reflected hm hM hq] at hs
  have h := (tendsto_creation hZ hM hquad).add hs
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 3] with p hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  rw [integral_logStepLaw hZ hp, mul_add, Real.exp_log (by positivity)]
  rw [mul_assoc ((p : ℝ) ^ (3 / 2 : ℝ))]
  congr 1
  apply congrArg ((p : ℝ) ^ (3 / 2 : ℝ) * ·)
  apply Finset.sum_congr rfl
  intro k _
  have hn : (0 : ℝ) < (↑(max (k + 1) (p - k)) : ℝ) := by positivity
  rw [Real.exp_log (div_pos hn hp0)]
  rfl

end K1Weights
end PlanarMapsGrowthFragmentations
