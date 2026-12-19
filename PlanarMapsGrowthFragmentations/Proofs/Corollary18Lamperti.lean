/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition12Substitution
public import PlanarMapsGrowthFragmentations.Limit.LampertiPathScaling

/-!
# The reciprocal clock at a general starting size
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.Corollary18Node

open Proposition12Node K4InverseSampling

/-- The peeling lifetime of a twig with initial size `x`. -/
noncomputable def twigLifetime (x : ℝ≥0) (y : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  rootLifetime y * ((x ^ (3 / 2 : ℝ) : ℝ≥0) : ℝ≥0∞)

/-- The height clock after rescaling the unit-size Lamperti path to initial size `x`. -/
noncomputable def twigLimitHeight (x : ℝ≥0) (y : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ≥0 :=
  x ^ (1 / 2 : ℝ) * lampertiHeight y (s / x ^ (3 / 2 : ℝ))

private theorem before_twigLifetime_iff {x : ℝ≥0} (hx : 0 < x)
    {y : ℝ≥0 → ℝ} {s : ℝ≥0} :
    s ∈ beforeAbsorption (twigLifetime x y) ↔
      s / x ^ (3 / 2 : ℝ) ∈ beforeAbsorption (rootLifetime y) := by
  have hd : 0 < x ^ (3 / 2 : ℝ) := NNReal.rpow_pos hx
  change _ ↔ ((s / x ^ (3 / 2 : ℝ) : ℝ≥0) : ℝ≥0∞) < _
  rw [ENNReal.coe_div hd.ne',
    ENNReal.div_lt_iff (Or.inl (by exact_mod_cast hd.ne')) (Or.inl ENNReal.coe_ne_top)]
  rfl

/-- For any positive initial size, integrating the reciprocal of the peeling path yields
the height clock up to the peeling lifetime. -/
theorem coe_twigLimitHeight_eq_integral {x : ℝ≥0} (hx : 0 < x)
    {y : ℝ≥0 → ℝ} (hy : IsCadlag y) (hdecay : Tendsto y atTop atBot)
    {s : ℝ≥0} (hs : s ∈ beforeAbsorption (twigLifetime x y)) :
    (twigLimitHeight x y s : ℝ) = (aTri : ℝ) * ∫ t in (0 : ℝ)..(s : ℝ),
      1 / LampertiPath.scaled (3 / 2) y x (2 * tTri) t.toNNReal := by
  let d : ℝ≥0 := x ^ (3 / 2 : ℝ)
  have hd : 0 < d := NNReal.rpow_pos hx
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hxR : (x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  have hre : d = x ^ (1 / 2 : ℝ) * x := by
    dsimp [d]
    rw [← NNReal.rpow_add_one hx.ne']
    norm_num
  have hscale : d / x = x ^ (1 / 2 : ℝ) := by rw [hre, mul_div_cancel_right₀ _ hx.ne']
  let g (t : ℝ) := 1 / cellXTilde y (2 * tTri * t.toNNReal)
  have hcomp (t : ℝ) :
      1 / LampertiPath.scaled (3 / 2) y x (2 * tTri) t.toNNReal =
        (x : ℝ)⁻¹ * g ((d : ℝ)⁻¹ * t) := by
    have hc : ((d : ℝ)⁻¹ * t).toNNReal = d⁻¹ * t.toNNReal := by
      rw [Real.toNNReal_mul (by positivity : 0 ≤ (d : ℝ)⁻¹)]
      rw [← NNReal.coe_inv, Real.toNNReal_coe]
    dsimp only [g]
    rw [LampertiPath.scaled, hc, NNReal.rpow_neg, cellXTilde]
    rw [show (x ^ (3 / 2 : ℝ))⁻¹ * (2 * tTri) * t.toNNReal =
      2 * tTri * (d⁻¹ * t.toNNReal) by dsimp [d]; ac_rfl]
    rw [one_div, mul_inv, one_div]
  have hrate : (d : ℝ)⁻¹ ≠ 0 := inv_ne_zero hdR
  simp_rw [hcomp]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left g hrate]
  simp only [mul_zero, smul_eq_mul, inv_inv]
  change ((x ^ (1 / 2 : ℝ) : ℝ≥0) : ℝ) * (lampertiHeight y (s / d) : ℝ) = _
  rw [coe_lampertiHeight_eq_integral hy hdecay ((before_twigLifetime_iff hx).mp hs)]
  rw [show ((s / d : ℝ≥0) : ℝ) = (d : ℝ)⁻¹ * s by rw [NNReal.coe_div, div_eq_inv_mul]]
  change ((x ^ (1 / 2 : ℝ) : ℝ≥0) : ℝ) * ((aTri : ℝ) * (∫ t in 0.._, g t)) = _
  rw [← show (d : ℝ) / (x : ℝ) = ((x ^ (1 / 2 : ℝ) : ℝ≥0) : ℝ) by exact_mod_cast hscale]
  ring

/-- The clock is strictly increasing on the live interval of any positive initial size. -/
theorem strictMonoOn_twigLimitHeight {x : ℝ≥0} (hx : 0 < x)
    {y : ℝ≥0 → ℝ} (hy : IsCadlag y) :
    StrictMonoOn (twigLimitHeight x y) (beforeAbsorption (twigLifetime x y)) := by
  intro s hs t ht hst
  apply mul_lt_mul_of_pos_left _ (NNReal.rpow_pos hx)
  exact strictMonoOn_lampertiHeight hy ((before_twigLifetime_iff hx).mp hs)
    ((before_twigLifetime_iff hx).mp ht) (div_lt_div_of_pos_right hst (NNReal.rpow_pos hx))

/-- The live clock for a scaled cell is continuous. -/
theorem continuousOn_twigLimitHeight {x : ℝ≥0} (hx : 0 < x)
    {y : ℝ≥0 → ℝ} (hy : IsCadlag y) :
    ContinuousOn (twigLimitHeight x y) (beforeAbsorption (twigLifetime x y)) := by
  apply ContinuousOn.const_mul
  apply (continuousOn_lampertiHeight hy).comp (continuous_id.div_const _).continuousOn
  intro s hs
  exact (before_twigLifetime_iff hx).mp hs

private theorem scaled_eq_unit (γ : ℝ) (x c : ℝ≥0) (y : ℝ≥0 → ℝ) (s : ℝ≥0) :
    LampertiPath.scaled γ y x c s = x * lamperti γ y (c * (s / x ^ γ)) := by
  unfold LampertiPath.scaled
  rw [NNReal.rpow_neg, div_eq_mul_inv]
  congr 2
  ac_rfl

/-- Inverse height sampling changes the Lamperti index from `3/2` to `1/2`
at the same positive initial size, with the speed in Corollary 18. -/
theorem inverseClockPath_twigLimitHeight {x : ℝ≥0} (hx : 0 < x)
    {y : ℝ≥0 → ℝ} (hy : IsCadlag y) :
    inverseClockPath (twigLifetime x y) (twigLimitHeight x y)
      (LampertiPath.scaled (3 / 2) y x (2 * tTri)) =
      LampertiPath.scaled (1 / 2) y x (2 * tTri / aTri) := by
  classical
  funext r
  let d : ℝ≥0 := x ^ (3 / 2 : ℝ)
  let e : ℝ≥0 := x ^ (1 / 2 : ℝ)
  have hd : 0 < d := NNReal.rpow_pos hx
  have he : 0 < e := NNReal.rpow_pos hx
  rw [scaled_eq_unit]
  change _ = (x : ℝ) * cellXBar y (r / e)
  rw [← inverseClockPath_lampertiHeight hy]
  let R := beforeAbsorption (rootLifetime y)
  by_cases hr : ∃ t ∈ R, lampertiHeight y t = r / e
  · obtain ⟨t, ht, hrt⟩ := hr
    let s := t * d
    have hsdiv : s / d = t := mul_div_cancel_right₀ _ hd.ne'
    have hs : s ∈ beforeAbsorption (twigLifetime x y) := by
      apply (before_twigLifetime_iff hx).mpr
      rwa [show s / x ^ (3 / 2 : ℝ) = t from hsdiv]
    have hbr : twigLimitHeight x y s = r := by
      change e * lampertiHeight y (s / d) = r
      rw [hsdiv, hrt, mul_div_cancel₀ _ he.ne']
    rw [← hbr, inverseClockPath_apply (strictMonoOn_twigLimitHeight hx hy) hs,
      hbr, ← hrt, inverseClockPath_apply (strictMonoOn_lampertiHeight hy) ht,
      scaled_eq_unit]
    change (x : ℝ) * lamperti (3 / 2) y (2 * tTri * (s / d)) = _
    rw [hsdiv]
    rfl
  · have hnot : ¬ ∃ s ∈ beforeAbsorption (twigLifetime x y), twigLimitHeight x y s = r := by
      rintro ⟨s, hs, hsr⟩
      apply hr
      refine ⟨s / d, (before_twigLifetime_iff hx).mp hs, ?_⟩
      change e * lampertiHeight y (s / d) = r at hsr
      exact (eq_div_iff_mul_eq he.ne').mpr ((mul_comm _ _).trans hsr)
    rw [inverseClockPath, dite_eq_right hnot]
    rw [inverseClockPath, dite_eq_right hr, mul_zero]

end PlanarMapsGrowthFragmentations.Corollary18Node
