/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.Levy.Convolution
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import PlanarMapsGrowthFragmentations.Limit.XiMeasure

/-!
# The complex exponent and its two real-line restrictions
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations.Xi

/-- The exponentially compensated jump kernel. -/
noncomputable def kernel (z : ℂ) (y : ℝ) : ℂ := Complex.exp (z * y) - 1 - z * y

private theorem norm_kernel_le {z : ℂ} {y R : ℝ} (hz : ‖z‖ ≤ R) (hy : ‖y‖ ≤ 1) :
    ‖kernel z y‖ ≤ (R ^ 2 * Real.exp R) * y ^ 2 := by
  have hn : ‖z * (y : ℂ)‖ ≤ R := by
    rw [norm_mul, Complex.norm_real]
    exact (mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans (by simpa using hz)
  calc
    ‖kernel z y‖ ≤ ‖z * (y : ℂ)‖ ^ 2 * Real.exp ‖z * (y : ℂ)‖ := by
      convert Complex.norm_exp_sub_sum_le_norm_mul_exp (z * (y : ℂ)) 2 using 1
      simp [kernel, Finset.sum_range_succ, sub_sub]
    _ ≤ ‖z * (y : ℂ)‖ ^ 2 * Real.exp R := by gcongr
    _ ≤ _ := by
      rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
      calc
        ‖z‖ ^ 2 * y ^ 2 * Real.exp R ≤ R ^ 2 * y ^ 2 * Real.exp R := by gcongr
        _ = _ := by ring

/-- The compensated kernel is integrable for bounded jumps with finite second moment. -/
theorem integrable_kernel {π : Measure ℝ} (hsq : Integrable (fun y : ℝ => y ^ 2) π)
    (hs : ∀ᵐ y ∂π, ‖y‖ ≤ 1) (z : ℂ) : Integrable (kernel z) π :=
  (hsq.const_mul (‖z‖ ^ 2 * Real.exp ‖z‖)).mono' (by unfold kernel; fun_prop)
    (hs.mono fun _ hy => norm_kernel_le le_rfl hy)

/-- The jump integral is entire for bounded jumps with finite second moment. -/
theorem differentiable_kernel_integral {π : Measure ℝ}
    (hsq : Integrable (fun y : ℝ => y ^ 2) π) (hs : ∀ᵐ y ∂π, ‖y‖ ≤ 1) :
    Differentiable ℂ (fun z => ∫ y, kernel z y ∂π) := by
  intro z
  let R := ‖z‖ + 1
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := kernel) (F' := fun w y => (y : ℂ) * (Complex.exp (w * y) - 1))
    (bound := fun y => (R * Real.exp R) * y ^ 2)
    (Metric.ball_mem_nhds z zero_lt_one) ?_ (integrable_kernel hsq hs z)
    (by fun_prop) ?_ (hsq.const_mul _) ?_).2.differentiableAt
  · exact Eventually.of_forall fun w => by unfold kernel; fun_prop
  · filter_upwards [hs] with y hy w hw
    have hw' : ‖w‖ ≤ R := by
      have hh := norm_le_norm_sub_add w z
      rw [Metric.mem_ball, dist_eq_norm] at hw
      dsimp [R]
      linarith
    have hn : ‖w * (y : ℂ)‖ ≤ R := by
      rw [norm_mul, Complex.norm_real]
      exact (mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans (by simpa using hw')
    have h₁ : ‖Complex.exp (w * y) - 1‖ ≤ ‖w * (y : ℂ)‖ * Real.exp ‖w * (y : ℂ)‖ := by
      simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp (w * (y : ℂ)) 1
    rw [norm_mul, Complex.norm_real]
    calc
      _ ≤ ‖y‖ * (‖w * (y : ℂ)‖ * Real.exp ‖w * (y : ℂ)‖) := by gcongr
      _ ≤ ‖y‖ * (R * ‖y‖ * Real.exp R) := by
        rw [norm_mul, Complex.norm_real]
        gcongr
        simpa only [norm_mul, Complex.norm_real] using hn
      _ = _ := by
        rw [show y ^ 2 = ‖y‖ ^ 2 by simp [Real.norm_eq_abs, sq_abs]]
        ring
  · exact ae_of_all _ fun y w _ => by
      unfold kernel
      have h := (Complex.hasDerivAt_exp (w * y)).comp w ((hasDerivAt_id w).mul_const (y : ℂ))
      have h' := (h.sub_const 1).sub ((hasDerivAt_id w).mul_const (y : ℂ))
      change HasDerivAt (fun v => Complex.exp (v * y) - 1 - v * y) _ w at h'
      convert h' using 1
      ring

/-- The jumps have absolute magnitude at most one. -/
theorem ae_norm_le : ∀ᵐ y ∂levyMeasure, ‖y‖ ≤ 1 :=
  ae_mem_levyMeasure.mono fun y hy => by
    rw [Real.norm_eq_abs, abs_of_nonpos hy.2.le]
    linarith [hy.1]

/-- Drift for the convention that subtracts the full linear jump term. -/
noncomputable def drift : ℝ :=
  -(8 / 3) - ∫ y, (Real.exp y - 1 - y) ∂levyMeasure

/-- The compensated exponent extended to complex arguments. -/
noncomputable def exponent (z : ℂ) : ℂ :=
  z * drift + ∫ y, kernel z y ∂levyMeasure

/-- The compensated exponent is entire. -/
theorem differentiable_exponent : Differentiable ℂ exponent :=
  (differentiable_id.mul_const _).add (differentiable_kernel_integral integrable_sq ae_norm_le)

/-- The real jump remainder is the real part of its complex counterpart. -/
theorem integrable_real_kernel (q : ℝ) :
    Integrable (fun y => Real.exp (q * y) - 1 - q * y) levyMeasure := by
  have h := (integrable_kernel integrable_sq ae_norm_le (q : ℂ)).re
  simpa [kernel, ← Complex.ofReal_exp, ← Complex.ofReal_mul] using h

/-- The difference between linear compensation and the compensation in Ψ is integrable. -/
theorem integrable_correction :
    Integrable (fun y => Real.exp y - 1 - y) levyMeasure := by
  simpa using integrable_real_kernel 1

/-- The restriction to the real axis agrees with Ψ. -/
theorem exponent_ofReal (q : ℝ) : exponent q = (Psi q : ℂ) := by
  have hk : (↑(∫ y, (Real.exp (q * y) - 1 - q * y) ∂levyMeasure) : ℂ) =
      ∫ y, kernel q y ∂levyMeasure := by
    rw [← integral_complex_ofReal]
    congr 1
    funext y
    simp [kernel]
  have hident :
      (∫ x, (x ^ q - 1 + q * (1 - x)) ∂nu) =
        ∫ y, ((Real.exp (q * y) - 1 - q * y) - q * (Real.exp y - 1 - y)) ∂levyMeasure := by
    rw [levyMeasure, integral_map Real.measurable_log.aemeasurable (by fun_prop)]
    apply integral_congr_ae
    filter_upwards [ae_mem_nu] with x hx
    have hx0 : 0 < x := by linarith [hx.1]
    rw [Real.rpow_def_of_pos hx0, Real.exp_log hx0, mul_comm (Real.log x)]
    ring
  rw [exponent, ← hk, Psi, hident,
    integral_sub (integrable_real_kernel q) (integrable_correction.const_mul q),
    integral_const_mul, drift]
  push_cast
  ring

/-- The restriction to the imaginary axis agrees with the characteristic exponent. -/
theorem exponent_imaginary (l : ℝ) : exponent (Complex.I * l) = charExponent l := by
  let z : ℂ := Complex.I * l
  have hcor : Integrable (fun y => z * ((Real.exp y - 1 - y : ℝ) : ℂ)) levyMeasure :=
    integrable_correction.ofReal.const_mul z
  have hident :
      (∫ y, (Complex.exp (z * y) - 1 + z * (1 - Complex.exp y)) ∂levyMeasure) =
        ∫ y, (kernel z y - z * ((Real.exp y - 1 - y : ℝ) : ℂ)) ∂levyMeasure := by
    congr 1
    funext y
    simp only [kernel, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp]
    ring
  unfold charExponent
  change exponent z = -(8 / 3) * z +
    (∫ y, (Complex.exp (z * y) - 1 + z * (1 - Complex.exp y)) ∂levyMeasure)
  rw [hident, integral_sub (integrable_kernel integrable_sq ae_norm_le z) hcor,
    integral_const_mul, integral_complex_ofReal, exponent, drift]
  push_cast
  ring

/-- The triplet in the closed-unit-interval convention. -/
noncomputable def triple : BGW.Probability.Levy.RealLevyTriple :=
  ⟨drift, 0, levyMeasure⟩

/-- The jump support and second moment give a valid triplet. -/
theorem valid_triple : BGW.Probability.Levy.IsValidRealLevyTriple triple := by
  have hz (x : ℝ) (hx : x ∉ Ioo (-1 : ℝ) 0) : levyMeasure {x} = 0 := by
    have h := ae_mem_levyMeasure.mono (fun y hy => show y ∉ ({x} : Set ℝ) by
      rintro rfl
      exact hx hy)
    simpa using ae_iff.mp h
  refine ⟨hz 0 (by simp), hz (-1) (by simp), hz 1 (by norm_num), ?_⟩
  apply integrable_sq.congr
  filter_upwards [ae_norm_le] with y hy
  have : y ^ 2 ≤ 1 := by
    simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hy 2
  exact (min_eq_right this).symm

/-- The triplet's characteristic exponent agrees with the prescribed one. -/
theorem levyExponent_triple (l : ℝ) :
    BGW.Probability.Levy.levyExponent triple l = exponent (Complex.I * l) := by
  unfold BGW.Probability.Levy.levyExponent triple exponent
  simp only [NNReal.coe_zero, Complex.ofReal_zero, zero_pow (by decide : 2 ≠ 0),
    mul_zero, zero_mul, neg_zero, zero_add]
  rw [show Complex.I * (drift : ℂ) * l = Complex.I * l * drift by ring]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_mem_levyMeasure] with y hy
  rw [indicator_of_mem
    (show y ∈ Icc (-1 : ℝ) 1 from ⟨hy.1.le, hy.2.le.trans zero_le_one⟩)]
  rfl

end PlanarMapsGrowthFragmentations.Xi
