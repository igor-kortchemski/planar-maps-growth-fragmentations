/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.CellSupMoments

/-!
# Fifth moment of a cell lifetime

A negative Laplace exponent at `5γ` gives a finite fifth moment of the clock lifetime.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.CellLifetime

private theorem ofReal_exp_rpow (z p : ℝ) :
    (ENNReal.ofReal (Real.exp z)) ^ p = ENNReal.ofReal (Real.exp (p * z)) := by
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp]
  congr 1
  ring

private theorem holderConjugate_five : (5 / 4 : ℝ).HolderConjugate 5 :=
  Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩

/-- The fifth moment of the lifetime is finite whenever `Ψ(5γ) < 0`. -/
theorem lintegral_lifetime_five_lt_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ)
    {γ : ℝ} (hγ : 0 < γ) (hPsi : Psi (5 * γ) < 0) :
    (∫⁻ ω, (lifetime γ (ξ ω)) ^ 5 ∂μ) < ⊤ := by
  obtain ⟨Z, hZ, hv⟩ := Xi.exists_measurable_cadlag_version hξ.measurable hξ.cadlag
  let δ : ℝ := -Psi (5 * γ) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hδPsi : δ + Psi (5 * γ) < 0 := by dsimp only [δ]; linarith
  let A (s : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-δ * s / 5))
  let B (ω : Ω) (s : ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (Real.exp (δ * s / 5 + γ * (Z ω).1 s.toNNReal))
  have hB5 (ω : Ω) (s : ℝ) :
      (B ω s) ^ (5 : ℝ) = ENNReal.ofReal (Real.exp (δ * s + 5 * γ * (Z ω).1 s.toNNReal)) := by
    change (ENNReal.ofReal (Real.exp (δ * s / 5 +
      γ * (Z ω).1 s.toNNReal))) ^ (5 : ℝ) = _
    rw [ofReal_exp_rpow]
    congr 1
    ring
  have hB_meas : Measurable (Function.uncurry B) := by
    apply Measurable.ennreal_ofReal
    apply Measurable.exp
    apply Measurable.add
    · fun_prop
    apply Measurable.mul measurable_const
    exact BGW.Skorokhod.DLoc.measurable_eval₂.comp
      ((hZ.comp measurable_fst).prodMk (measurable_real_toNNReal.comp measurable_snd))
  have hB5_meas : Measurable (Function.uncurry fun ω s => (B ω s) ^ (5 : ℝ)) := by
    simp_rw [hB5]
    apply Measurable.ennreal_ofReal
    apply Measurable.exp
    apply Measurable.add
    · fun_prop
    apply Measurable.mul measurable_const
    exact BGW.Skorokhod.DLoc.measurable_eval₂.comp
      ((hZ.comp measurable_fst).prodMk (measurable_real_toNNReal.comp measurable_snd))
  have hmean (s : ℝ≥0) :
      (∫⁻ ω, ENNReal.ofReal (Real.exp (5 * γ * (Z ω).1 s)) ∂μ) =
        ENNReal.ofReal (Real.exp ((s : ℝ) * Psi (5 * γ))) := by
    have hmgf := hξ.laplace 0 s zero_le (5 * γ) (by positivity)
    change (∫ ω, Real.exp (5 * γ * (ξ ω s - ξ ω 0)) ∂μ) =
      Real.exp (((s : ℝ) - 0) * Psi (5 * γ)) at hmgf
    have hint : Integrable (fun ω => Real.exp (5 * γ * ξ ω s)) μ := by
      by_contra hn
      have heq : (∫ ω, Real.exp (5 * γ * (ξ ω s - ξ ω 0)) ∂μ) =
          ∫ ω, Real.exp (5 * γ * ξ ω s) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hξ.zero] with ω hω
        simp [hω]
      rw [heq, integral_undef hn] at hmgf
      exact Real.exp_ne_zero _ hmgf.symm
    calc
      _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (5 * γ * ξ ω s)) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hv] with ω hω
        rw [hω]
      _ = ENNReal.ofReal (∫ ω, Real.exp (5 * γ * ξ ω s) ∂μ) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun _ => Real.exp_nonneg _)]
      _ = ENNReal.ofReal (∫ ω, Real.exp (5 * γ * (ξ ω s - ξ ω 0)) ∂μ) := by
        congr 1
        apply integral_congr_ae
        filter_upwards [hξ.zero] with ω hω
        simp [hω]
      _ = _ := by simpa using congrArg ENNReal.ofReal hmgf
  have hweighted (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      (∫⁻ ω, (B ω s) ^ (5 : ℝ) ∂μ) =
        ENNReal.ofReal (Real.exp ((δ + Psi (5 * γ)) * s)) := by
    simp_rw [hB5]
    calc
      _ = ENNReal.ofReal (Real.exp (δ * s)) *
          ∫⁻ ω, ENNReal.ofReal (Real.exp (5 * γ * (Z ω).1 s.toNNReal)) ∂μ := by
        simp_rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = _ := by
        rw [hmean, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        congr 1
        simpa [Real.coe_toNNReal s hs.le] using (show δ * s + s * Psi (5 * γ) =
          (δ + Psi (5 * γ)) * s by ring)
  have hAint : (∫⁻ s in Ioi (0 : ℝ), (A s) ^ (5 / 4 : ℝ) ∂volume) ≠ ⊤ := by
    have heq : ∀ s ∈ Ioi (0 : ℝ), (A s) ^ (5 / 4 : ℝ) =
        ENNReal.ofReal (Real.exp ((-δ / 4) * s)) := by
      intro s _
      change (ENNReal.ofReal (Real.exp (-δ * s / 5))) ^ (5 / 4 : ℝ) = _
      rw [ofReal_exp_rpow]
      congr 1
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioi heq,
      ← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_exp_mul_Ioi (by linarith : -δ / 4 < 0) 0)
        (ae_of_all _ fun _ => Real.exp_nonneg _)]
    exact ENNReal.ofReal_ne_top
  have hBint : (∫⁻ ω, ∫⁻ s in Ioi (0 : ℝ), (B ω s) ^ (5 : ℝ) ∂volume ∂μ) ≠ ⊤ := by
    rw [lintegral_lintegral_swap hB5_meas.aemeasurable]
    have heq : ∀ s ∈ Ioi (0 : ℝ),
        (∫⁻ ω, (B ω s) ^ (5 : ℝ) ∂μ) =
          ENNReal.ofReal (Real.exp ((δ + Psi (5 * γ)) * s)) := hweighted
    rw [setLIntegral_congr_fun measurableSet_Ioi heq,
      ← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_exp_mul_Ioi hδPsi 0)
        (ae_of_all _ fun _ => Real.exp_nonneg _)]
    exact ENNReal.ofReal_ne_top
  have hpoint (ω : Ω) :
      (lifetime γ (Z ω).1) ^ 5 ≤
        ((∫⁻ s in Ioi (0 : ℝ), (A s) ^ (5 / 4 : ℝ)) ^ 4) *
          ∫⁻ s in Ioi (0 : ℝ), (B ω s) ^ (5 : ℝ) ∂volume := by
    have hprod : A * (B ω) = (fun s => ENNReal.ofReal
        (Real.exp (γ * (Z ω).1 s.toNNReal))) := by
      funext s
      change ENNReal.ofReal (Real.exp (-δ * s / 5)) *
        ENNReal.ofReal (Real.exp (δ * s / 5 + γ * (Z ω).1 s.toNNReal)) = _
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 1
      ring
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq
      (volume.restrict (Ioi (0 : ℝ))) holderConjugate_five (f := A) (g := B ω)
      (show AEMeasurable A (volume.restrict (Ioi (0 : ℝ))) from
        (Measurable.ennreal_ofReal (Measurable.exp (by fun_prop))).aemeasurable)
      (show AEMeasurable (B ω) (volume.restrict (Ioi (0 : ℝ))) from
        (hB_meas.comp ((measurable_const (a := ω)).prodMk measurable_id)).aemeasurable)
    rw [hprod] at hholder
    rw [← ENNReal.rpow_natCast (lifetime γ (Z ω).1) 5]
    calc
      _ ≤ (((∫⁻ s in Ioi (0 : ℝ), (A s) ^ (5 / 4 : ℝ)) ^ (1 / (5 / 4 : ℝ))) *
          (∫⁻ s in Ioi (0 : ℝ), (B ω s) ^ (5 : ℝ)) ^ (1 / (5 : ℝ))) ^ (5 : ℝ) :=
        ENNReal.rpow_le_rpow hholder (by norm_num)
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 5),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        norm_num
  have hl : (fun ω => (lifetime γ (ξ ω)) ^ 5) =ᵐ[μ]
      (fun ω => (lifetime γ (Z ω).1) ^ 5) := by
    filter_upwards [hv] with ω hω
    rw [hω]
  have hA4 : ((∫⁻ s in Ioi (0 : ℝ), (A s) ^ (5 / 4 : ℝ) ∂volume) ^ 4) ≠ ⊤ := by
    rw [← ENNReal.rpow_natCast]
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hAint
  calc
    _ = ∫⁻ ω, (lifetime γ (Z ω).1) ^ 5 ∂μ := lintegral_congr_ae hl
    _ ≤ ∫⁻ ω, ((∫⁻ s in Ioi (0 : ℝ), (A s) ^ (5 / 4 : ℝ)) ^ 4) *
        ∫⁻ s in Ioi (0 : ℝ), (B ω s) ^ (5 : ℝ) ∂volume ∂μ := lintegral_mono hpoint
    _ = ((∫⁻ s in Ioi (0 : ℝ), (A s) ^ (5 / 4 : ℝ)) ^ 4) *
        ∫⁻ ω, ∫⁻ s in Ioi (0 : ℝ), (B ω s) ^ (5 : ℝ) ∂volume ∂μ :=
      lintegral_const_mul' _ _ hA4
    _ < ⊤ := ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hA4) (lt_top_iff_ne_top.mpr hBint)

/-- In particular, the lifetime at index one half has a finite fifth moment. -/
theorem lintegral_lifetime_one_half_five_lt_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ) :
    (∫⁻ ω, (lifetime (1 / 2) (ξ ω)) ^ 5 ∂μ) < ⊤ := by
  apply lintegral_lifetime_five_lt_top hξ (by norm_num)
  convert CellSup.psi_five_halves_neg using 1; norm_num

end PlanarMapsGrowthFragmentations.CellLifetime
