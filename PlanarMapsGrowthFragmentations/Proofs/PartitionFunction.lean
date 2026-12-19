/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import PlanarMapsGrowthFragmentations.Counting.BGWTransport
public import PlanarMapsGrowthFragmentations.Statements.Discrete

/-!
# The critical partition function

The generating-function coefficient argument follows Percolation Looptrees’ `QExplicit`.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal Nat

namespace PlanarMapsGrowthFragmentations
namespace PartitionFunction

noncomputable section
open BGW.RandomMaps


private theorem radius_eq : (criticalExposureRadius : ℝ) = criticalWeight := by
  rw [coe_criticalExposureRadius, criticalWeight]
  congr 1
  calc
    Real.sqrt 432 = Real.sqrt (12 ^ 2 * 3) := by norm_num
    _ = Real.sqrt (12 ^ 2) * Real.sqrt 3 := Real.sqrt_mul (by positivity) _
    _ = 12 * Real.sqrt 3 := by rw [Real.sqrt_sq (by norm_num)]

private theorem term_eq (p n : ℕ) :
    (((simpleBoundaryTriangulationCount n p : ℝ≥0∞) *
        (criticalExposureRadius : ℝ≥0∞) ^ n).toReal) =
    criticalWeight ^ n * ((triangulations n p).ncard : ℝ) := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, ENNReal.toReal_natCast,
    radius_eq, Enumeration.ncard_triangulations, mul_comm]

/-- At the critical weight the volume series converges at every perimeter. -/
theorem summable_critical (p : ℕ) :
    Summable fun n => criticalWeight ^ n * ((triangulations n p).ncard : ℝ) := by
  simp_rw [← term_eq p]
  apply ENNReal.summable_toReal
  rw [← criticalFillingPartition_eq_tsum_count]
  exact criticalFillingPartition_ne_top p

/-- The project partition function agrees with BGW's finite critical partition function. -/
theorem Z_eq_critical (p : ℕ) : Z p = (criticalFillingPartition p).toReal := by
  rw [criticalFillingPartition_eq_tsum_count, ENNReal.tsum_toReal_eq]
  · simp only [term_eq, Z]
  · exact fun n => ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top (by simp))

private def q (p : ℕ) : ℝ := (criticalFillingPartition p).toReal * (1 / 12 : ℝ) ^ p

private theorem q_nonneg (p : ℕ) : 0 ≤ q p := by
  unfold q
  positivity

private theorem q_eq_Z (p : ℕ) : q p = (1 / 12 : ℝ) ^ p * Z p := by
  rw [Z_eq_critical, q, mul_comm]

private lemma hasSum_q (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    HasSum (fun k : ℕ => q k * z ^ k)
      (z / 24 + ((1 - z) ^ (3 / 2 : ℝ) - 1) / (24 * Real.sqrt 3)) := by
  have h := hasSum_criticalFillingPartition_mul_pow (y := z / 12)
    (by positivity) (by linarith)
  convert h using 1
  · ext k
    rw [q]
    simp only [div_pow, one_pow]
    ring
  · ring_nf

private def qSum (z : ℝ) : ℝ := ∑' k : ℕ, q k * z ^ k

private def qClosed (z : ℝ) : ℝ :=
  z / 24 + ((1 - z) ^ (3 / 2 : ℝ) - 1) / (24 * Real.sqrt 3)

private def qFormalSeries : FormalMultilinearSeries ℝ ℝ ℝ := .ofScalars ℝ q

private lemma summable_q_mul_pow {z : ℝ} (hz : |z| ≤ 1) : Summable (fun k : ℕ => q k * z ^ k) := by
  have h := (hasSum_q |z| (abs_nonneg z) hz).summable
  apply h.of_norm_bounded
  intro k
  simp [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg (q_nonneg k)]

private lemma qSum_hasSum {z : ℝ} (hz : z ∈ Metric.eball 0 (1 : ℝ≥0∞)) :
    HasSum (fun k : ℕ => q k * z ^ k) (qSum z) := by
  rw [Metric.mem_eball, edist_dist, dist_zero_right] at hz
  have habs : |z| < 1 := ENNReal.ofReal_lt_one.mp (by simpa [Real.norm_eq_abs] using hz)
  exact (summable_q_mul_pow habs.le).hasSum

private lemma qPowerSeries : HasFPowerSeriesOnBall qSum qFormalSeries 0 1 := by
  have hsumR : Summable (fun n : ℕ => ‖qFormalSeries n‖ * (1 : ℝ) ^ n) := by
    simpa [qFormalSeries, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs,
      abs_of_nonneg (q_nonneg _)] using (hasSum_q 1 (by norm_num) (by norm_num)).summable
  refine ⟨qFormalSeries.le_radius_of_summable_norm hsumR, zero_lt_one, ?_⟩
  intro z hz
  simpa [qSum, qFormalSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul, mul_comm] using qSum_hasSum hz

private lemma qClosed_analytic : AnalyticOnNhd ℝ qClosed (Metric.eball 0 (1 : ℝ≥0∞)) := by
  let u : ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ (-1)
  have hbase : HasFPowerSeriesOnBall (fun x : ℝ => (1 + x) ^ (3 / 2 : ℝ))
      (binomialSeries ℝ (3 / 2 : ℝ)) (u 0) 1 := by
    simpa [u] using Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (3 / 2 : ℝ))
  have hcomp := hbase.compContinuousLinearMap (u := u)
  have hu : ‖u‖ₑ = 1 := by simp [u, enorm_eq_nnnorm]
  have hcompR := hcomp.mono (zero_lt_one : (0 : ℝ≥0∞) < 1) (by simp [hu])
  have hpow : AnalyticOnNhd ℝ (fun z : ℝ => (1 - z) ^ (3 / 2 : ℝ))
      (Metric.eball 0 (1 : ℝ≥0∞)) := by
    intro z hz
    simpa [u, Function.comp_def, sub_eq_add_neg] using hcompR.analyticAt_of_mem hz
  intro z hz
  exact analyticAt_id.div_const.add (((hpow z hz).sub analyticAt_const).div_const)

private lemma qSum_eq_closed {z : ℝ} (hz : z ∈ Metric.eball 0 (1 : ℝ≥0∞)) : qSum z = qClosed z := by
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℝ), qSum z = qClosed z := by
    have hev : ∀ᶠ z in 𝓝[>] (0 : ℝ), qSum z = qClosed z := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with z hz'
      have hz : |z| < 1 := by simpa [abs_of_pos hz'.1] using hz'.2
      apply (qSum_hasSum (by
        rw [Metric.mem_eball, edist_dist, dist_zero_right,
          ENNReal.ofReal_lt_one]
        simpa [Real.norm_eq_abs] using hz)).unique
      simpa [qClosed] using hasSum_q z hz'.1.le hz'.2.le
    exact hev.frequently.filter_mono (nhdsGT_le_nhdsNE 0)
  exact qPowerSeries.analyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    qClosed_analytic Metric.isPreconnected_eball (z₀ := 0) (by simp) hfreq hz

private def qExplicitSeries : FormalMultilinearSeries ℝ ℝ ℝ :=
  (1 / 24 : ℝ) • (ContinuousLinearMap.id ℝ ℝ).fpowerSeries 0 +
    (1 / (24 * Real.sqrt 3) : ℝ) •
      ((binomialSeries ℝ (3 / 2 : ℝ)).compContinuousLinearMap
          (-ContinuousLinearMap.id ℝ ℝ) - constFormalMultilinearSeries ℝ ℝ 1)

private lemma qClosed_hasExplicitSeries :
    HasFPowerSeriesAt qClosed qExplicitSeries 0 := by
  have hbase : HasFPowerSeriesOnBall (fun x : ℝ => (1 + x) ^ (3 / 2 : ℝ))
      (binomialSeries ℝ (3 / 2 : ℝ)) ((-ContinuousLinearMap.id ℝ ℝ) 0) 1 := by
    simpa using Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (3 / 2 : ℝ))
  have hcomp := hbase.compContinuousLinearMap
    (u := -ContinuousLinearMap.id ℝ ℝ)
  let u : ℝ →L[ℝ] ℝ := -ContinuousLinearMap.id ℝ ℝ
  have hu : ‖u‖ₑ = 1 := by simp [u, enorm_eq_nnnorm]
  have hr : (1 : ℝ≥0∞) ≤ 1 / ‖u‖ₑ := by rw [hu]; simp
  have hcompR := hcomp.mono zero_lt_one hr
  have hbin : HasFPowerSeriesAt (fun z : ℝ => (1 - z) ^ (3 / 2 : ℝ))
      ((binomialSeries ℝ (3 / 2 : ℝ)).compContinuousLinearMap
        (-ContinuousLinearMap.id ℝ ℝ)) 0 := by
    simpa [Function.comp_def, sub_eq_add_neg] using hcompR.hasFPowerSeriesAt
  have hlin := (ContinuousLinearMap.id ℝ ℝ).hasFPowerSeriesAt 0
  have h := hlin.const_smul (c := (1 / 24 : ℝ)) |>.add
    ((hbin.sub (hasFPowerSeriesAt_const (c := (1 : ℝ)))).const_smul
      (c := (1 / (24 * Real.sqrt 3) : ℝ)))
  simp only [qExplicitSeries]
  convert h using 1
  ext z
  simp [qClosed]
  ring

private lemma q_explicitCoeff (k : ℕ) :
    q k = qExplicitSeries.coeff k := by
  have heq : qFormalSeries = qExplicitSeries :=
    qPowerSeries.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
      qClosed_hasExplicitSeries (by
        filter_upwards [Metric.eball_mem_nhds 0 (zero_lt_one : (0 : ℝ≥0∞) < 1)] with z hz
        exact qSum_eq_closed hz)
  have h := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ => p.coeff k) heq
  simpa [qFormalSeries] using h

private lemma ofScalars_apply_one (c : ℕ → ℝ) (k : ℕ) :
    (FormalMultilinearSeries.ofScalars ℝ c k) 1 = c k := by
  change (FormalMultilinearSeries.ofScalars ℝ c).coeff k = c k
  exact FormalMultilinearSeries.coeff_ofScalars

private lemma q_eq_binomial (k : ℕ) (hk : 2 ≤ k) :
    q k = ((-1 : ℝ) ^ k * Ring.choose (3 / 2 : ℝ) k) / (24 * Real.sqrt 3) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  rw [q_explicitCoeff]
  simp only [qExplicitSeries, binomialSeries, FormalMultilinearSeries.ofScalars_comp_neg_id,
    FormalMultilinearSeries.add_apply, FormalMultilinearSeries.smul_apply,
    FormalMultilinearSeries.sub_apply, add_apply, sub_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.fpowerSeries_apply_add_two, zero_apply,
    constFormalMultilinearSeries_apply_of_nonzero (by omega : n + 2 ≠ 0),
    FormalMultilinearSeries.coeff, ofScalars_apply_one]
  ring

private lemma choose_three_halves_succ (k : ℕ) :
    Ring.choose (3 / 2 : ℝ) (k + 1) * (k + 1 : ℝ) =
      Ring.choose (3 / 2 : ℝ) k * (3 / 2 - k : ℝ) := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose (3 / 2 : ℝ) (k + 1)
  have hk := Ring.descPochhammer_eq_factorial_smul_choose (3 / 2 : ℝ) k
  rw [descPochhammer_succ_right, Polynomial.smeval_mul, hk, Nat.factorial_succ] at h
  simpa [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast,
    nsmul_eq_mul, Nat.cast_succ, Nat.factorial_ne_zero,
    mul_comm, mul_left_comm, mul_assoc] using h.symm

private lemma gamma_neg_three_halves_ne : Real.Gamma (-(3 / 2) : ℝ) ≠ 0 := by
  apply Real.Gamma_ne_zero
  intro n h
  have hn := neg_injective h
  have heq : (2 * n : ℕ) = 3 := by
    exact_mod_cast (show (2 * (n : ℝ) = 3) by linarith)
  omega

private lemma Ring_choose_three_halves (k : ℕ) :
    Ring.choose (3 / 2 : ℝ) k =
      (-1 : ℝ) ^ k * (Real.Gamma ((k : ℝ) - 3 / 2) /
        (Real.Gamma (-(3 / 2)) * (k.factorial : ℝ))) := by
  induction k with
  | zero => simp [gamma_neg_three_halves_ne]
  | succ k ih =>
      have hk : (k : ℝ) - 3 / 2 ≠ 0 := by
        intro hk
        have heq : (2 * k : ℕ) = 3 := by
          exact_mod_cast (show (2 * (k : ℝ) = 3) by linarith)
        omega
      have hg := Real.Gamma_add_one hk
      have hg' : Real.Gamma (((k + 1 : ℕ) : ℝ) - 3 / 2) =
          ((k : ℝ) - 3 / 2) * Real.Gamma ((k : ℝ) - 3 / 2) := by
        rw [show (((k + 1 : ℕ) : ℝ) - 3 / 2) = ((k : ℝ) - 3 / 2) + 1 by push_cast; ring]
        exact hg
      have hstep := choose_three_halves_succ k
      calc
        Ring.choose (3 / 2 : ℝ) (k + 1) =
            Ring.choose (3 / 2 : ℝ) k * (3 / 2 - k : ℝ) / (k + 1 : ℝ) := by
          apply (eq_div_iff (by positivity : (k + 1 : ℝ) ≠ 0)).mpr
          exact hstep
        _ = _ := by
          rw [hg', ih, pow_succ, Nat.factorial_succ]
          push_cast
          field_simp [gamma_neg_three_halves_ne]
          ring

private theorem q_one : q 1 = (2 - Real.sqrt 3) / 48 := by
  rw [q_explicitCoeff]
  simp only [qExplicitSeries, FormalMultilinearSeries.coeff,
    FormalMultilinearSeries.add_apply, FormalMultilinearSeries.smul_apply,
    FormalMultilinearSeries.sub_apply, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.fpowerSeries_apply_one, continuousMultilinearCurryFin1_symm_apply,
    ContinuousLinearMap.coe_id', id_eq, binomialSeries,
    FormalMultilinearSeries.ofScalars_comp_neg_id, Ring.choose_one_right,
    ofScalars_apply_one, constFormalMultilinearSeries_apply_of_nonzero (by omega : 1 ≠ 0),
    zero_apply, Pi.one_apply, ContinuousLinearMap.coe_id', smul_eq_mul]
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  field_simp
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

private theorem q_eq_gamma (k : ℕ) (hk : 2 ≤ k) :
    q k = Real.Gamma ((k : ℝ) - 3 / 2) /
      (Real.Gamma (-(3 / 2)) * (k.factorial : ℝ) * (24 * Real.sqrt 3)) := by
  rw [q_eq_binomial k hk, Ring_choose_three_halves]
  have hs : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨k, rfl⟩
  rw [← mul_assoc, hs, one_mul]
  ring

private theorem gamma_doubleFactorial (n : ℕ) :
    Real.Gamma ((n : ℝ) + 1 / 2) =
      (3 / 4 : ℝ) * (2 * n - 1)‼ / 2 ^ n * Real.Gamma (-(3 / 2)) := by
  have hbase : Real.Gamma (1 / 2) = (3 / 4 : ℝ) * Real.Gamma (-(3 / 2)) := by
    have h₁ := Real.Gamma_add_one (s := -(3 / 2 : ℝ)) (by norm_num)
    have h₂ := Real.Gamma_add_one (s := -(1 / 2 : ℝ)) (by norm_num)
    rw [show -(3 / 2 : ℝ) + 1 = -(1 / 2) by ring] at h₁
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by ring, h₁] at h₂
    exact h₂.trans (by ring)
  cases n with
  | zero => simpa using hbase
  | succ n =>
    induction n with
    | zero =>
      have h := Real.Gamma_add_one (s := (1 / 2 : ℝ)) (by norm_num)
      norm_num [Nat.doubleFactorial] at h ⊢
      rw [h, hbase]
      ring
    | succ n ih =>
      have ha : (↑(n + 1 + 1) : ℝ) + 1 / 2 = ((↑(n + 1) : ℝ) + 1 / 2) + 1 := by
        push_cast
        ring
      rw [ha,
        Real.Gamma_add_one (by positivity), ih,
        show 2 * (n + 1 + 1) - 1 = (2 * (n + 1) - 1) + 2 by omega,
        Nat.doubleFactorial_add_two, pow_succ]
      have hcast : ((2 * (n + 1) - 1 + 2 : ℕ) : ℝ) = 2 * n + 3 := by
        rw [show 2 * (n + 1) - 1 + 2 = 2 * n + 3 by omega]
        push_cast
        ring
      push_cast only [Nat.cast_mul]
      rw [hcast]
      push_cast
      ring

/-- The monogon partition and the double-factorial formula for larger perimeters. -/
theorem main : PartitionFunction := by
  refine ⟨fun p _ => summable_critical p, ?_, ?_⟩
  · have h := q_one
    rw [q_eq_Z] at h
    norm_num at h ⊢
    linarith
  · intro p hp
    obtain ⟨n, rfl⟩ : ∃ n, p = n + 2 := ⟨p - 2, by omega⟩
    have h := q_eq_gamma (n + 2) (by omega)
    rw [q_eq_Z, show ((n + 2 : ℕ) : ℝ) - 3 / 2 = n + 1 / 2 by push_cast; ring,
      gamma_doubleFactorial] at h
    have hg := gamma_neg_three_halves_ne
    have hs : Real.sqrt (3 : ℝ) ≠ 0 := by positivity
    have hf : ((n + 2).factorial : ℝ) ≠ 0 := by positivity
    have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [show 2 * (n + 2) - 5 = 2 * n - 1 by omega]
    apply (mul_left_cancel₀ (show (1 / 12 : ℝ) ^ (n + 2) ≠ 0 by positivity))
    rw [h]
    conv_rhs =>
      rw [← mul_div_assoc, ← mul_assoc, ← mul_pow,
        show (1 / 12 : ℝ) * 6 = 1 / 2 by norm_num, div_pow, one_pow, pow_add]
    field_simp
    ring

end

end PartitionFunction
end PlanarMapsGrowthFragmentations
