/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.CompoundPoisson
public import BGW.Probability.SkorokhodRepresentation
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import PlanarMapsGrowthFragmentations.Limit.XiExponent
public import PlanarMapsGrowthFragmentations.Proofs.XiCharacteristicFunction

/-!
# Laplace transforms of the semigroup marginals

The finite cutoff laws are reflected, translated compound Poisson laws. Their Laplace
transforms identify their characteristic functions by analytic continuation. The second
exponential moment bound passes the Laplace transform through the resulting weak convergence.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open BGW.Probability BGW.Probability.Levy

namespace PlanarMapsGrowthFragmentations.Xi

private def cutoff (n : ℕ) : Set ℝ := {y | ((n : ℝ) + 1)⁻¹ < y ^ 2}

private theorem measurableSet_cutoff (n : ℕ) : MeasurableSet (cutoff n) :=
  measurableSet_lt measurable_const (by fun_prop)

private noncomputable def trunc (n : ℕ) : Measure ℝ := levyMeasure.restrict (cutoff n)

private instance (n : ℕ) : IsFiniteMeasure (trunc n) :=
  ⟨by
    rw [trunc, Measure.restrict_apply_univ]
    exact integrable_sq.measure_gt_lt_top (by positivity)⟩

private theorem ae_trunc (n : ℕ) : ∀ᵐ y ∂trunc n, y ∈ Ioo (-1 : ℝ) 0 :=
  ae_mem_levyMeasure.filter_mono ae_restrict_le

private theorem integrable_id_trunc (n : ℕ) : Integrable id (trunc n) :=
  (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_norm_le.filter_mono ae_restrict_le)

private noncomputable def truncExponent (n : ℕ) (z : ℂ) : ℂ :=
  z * drift + ∫ y, kernel z y ∂trunc n

private theorem tendsto_truncExponent (z : ℂ) :
    Tendsto (fun n => truncExponent n z) atTop (𝓝 (exponent z)) := by
  apply Tendsto.const_add
  have hk := integrable_kernel integrable_sq ae_norm_le z
  simp only [trunc, ← integral_indicator (measurableSet_cutoff _)]
  refine tendsto_integral_of_dominated_convergence (fun y => ‖kernel z y‖)
    (fun n => (hk.indicator (measurableSet_cutoff n)).aestronglyMeasurable) hk.norm ?_ ?_
  · intro n
    exact ae_of_all _ fun y => by
      rw [norm_indicator_eq_indicator_norm]
      exact indicator_le_self' (fun _ _ => norm_nonneg _) y
  · filter_upwards [ae_mem_levyMeasure] with y hy
    have hpos : 0 < y ^ 2 := sq_pos_of_ne_zero hy.2.ne
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
          (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))
    exact tendsto_const_nhds.congr' <| (hinv.eventually (eventually_lt_nhds hpos)).mono
      fun n hn => (indicator_of_mem (show y ∈ cutoff n from hn) _).symm

private noncomputable def reflectedIntensity (t : ℝ≥0) (n : ℕ) : FiniteMeasure ℝ :=
  ⟨(t • trunc n).map (fun y => -y), Measure.isFiniteMeasure_map _ _⟩

private theorem reflected_nonneg (t : ℝ≥0) (n : ℕ) :
    (reflectedIntensity t n : Measure ℝ) (Iio 0) = 0 := by
  change ((t • trunc n).map (fun y : ℝ => -y)) (Iio 0) = 0
  rw [Measure.map_apply (by fun_prop) measurableSet_Iio, Measure.smul_apply]
  suffices trunc n ((fun y : ℝ => -y) ⁻¹' Iio 0) = 0 by rw [this, smul_zero]
  have h := (ae_trunc n).mono (fun y hy => show y ∉ (fun x : ℝ => -x) ⁻¹' Iio 0 from
    fun h => (not_lt_of_ge (neg_nonneg.mpr hy.2.le)) h)
  have hh := ae_iff.mp h
  simp only [not_not] at hh
  exact hh

private noncomputable def shift (t : ℝ≥0) (n : ℕ) : ℝ :=
  (t : ℝ) * ((∫ y, y ∂trunc n) - drift)

private noncomputable def approx (t : ℝ≥0) (n : ℕ) : ProbabilityMeasure ℝ :=
  (compoundPoissonShift (reflectedIntensity t n) (shift t n)).map
    (fun y : ℝ => -y)

private theorem approx_moment (t : ℝ≥0) (n : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun y : ℝ => Real.exp (q * y)) (approx t n : Measure ℝ) ∧
    mgf id (approx t n : Measure ℝ) q = Real.exp ((t : ℝ) * (truncExponent n q).re) := by
  simp only [approx, ProbabilityMeasure.toMeasure_map]
  constructor
  · rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    change Integrable (fun y : ℝ => Real.exp (q * -y)) _
    simp only [mul_neg]
    exact integrable_exp_neg_mul_compoundPoissonShift _ (reflected_nonneg t n) _ hq
  · rw [mgf, integral_map (by fun_prop) (by fun_prop)]
    simp only [id_eq, mul_neg]
    rw [integral_exp_neg_mul_compoundPoissonShift _ (reflected_nonneg t n) _ hq]
    change Real.exp (-(q * shift t n) +
      (∫ y, (Real.exp (-(q * y)) - 1) ∂(t • trunc n).map (fun y : ℝ => -y))) = _
    rw [MeasureTheory.integral_map (by fun_prop) (by fun_prop), ← Measure.coe_nnreal_smul,
      integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]
    simp only [mul_neg, neg_neg]
    congr 1
    have hj : Integrable (fun y => Real.exp (q * y) - 1) (trunc n) := by
      refine ((integrable_const (1 : ℝ)).mono' (by fun_prop) ?_)
      filter_upwards [ae_trunc n] with y hy
      have hh := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hq hy.2.le)
      rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hh)]
      linarith [Real.exp_pos (q * y)]
    have hk (y : ℝ) : kernel q y = (↑(Real.exp (q * y) - 1 - q * y) : ℂ) := by
      simp [kernel]
    have hi : Integrable (fun y : ℝ => q * y) (trunc n) := (integrable_id_trunc n).const_mul q
    rw [truncExponent]
    simp_rw [hk]
    rw [integral_complex_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re,
      integral_sub hj hi, integral_const_mul, shift]
    ring

private theorem approx_charFun (t : ℝ≥0) (n : ℕ) (l : ℝ) :
    charFun (approx t n : Measure ℝ) l =
      Complex.exp ((t : ℝ) * truncExponent n (Complex.I * l)) := by
  have hd : Differentiable ℂ (fun z => Complex.exp ((t : ℝ) * truncExponent n z)) :=
    Complex.differentiable_exp.comp (((differentiable_id.mul_const (drift : ℂ)).add
      (differentiable_kernel_integral (π := trunc n) integrable_sq.restrict
        (ae_norm_le.filter_mono ae_restrict_le))).const_mul ((t : ℝ) : ℂ))
  have he := eqOn_complexMGF_of_nonneg (μ := (approx t n : Measure ℝ)) measurable_id
    (fun q hq => (approx_moment t n hq).1)
    ((hd.differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ _))
    hd.continuous.continuousOn
    (fun q hq => by
      rw [complexMGF_ofReal, (approx_moment t n hq.le).2]
      have hreal : (↑(truncExponent n q).re : ℂ) = truncExponent n q := by
        have hk (y : ℝ) : kernel q y = (↑(Real.exp (q * y) - 1 - q * y) : ℂ) := by
          simp [kernel]
        rw [truncExponent]
        simp_rw [hk]
        rw [integral_complex_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
      rw [Complex.ofReal_exp, Complex.ofReal_mul, hreal])
    (show (Complex.I * l).re ≥ 0 by simp [Complex.mul_re])
  rw [mul_comm Complex.I] at he ⊢
  rwa [complexMGF_id_mul_I] at he

private theorem uniformIntegrable_of_square {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ} (hm : ∀ n, Measurable (f n))
    (hf : ∀ n x, 0 ≤ f n x) (hi : ∀ n, Integrable (fun x => f n x ^ 2) μ)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ n, (∫ x, f n x ^ 2 ∂μ) ≤ B) :
    UniformIntegrable f 1 μ := by
  apply uniformIntegrable_of le_rfl ENNReal.one_ne_top (fun n => (hm n).aestronglyMeasurable)
  intro ε hε
  by_cases ht : ε = ∞
  · exact ⟨0, fun n => ht.symm ▸ le_top⟩
  have he : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' ht
  let c : ℝ := (B + 1) / ε.toReal
  have hc : 0 < c := div_pos (by linarith) he
  let C : ℝ≥0 := ⟨c, hc.le⟩
  refine ⟨C, fun n => ?_⟩
  have hs : {x | C ≤ ‖f n x‖₊} = {x | c ≤ ‖f n x‖} := rfl
  have hm' : Measurable ({x | C ≤ ‖f n x‖₊}.indicator (f n)) :=
    (hm n).indicator (hs.symm ▸ measurableSet_le measurable_const (hm n).norm)
  rw [eLpNorm_one_eq_lintegral_enorm hm'.aestronglyMeasurable]
  have hdom (x : Ω) :
      ‖{x | C ≤ ‖f n x‖₊}.indicator (f n) x‖ₑ ≤
        ENNReal.ofReal (c⁻¹ * f n x ^ 2) := by
    rw [Set.indicator_apply]
    split_ifs with hx
    · have hcx : c ≤ f n x := by
        change c ≤ ‖f n x‖ at hx
        simpa [Real.norm_eq_abs, abs_of_nonneg (hf n x)] using hx
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hf n x)]
      apply ENNReal.ofReal_le_ofReal
      rw [← div_eq_inv_mul, le_div_iff₀ hc]
      nlinarith [mul_nonneg (sub_nonneg.mpr hcx) (hf n x)]
    · simp
  refine (lintegral_mono hdom).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal ((hi n).const_mul c⁻¹)
    (ae_of_all _ fun _ => by positivity), integral_const_mul, ← ENNReal.ofReal_toReal ht]
  apply ENNReal.ofReal_le_ofReal
  rw [← div_eq_inv_mul, div_le_iff₀ hc, mul_comm, div_mul_cancel₀ _ he.ne']
  linarith [hb n]

/-- Every semigroup marginal for the given triplet has the prescribed Laplace transform. -/
theorem marginal_mgf {ν : ℝ≥0 → ProbabilityMeasure ℝ} (hν : HasLevyExponent triple ν)
    (t : ℝ≥0) {q : ℝ} (hq : 0 ≤ q) :
    mgf id (ν t : Measure ℝ) q = Real.exp ((t : ℝ) * Psi q) := by
  have hw : Tendsto (approx t) atTop (𝓝 (ν t)) := by
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
    intro l
    simp only [approx_charFun, hν t l, levyExponent_triple]
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_truncExponent (Complex.I * l)).const_mul _)
  obtain ⟨X, Y, hX, hY, hXP, hYQ, hXY⟩ := exists_tendsto_ae_of_tendsto hw
  let f (n : ℕ) (ω : unitInterval) := Real.exp (q * X n ω)
  let g (ω : unitInterval) := Real.exp (q * Y ω)
  have he (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
      (∫ ω, Real.exp (r * X n ω)) = Real.exp ((t : ℝ) * (truncExponent n r).re) := by
    have hrm : Measurable (fun x : ℝ => Real.exp (r * x)) := by fun_prop
    rw [← integral_map (hX n).aemeasurable hrm.aestronglyMeasurable, hXP n]
    exact (approx_moment t n hr).2
  have hei (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
      Integrable (fun ω => Real.exp (r * X n ω)) volume := by
    have hrm : Measurable (fun x : ℝ => Real.exp (r * x)) := by fun_prop
    change Integrable ((fun x : ℝ => Real.exp (r * x)) ∘ X n) volume
    rw [← integrable_map_measure hrm.aestronglyMeasurable (hX n).aemeasurable, hXP n]
    exact (approx_moment t n hr).1
  have hm (r : ℝ) : Tendsto (fun n => Real.exp ((t : ℝ) * (truncExponent n r).re))
      atTop (𝓝 (Real.exp ((t : ℝ) * Psi r))) := by
    have hh := Complex.continuous_re.continuousAt.tendsto.comp (tendsto_truncExponent r)
    rw [exponent_ofReal, Complex.ofReal_re] at hh
    exact Real.continuous_exp.continuousAt.tendsto.comp (hh.const_mul _)
  have hh (n : ℕ) (ω : unitInterval) : f n ω ^ 2 = Real.exp ((2 * q) * X n ω) := by
    dsimp only [f]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  obtain ⟨B, hB⟩ := (hm (2 * q)).bddAbove_range
  have hBp : 0 ≤ B := (Real.exp_pos _).le.trans (hB (mem_range_self 0))
  have hf : ∀ n, Measurable (f n) := fun n => by unfold f; fun_prop
  have hUI : UniformIntegrable f 1 volume := by
    refine uniformIntegrable_of_square hf (fun n ω => Real.exp_nonneg _) ?_ hBp ?_
    · intro n
      simp_rw [hh]
      exact hei (2 * q) (by positivity) n
    · intro n
      simp_rw [hh]
      rw [he (2 * q) (by positivity) n]
      exact hB (mem_range_self n)
  have hg : ∀ᵐ ω ∂(volume : Measure unitInterval),
      Tendsto (fun n => f n ω) atTop (𝓝 (g ω)) :=
    hXY.mono fun ω hω => Real.continuous_exp.continuousAt.tendsto.comp (hω.const_mul q)
  have hl := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    (fun n => (hf n).aestronglyMeasurable) (hUI.memLp_of_ae_tendsto hg) hUI.1 hg
  have hlimit := tendsto_integral_of_L1' g (Eventually.of_forall (hei q hq)) hl
  have hlim := (hm q).congr (fun n => (he q hq n).symm)
  have heq := tendsto_nhds_unique hlimit hlim
  have hqm : Measurable (fun x : ℝ => Real.exp (q * id x)) := by fun_prop
  rw [mgf, ← hYQ, integral_map hY.aemeasurable hqm.aestronglyMeasurable]
  exact heq

private theorem conv_singleton_le (R S : Measure ℝ) [SFinite S] (ε : ℝ≥0∞)
    (hS : ∀ a : ℝ, S {a} ≤ ε) (x : ℝ) :
    (R.conv S) {x} ≤ ε * R univ := by
  let A := (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' ({x} : Set ℝ)
  have hA : MeasurableSet A := (measurable_fst.add measurable_snd) (measurableSet_singleton x)
  rw [Measure.conv, Measure.map_apply (by fun_prop) (measurableSet_singleton x),
    Measure.prod_apply hA, ← lintegral_const]
  apply lintegral_mono
  intro a
  have ha : Prod.mk a ⁻¹' A = {x - a} := by
    ext b
    change a + b = x ↔ b = x - a
    constructor <;> intro h <;> linarith
  change S (Prod.mk a ⁻¹' A) ≤ ε
  rw [ha]
  exact hS _

private theorem reflectedIntensity_null (t : ℝ≥0) (n : ℕ) (x : ℝ) :
    (reflectedIntensity t n : Measure ℝ) {x} = 0 := by
  change ((t • trunc n).map (fun y : ℝ => -y)) {x} = 0
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton x)]
  have he : (fun y : ℝ => -y) ⁻¹' ({x} : Set ℝ) = {-x} := by
    ext y
    simp
  rw [he, Measure.smul_apply]
  have hn : trunc n ≤ levyMeasure := Measure.restrict_le_self
  have := levyMeasure_nullSingleton
  have hz : trunc n {-x} = 0 := nonpos_iff_eq_zero.mp ((hn _).trans_eq (measure_singleton _))
  rw [hz, smul_zero]

private theorem compoundPoisson_singleton_le (J : FiniteMeasure ℝ)
    (hJ : ∀ x : ℝ, (J : Measure ℝ) {x} = 0) (x : ℝ) :
    (compoundPoisson J : Measure ℝ) {x} ≤ ENNReal.ofReal (Real.exp (-(J.mass : ℝ))) := by
  rw [coe_compoundPoisson_eq_sum_convPow, Measure.sum_apply _ (measurableSet_singleton x),
    tsum_eq_single 0]
  · simp only [Measure.smul_apply, smul_eq_mul, Nat.factorial_zero, Nat.cast_one, div_one,
      convPow_zero]
    calc
      _ ≤ ENNReal.ofReal (Real.exp (-(J.mass : ℝ))) * (Measure.dirac 0 : Measure ℝ) univ :=
        by gcongr; exact subset_univ _
      _ = _ := by simp
  · intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [convPow_succ]
    have hz : ((convPow (J : Measure ℝ) k).conv (J : Measure ℝ)) {x} = 0 := by
      have hb := conv_singleton_le (convPow (J : Measure ℝ) k) J 0 (fun y => (hJ y).le) x
      exact nonpos_iff_eq_zero.mp (by simpa only [zero_mul] using hb)
    rw [Measure.smul_apply, hz, smul_zero]

private theorem approx_singleton_le (t : ℝ≥0) (n : ℕ) (x : ℝ) :
    (approx t n : Measure ℝ) {x} ≤
      ENNReal.ofReal (Real.exp (-((reflectedIntensity t n).mass : ℝ))) := by
  simp only [approx, ProbabilityMeasure.toMeasure_map, coe_compoundPoissonShift]
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_apply (by fun_prop)
    (measurableSet_singleton x)]
  have he : ((fun y : ℝ => -y) ∘ (fun y => y + shift t n)) ⁻¹' ({x} : Set ℝ) =
      {-x - shift t n} := by
    ext y
    change -(y + shift t n) = x ↔ y = -x - shift t n
    constructor <;> intro h <;> linarith
  rw [he]
  exact compoundPoisson_singleton_le _ (reflectedIntensity_null t n) _

private theorem tendsto_cutoff_mass (t : ℝ≥0) (ht : 0 < t) :
    Tendsto (fun n => ((reflectedIntensity t n).mass : ℝ)) atTop atTop := by
  have hmono : Monotone cutoff := by
    intro n m hnm y hy
    exact lt_of_le_of_lt (by
      change ((m : ℝ) + 1)⁻¹ ≤ ((n : ℝ) + 1)⁻¹
      exact inv_anti₀ (by positivity) (by gcongr)) hy
  have hc : levyMeasure (⋃ n, cutoff n) = ∞ := by
    rw [← levyMeasure_univ]
    apply measure_congr
    filter_upwards [ae_mem_levyMeasure] with y hy
    have hh : 0 < y ^ 2 := sq_pos_of_ne_zero hy.2.ne
    obtain ⟨n, hn⟩ := exists_nat_gt ((y ^ 2)⁻¹)
    have hlt : ((n : ℝ) + 1)⁻¹ < y ^ 2 := by
      rw [inv_lt_comm₀ (by positivity) hh]
      linarith
    apply propext
    simp only [Set.mem_univ, iff_true, Set.mem_iUnion]
    exact ⟨n, hlt⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := levyMeasure) hmono
  rw [hc] at hlim
  have he (n : ℕ) : ((reflectedIntensity t n).mass : ℝ) =
      ((t : ℝ≥0∞) * levyMeasure (cutoff n)).toReal := by
    rw [← ENNReal.coe_toReal, FiniteMeasure.ennreal_mass]
    change (((t • trunc n).map (fun y : ℝ => -y)) univ).toReal = _
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
    simp [trunc, Measure.smul_apply]
  apply tendsto_atTop.mpr
  intro r
  have hh : (t : ℝ≥0∞) ≠ 0 := by exact_mod_cast ht.ne'
  have hcont := ENNReal.continuous_const_mul (a := (t : ℝ≥0∞)) ENNReal.coe_ne_top
  have hlim' := hcont.continuousAt.tendsto.comp hlim
  have hev : ∀ᶠ n in atTop, ENNReal.ofReal r ≤ (t : ℝ≥0∞) * levyMeasure (cutoff n) := by
    have ht' : (t : ℝ≥0∞) * ∞ = ∞ := ENNReal.mul_top hh
    rw [ht'] at hlim'
    exact (hlim'.eventually (eventually_gt_nhds ENNReal.ofReal_lt_top)).mono
      (fun _ h => h.le)
  filter_upwards [hev] with n hn
  rw [he, ← ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (by simpa [trunc, Measure.restrict_apply_univ] using
      (measure_ne_top (trunc n) univ)))]
  exact hn

private noncomputable def residual (n : ℕ) : RealLevyTriple :=
  ⟨0, 0, levyMeasure.restrict (cutoff n)ᶜ⟩

private theorem valid_residual (n : ℕ) : IsValidRealLevyTriple (residual n) := by
  refine ⟨?_, ?_, ?_, valid_triple.2.2.2.restrict⟩
  · exact nonpos_iff_eq_zero.mp ((Measure.restrict_le_self : (residual n).Pi ≤ levyMeasure) _
      |>.trans_eq valid_triple.1)
  · exact nonpos_iff_eq_zero.mp ((Measure.restrict_le_self : (residual n).Pi ≤ levyMeasure) _
      |>.trans_eq valid_triple.2.1)
  · exact nonpos_iff_eq_zero.mp ((Measure.restrict_le_self : (residual n).Pi ≤ levyMeasure) _
      |>.trans_eq valid_triple.2.2.1)

private theorem exponent_split (n : ℕ) (l : ℝ) :
    exponent (Complex.I * l) =
      truncExponent n (Complex.I * l) + levyExponent (residual n) l := by
  have hk := integrable_kernel integrable_sq ae_norm_le (Complex.I * l)
  have hr : levyExponent (residual n) l = ∫ y in (cutoff n)ᶜ, kernel (Complex.I * l) y
      ∂levyMeasure := by
    unfold levyExponent residual
    simp only [NNReal.coe_zero, Complex.ofReal_zero, zero_pow (by decide : 2 ≠ 0),
      mul_zero, zero_mul, neg_zero, zero_add]
    apply integral_congr_ae
    filter_upwards [ae_mem_levyMeasure.filter_mono
      (ae_restrict_le (s := (cutoff n)ᶜ))] with y hy
    rw [indicator_of_mem
      (show y ∈ Icc (-1 : ℝ) 1 from ⟨hy.1.le, hy.2.le.trans zero_le_one⟩)]
    rfl
  rw [hr, exponent, truncExponent, trunc, add_assoc,
    ← integral_add_measure hk.restrict hk.restrict,
    Measure.restrict_add_restrict_compl (measurableSet_cutoff n)]

/-- The time marginals have no atoms at strictly positive times. -/
theorem marginal_singleton_eq_zero {ν : ℝ≥0 → ProbabilityMeasure ℝ}
    (hν : HasLevyExponent triple ν) (t : ℝ≥0) (ht : 0 < t) (x : ℝ) :
    (ν t : Measure ℝ) {x} = 0 := by
  have hbound (n : ℕ) : (ν t : Measure ℝ) {x} ≤
      ENNReal.ofReal (Real.exp (-((reflectedIntensity t n).mass : ℝ))) := by
    obtain ⟨ρ, -, hρ⟩ := exists_levy_convolution_semigroup (residual n) (valid_residual n)
    have hsplit : (ν t : Measure ℝ) =
        (ρ t : Measure ℝ).conv (approx t n : Measure ℝ) := by
      apply Measure.ext_of_charFun
      funext l
      rw [hν, levyExponent_triple, exponent_split n l, charFun_conv, hρ,
        approx_charFun, ← Complex.exp_add]
      congr 1
      ring
    rw [hsplit]
    simpa using conv_singleton_le (ρ t : Measure ℝ) (approx t n : Measure ℝ) _
      (approx_singleton_le t n) x
  have hl := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_cutoff_mass t ht)))
  rw [ENNReal.ofReal_zero] at hl
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto hl (Eventually.of_forall hbound))

/-- The one-time law of every driver has no atoms at strictly positive times. -/
theorem noAtoms_time {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ)
    (t : ℝ≥0) (ht : 0 < t) : NullSingletonClass (μ.map (fun ω => ξ ω t)) := by
  obtain ⟨ν, -, hν⟩ := exists_levy_convolution_semigroup triple valid_triple
  have he : μ.map (fun ω => ξ ω t) = (ν t : Measure ℝ) := by
    apply Measure.ext_of_charFun
    funext l
    rw [hν, levyExponent_triple, exponent_imaginary, charFun_apply_real,
      integral_map (hξ.measurable t).aemeasurable (by fun_prop)]
    convert characteristicFunction Ω μ ξ hξ t l using 2
    funext ω
    congr 1
    ring
  exact ⟨fun x => he.symm ▸ marginal_singleton_eq_zero hν t ht x⟩

end PlanarMapsGrowthFragmentations.Xi
