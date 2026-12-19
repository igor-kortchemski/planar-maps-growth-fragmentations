/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import PlanarMapsGrowthFragmentations.Limit.JumpsSupport
public import PlanarMapsGrowthFragmentations.Limit.JumpsMeasureExt

/-!
# Compensation for time-position-mark tests
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction ZeroAtInfty
open BGW.Skorokhod BGW.Probability

namespace PlanarMapsGrowthFragmentations.Xi

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → ℝ≥0 → ℝ}

private theorem sigmaFinite_levyMeasure : SigmaFinite levyMeasure := by
  obtain ⟨S, hS, hzero, hfinite⟩ := integrable_sq.aefinStronglyMeasurable.exists_set_sigmaFinite
  have hSae : ∀ᵐ z ∂levyMeasure, z ∈ S := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hS.compl] at hzero
    filter_upwards [hzero, ae_mem_levyMeasure] with z hz hz'
    by_contra hn
    exact (sq_pos_of_ne_zero hz'.2.ne).ne' (hz hn)
  rwa [Measure.restrict_eq_self_of_ae_mem hSae] at hfinite

private theorem integrable_mark_test {g : ℝ → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (hgz : g =ᶠ[𝓝 0] 0) : Integrable g levyMeasure := by
  let G : C₀(ℝ, ℝ) := ⟨⟨g, hg⟩, hgc.is_zero_at_infty⟩
  obtain ⟨ε, hε, hsmall⟩ := Metric.eventually_nhds_iff.mp hgz
  refine (integrable_sq.const_mul (‖G.toBCF‖ / ε ^ 2)).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  by_cases hz : |z| < ε
  · have hh : g z = 0 := hsmall (by simpa [Real.dist_eq] using hz)
    rw [hh, norm_zero]
    positivity
  · have hεz : ε ^ 2 ≤ z ^ 2 := by
      rw [← sq_abs z]
      exact pow_le_pow_left₀ hε.le (le_of_not_gt hz) 2
    exact (G.toBCF.norm_coe_le_norm z).trans (by
      have hh := mul_le_mul_of_nonneg_left hεz
        (div_nonneg (norm_nonneg G.toBCF) (sq_nonneg ε))
      rwa [div_mul_cancel₀ _ (pow_ne_zero _ hε.ne')] at hh)

private abbrev Mark := (ℝ≥0 × ℝ) × ℝ

private noncomputable def windowMeasure (T : ℝ≥0) (f : DLoc) : Measure Mark :=
  Measure.sum fun s : {s : ℝ≥0 | s ∈ Ioc 0 T ∧ signedJump f.1 s ≠ 0} =>
    Measure.dirac ((s.1, Function.leftLim f.1 s.1), signedJump f.1 s.1)

private theorem measurable_windowMeasure (T : ℝ≥0) : Measurable (windowMeasure T) := by
  have hl := BGW.StableTrees.measurable_leftLim_of_cadlag DLoc.measurable_eval₂ fun f => f.2
  have hj : Measurable (fun p : DLoc × ℝ≥0 => signedJump p.1.1 p.2) :=
    DLoc.measurable_eval₂.sub hl
  apply BGW.StableTrees.measurable_sum_dirac_at_jumps
    (P := fun p => p.2 ∈ Ioc 0 T ∧ signedJump p.1.1 p.2 ≠ 0)
    (F := fun p => ((p.2, Function.leftLim p.1.1 p.2), signedJump p.1.1 p.2))
  · exact (measurable_snd measurableSet_Ioc).inter (measurableSet_eq_fun hj measurable_const).compl
  · exact (measurable_snd.prodMk hl).prodMk hj
  · exact fun _ _ hs => ⟨hs.1.1, sub_ne_zero.mp hs.2⟩

private theorem lintegral_windowMeasure (T : ℝ≥0) (f : DLoc) {H : Mark → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ p, H p ∂windowMeasure T f =
      ∑' s : {s : ℝ≥0 | s ∈ Ioc 0 T ∧ signedJump f.1 s ≠ 0},
        H ((s.1, Function.leftLim f.1 s.1), signedJump f.1 s.1) := by
  rw [windowMeasure, lintegral_sum_measure]
  exact tsum_congr fun _ => lintegral_dirac' _ hH

private theorem lintegral_windowMeasure_of_zero (T : ℝ≥0) (f : DLoc)
    {H : Mark → ℝ≥0∞} (hH : Measurable H) (hHz : ∀ p : ℝ≥0 × ℝ, H (p, 0) = 0) :
    ∫⁻ p, H p ∂windowMeasure T f =
      ∑' s : Ioc 0 T, H ((s.1, Function.leftLim f.1 s.1), signedJump f.1 s.1) := by
  rw [lintegral_windowMeasure T f hH]
  let S : Set (Ioc 0 T) := {s | signedJump f.1 s.1 ≠ 0}
  let e : {s : ℝ≥0 | s ∈ Ioc 0 T ∧ signedJump f.1 s ≠ 0} ≃ S :=
    { toFun := fun s => ⟨⟨s.1, s.2.1⟩, s.2.2⟩
      invFun := fun s => ⟨s.1.1, s.1.2, s.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← e.symm.tsum_eq]
  change (∑' s : S, H ((s.1.1, Function.leftLim f.1 s.1.1), signedJump f.1 s.1.1)) = _
  rw [tsum_subtype S (fun s : Ioc 0 T =>
    H ((s.1, Function.leftLim f.1 s.1), signedJump f.1 s.1))]
  apply tsum_congr
  intro s
  by_cases hs : s ∈ S
  · exact indicator_of_mem hs _
  · have hz : signedJump f.1 s.1 = 0 := not_not.mp hs
    rw [indicator_of_notMem hs, hz, hHz]

private noncomputable def markCutoff (n : ℕ) : ContDiffBump (-1 / 2 : ℝ) := by
  let r : ℝ := 1 / 2 - 1 / ((n : ℝ) + 3)
  have hr : r < 1 / 2 := by dsimp [r]; linarith [show 0 < (1 : ℝ) / (n + 3) by positivity]
  refine ⟨r, (r + 1 / 2) / 2, ?_, by linarith⟩
  have hn : (3 : ℝ) ≤ n + 3 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  dsimp [r]
  rw [sub_pos, div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

private theorem markCutoff_zero (n : ℕ) : (markCutoff n : ℝ → ℝ) =ᶠ[𝓝 0] 0 := by
  have h : (0 : ℝ) ∉ Metric.closedBall (-1 / 2) (markCutoff n).rOut := by
    rw [Metric.mem_closedBall, Real.dist_eq]
    change ¬ |(0 : ℝ) - -1 / 2| ≤ (1 / 2 - 1 / ((n : ℝ) + 3) + 1 / 2) / 2
    have hp : 0 < ((n : ℝ) + 3)⁻¹ := by positivity
    norm_num
    linarith
  filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds h] with z hz
  exact (markCutoff n).zero_of_le_dist (not_le.mp (fun h => hz (Metric.mem_closedBall.mpr h))).le

private theorem eventually_markCutoff_one {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 0) :
    ∀ᶠ n in atTop, markCutoff n z = 1 := by
  have hd : dist z (-1 / 2 : ℝ) < 1 / 2 := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.1, hz.2]
  have hr : Tendsto (fun n => (markCutoff n).rIn) atTop (𝓝 (1 / 2)) := by
    change Tendsto (fun n : ℕ => 1 / 2 - 1 / ((n : ℝ) + 3)) atTop (𝓝 (1 / 2))
    have hh := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 2)
    simpa [Nat.cast_add, add_assoc, show (2 + 1 : ℝ) = 3 by norm_num] using
      (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hh
  exact (hr.eventually_const_lt hd).mono fun n hn =>
    (markCutoff n).one_of_mem_closedBall (Metric.mem_closedBall.mpr hn.le)

private theorem eq_of_markCutoffs {M N : Measure Mark}
    (hM : ∀ᵐ p ∂M, p.2 ∈ Ioo (-1 : ℝ) 0) (hN : ∀ᵐ p ∂N, p.2 ∈ Ioo (-1 : ℝ) 0)
    (he : ∀ n, M.withDensity (fun p => ENNReal.ofReal (markCutoff n p.2)) =
      N.withDensity (fun p => ENNReal.ofReal (markCutoff n p.2))) : M = N := by
  apply M.ext_of_lintegral N
  intro H hH
  let G (n : ℕ) (p : Mark) := ENNReal.ofReal (markCutoff n p.2) * H p
  have hG (n : ℕ) : Measurable (G n) :=
    (((markCutoff n).continuous.measurable.comp measurable_snd).ennreal_ofReal).mul hH
  have hle (n : ℕ) (p : Mark) : G n p ≤ H p := by
    calc
      G n p ≤ 1 * H p := mul_le_mul' (ENNReal.ofReal_le_one.mpr (markCutoff n).le_one) le_rfl
      _ = _ := one_mul _
  have heq (n : ℕ) : (∫⁻ p, G n p ∂M) = ∫⁻ p, G n p ∂N := by
    have hm : Measurable (fun p : Mark => ENNReal.ofReal (markCutoff n p.2)) :=
      ((markCutoff n).continuous.measurable.comp measurable_snd).ennreal_ofReal
    change (∫⁻ p, ((fun p : Mark => ENNReal.ofReal (markCutoff n p.2)) * H) p ∂M) = _
    rw [← lintegral_withDensity_eq_lintegral_mul _ hm hH]
    change _ = ∫⁻ p, ((fun p : Mark => ENNReal.ofReal (markCutoff n p.2)) * H) p ∂N
    rw [← lintegral_withDensity_eq_lintegral_mul _ hm hH, he n]
  have hlim (p : Mark) (hp : p.2 ∈ Ioo (-1 : ℝ) 0) :
      liminf (fun n => G n p) atTop = H p := by
    have h : (fun n => G n p) =ᶠ[atTop] fun _ => H p :=
      (eventually_markCutoff_one hp).mono fun n hn => by simp [G, hn]
    rw [liminf_congr h, liminf_const]
  apply le_antisymm
  · rw [lintegral_congr_ae (hM.mono fun p hp => (hlim p hp).symm)]
    refine (lintegral_liminf_le hG).trans ?_
    simp_rw [heq]
    exact liminf_le_liminf (Eventually.of_forall fun n => lintegral_mono (hle n)) |>.trans_eq
      (liminf_const _)
  · rw [lintegral_congr_ae (hN.mono fun p hp => (hlim p hp).symm)]
    refine (lintegral_liminf_le hG).trans ?_
    simp_rw [← heq]
    exact liminf_le_liminf (Eventually.of_forall fun n => lintegral_mono (hle n)) |>.trans_eq
      (liminf_const _)

private theorem ae_mark_support (hξ : IsXi ξ μ) :
    ∀ᵐ ω ∂μ, ∀ s, signedJump (ξ ω) s ≠ 0 → signedJump (ξ ω) s ∈ Ioo (-1 : ℝ) 0 := by
  filter_upwards [ae_drop_nonneg_and_lt_one hξ] with ω hw s hs
  have he : signedJump (ξ ω) s = -drop (ξ ω) s := by unfold signedJump drop; ring
  rw [he] at hs ⊢
  exact ⟨by linarith [(hw s).2], lt_of_le_of_ne (neg_nonpos.mpr (hw s).1) hs⟩

private theorem compensation_window_aux (hξ : IsXi ξ μ) {T : ℝ≥0} (hT : 0 < T)
    (Z : Ω → DLoc) (hZ : Measurable Z) (hZv : (fun ω => (Z ω).1) =ᵐ[μ] ξ)
    {H : Mark → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ ω, ∫⁻ p, H p ∂windowMeasure T (Z ω) ∂μ) =
      ∫⁻ s in Ioc 0 T, ∫⁻ ω, ∫⁻ z, H ((s, ξ ω s), z) ∂levyMeasure ∂μ ∂lebNN := by
  let := isProbabilityMeasure hξ
  let := sigmaFinite_levyMeasure
  let m := lebNN.restrict (Ioc 0 T)
  let eval (p : ℝ≥0 × Ω) := (p.1, (Z p.2).1 p.1)
  have heval : Measurable eval := measurable_fst.prodMk
    (DLoc.measurable_eval₂.comp ((hZ.comp measurable_snd).prodMk measurable_fst))
  let R := (m.prod μ).map eval
  let N := R.prod levyMeasure
  let M := μ.bind (fun ω => windowMeasure T (Z ω))
  have hM : Measurable (fun ω => windowMeasure T (Z ω)) :=
    (measurable_windowMeasure T).comp hZ
  have hML {J : Mark → ℝ≥0∞} (hJ : Measurable J) :
      ∫⁻ p, J p ∂M = ∫⁻ ω, ∫⁻ p, J p ∂windowMeasure T (Z ω) ∂μ :=
    Measure.lintegral_bind hM.aemeasurable hJ.aemeasurable
  have hNL {J : Mark → ℝ≥0∞} (hJ : Measurable J) :
      ∫⁻ p, J p ∂N =
        ∫⁻ s, ∫⁻ ω, ∫⁻ z, J ((s, ξ ω s), z) ∂levyMeasure ∂μ ∂m := by
    have hJ' : Measurable (fun q : ℝ≥0 × ℝ => ∫⁻ z, J (q, z) ∂levyMeasure) :=
      hJ.lintegral_prod_right'
    rw [show N = R.prod levyMeasure from rfl, lintegral_prod _ hJ.aemeasurable,
      show R = (m.prod μ).map eval from rfl, lintegral_map hJ' heval]
    rw [lintegral_prod (fun p : ℝ≥0 × Ω => ∫⁻ z, J (eval p, z) ∂levyMeasure)
      (hJ'.comp heval).aemeasurable]
    apply lintegral_congr
    intro s
    exact lintegral_congr_ae (hZv.mono fun ω hw => by simp [eval, show (Z ω).1 = ξ ω from hw])
  have hsuppM : ∀ᵐ p ∂M, p.2 ∈ Ioo (-1 : ℝ) 0 := by
    rw [ae_iff]
    have hm : MeasurableSet {p : Mark | p.2 ∉ Ioo (-1 : ℝ) 0} :=
      (measurable_snd measurableSet_Ioo).compl
    rw [Measure.bind_apply hm hM.aemeasurable]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hZv, ae_mark_support hξ] with ω hv hs
    rw [windowMeasure, Measure.sum_apply _ hm]
    change _ = (0 : ℝ≥0∞)
    rw [ENNReal.tsum_eq_zero]
    intro s
    rw [Measure.dirac_apply' _ hm]
    apply indicator_of_notMem
    change ¬ (signedJump (Z ω).1 s.1 ∉ Ioo (-1 : ℝ) 0)
    have hj : signedJump (Z ω).1 s.1 = signedJump (ξ ω) s.1 :=
      congrFun (congrArg signedJump hv) s.1
    have hne : signedJump (ξ ω) s.1 ≠ 0 := hj ▸ s.2.2
    exact not_not.mpr (hj.symm ▸ hs s.1 hne)
  have hsuppN : ∀ᵐ p ∂N, p.2 ∈ Ioo (-1 : ℝ) 0 :=
    (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioo)).mpr
      (ae_of_all _ fun _ => ae_mem_levyMeasure)
  have htest (F : ℝ≥0 × ℝ →ᵇ ℝ≥0) (g : ℝ → ℝ)
      (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hgc : HasCompactSupport g)
      (hgz : g =ᶠ[𝓝 0] 0) (hgn : ∀ z, 0 ≤ g z) :
      (∫⁻ p : Mark, (F p.1 : ℝ≥0∞) * ENNReal.ofReal (g p.2) ∂M) =
        ∫⁻ p : Mark, (F p.1 : ℝ≥0∞) * ENNReal.ofReal (g p.2) ∂N := by
    let J (p : Mark) := (F p.1 : ℝ≥0∞) * ENNReal.ofReal (g p.2)
    have hJ : Measurable J := (F.continuous.measurable.comp measurable_fst).coe_nnreal_ennreal.mul
      (hg.continuous.measurable.comp measurable_snd).ennreal_ofReal
    have hJz (p : ℝ≥0 × ℝ) : J (p, 0) = 0 := by
      have hz : g 0 = 0 := hgz.self_of_nhds
      simp [J, hz]
    let FR := F.comp ((↑) : ℝ≥0 → ℝ) NNReal.isometry_coe.lipschitzWith
    let G : C₀(ℝ, ℝ) := ⟨⟨g, hg.continuous⟩, hgc.is_zero_at_infty⟩
    have hcoin (p : ℝ≥0 × ℝ) (z : ℝ) :
        J (p, z) = ENNReal.ofReal (FR p * G z) := by
      change (F p : ℝ≥0∞) * ENNReal.ofReal (g z) = ENNReal.ofReal ((F p : ℝ) * g z)
      calc
        _ = ENNReal.ofReal ((F p : ℝ≥0) : ℝ) * ENNReal.ofReal (g z) := by
          rw [ENNReal.ofReal_coe_nnreal]
        _ = _ := (ENNReal.ofReal_mul (p := ((F p : ℝ≥0) : ℝ)) (q := g z) (F p).2).symm
    have hleft : (∫⁻ p, J p ∂M) =
        ENNReal.ofReal ((∫ s, ∫ ω, FR (s, ξ ω s) ∂μ ∂m) * ∫ z, g z ∂levyMeasure) := by
      rw [hML hJ]
      simp_rw [lintegral_windowMeasure_of_zero T _ hJ hJz, hcoin]
      refine (lintegral_congr_ae (hZv.mono fun ω hw => ?_)).trans
        (lintegral_jumpWeighted hξ hT FR G (fun q => (F q).2) hgn hg hgc hgz)
      change (Z ω).1 = ξ ω at hw
      rw [hw]
    rw [hleft, hNL hJ]
    have hme (s : ℝ≥0) : Measurable (fun ω => FR (s, ξ ω s)) :=
      FR.continuous.measurable.comp (measurable_const.prodMk (hξ.measurable s))
    have hie (s : ℝ≥0) : Integrable (fun ω => FR (s, ξ ω s)) μ :=
      (integrable_const ‖FR‖).mono' (hme s).aestronglyMeasurable
        (ae_of_all _ fun ω => FR.norm_coe_le_norm _)
    have htime : IsFiniteMeasure m := by
      refine ⟨?_⟩
      change lebNN.restrict (Ioc 0 T) univ < ∞
      rw [Measure.restrict_apply_univ, lebNN_Ioc]
      exact ENNReal.coe_lt_top
    have hq : Integrable (fun s => ∫ ω, FR (s, ξ ω s) ∂μ) m := by
      refine (integrable_const ‖FR‖).mono' ?_ (ae_of_all _ fun s => ?_)
      · exact (continuous_integral_value hξ FR).aestronglyMeasurable
      · simpa using norm_integral_le_of_norm_le_const (μ := μ)
          (ae_of_all _ fun ω => FR.norm_coe_le_norm (s, ξ ω s))
    have hqn : 0 ≤ᵐ[m] (fun s => ∫ ω, FR (s, ξ ω s) ∂μ) :=
      ae_of_all _ fun _ => integral_nonneg fun ω => (F (_, ξ ω _)).2
    rw [ENNReal.ofReal_mul (integral_nonneg_of_ae hqn),
      ofReal_integral_eq_lintegral_ofReal hq hqn, ofReal_integral_eq_lintegral_ofReal
        (integrable_mark_test hg.continuous hgc hgz) (ae_of_all _ hgn)]
    have hfac (s : ℝ≥0) :
        (∫⁻ ω, ∫⁻ z, J ((s, ξ ω s), z) ∂levyMeasure ∂μ) =
          ENNReal.ofReal (∫ ω, FR (s, ξ ω s) ∂μ) * ∫⁻ z, ENNReal.ofReal (g z) ∂levyMeasure := by
      simp_rw [J, lintegral_const_mul _ (hg.continuous.measurable.ennreal_ofReal)]
      have hm : Measurable (fun ω => (F (s, ξ ω s) : ℝ≥0∞)) :=
        (F.continuous.measurable.comp
          (measurable_const.prodMk (hξ.measurable s))).coe_nnreal_ennreal
      rw [lintegral_mul_const _ hm, ofReal_integral_eq_lintegral_ofReal (hie s)
        (ae_of_all _ fun ω => (F (s, ξ ω s)).2)]
      simp [FR]
    simp_rw [hfac]
    rw [lintegral_mul_const _ ((continuous_integral_value hξ FR).measurable.ennreal_ofReal)]
  have he : M = N := by
    apply eq_of_markCutoffs hsuppM hsuppN
    intro n
    apply withDensity_eq_of_smooth_product_tests (markCutoff n).contDiff
      (markCutoff n).hasCompactSupport (markCutoff_zero n) (markCutoff n).nonneg'
    · have h := htest 1 (markCutoff n) (markCutoff n).contDiff
        (markCutoff n).hasCompactSupport (markCutoff_zero n) (markCutoff n).nonneg'
      have h' : (∫⁻ p : Mark, ENNReal.ofReal (markCutoff n p.2) ∂M) =
          ∫⁻ p : Mark, ENNReal.ofReal (markCutoff n p.2) ∂N := by simpa using h
      rw [h']
      rw [hNL (J := fun p => ENNReal.ofReal (markCutoff n p.2))
        (((markCutoff n).continuous.measurable.comp measurable_snd).ennreal_ofReal)]
      have hm : IsFiniteMeasure m := ⟨by
        change lebNN.restrict (Ioc 0 T) univ < ∞
        rw [Measure.restrict_apply_univ, lebNN_Ioc]
        exact ENNReal.coe_lt_top⟩
      simp only [lintegral_const, measure_univ, mul_one]
      apply ENNReal.mul_ne_top _ (measure_ne_top _ _)
      rw [← ofReal_integral_eq_lintegral_ofReal
        (integrable_mark_test (markCutoff n).continuous (markCutoff n).hasCompactSupport
          (markCutoff_zero n)) (ae_of_all _ (markCutoff n).nonneg')]
      exact ENNReal.ofReal_ne_top
    · exact htest
  rw [← hML hH, he, hNL hH]

private theorem lintegral_windowMeasure_eq_restrict (T : ℝ≥0) (f : DLoc)
    {H : ℝ≥0 × ℝ × ℝ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ p, H (p.1.1, p.1.2, p.2) ∂windowMeasure T f) =
      ∫⁻ p in {p : ℝ≥0 × ℝ × ℝ | p.1 ≤ T}, H p ∂jumpMeasure f := by
  let J : Set (ℝ≥0 × ℝ × ℝ) := {p | p.1 ≤ T}
  have hJ : MeasurableSet J := measurableSet_le measurable_fst measurable_const
  have hh : Measurable (fun p : Mark => H (p.1.1, p.1.2, p.2)) :=
    hH.comp (MeasurableEquiv.prodAssoc : Mark ≃ᵐ (ℝ≥0 × ℝ × ℝ)).measurable
  rw [← lintegral_indicator hJ, lintegral_jumpMeasure _ (hH.indicator hJ),
    lintegral_windowMeasure T f hh]
  let S : Set (jumpTimes f.1) := {s | s.1 ≤ T}
  let e : {s : ℝ≥0 | s ∈ Ioc 0 T ∧ signedJump f.1 s ≠ 0} ≃ S :=
    { toFun := fun s => ⟨⟨s.1, s.2.1.1, s.2.2⟩, s.2.1.2⟩
      invFun := fun s => ⟨s.1.1, ⟨s.1.2.1, s.2⟩, s.1.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← e.symm.tsum_eq]
  change (∑' s : S, H (s.1.1, Function.leftLim f.1 s.1.1, signedJump f.1 s.1.1)) = _
  rw [tsum_subtype S (fun s : jumpTimes f.1 =>
    H (s.1, Function.leftLim f.1 s.1, signedJump f.1 s.1))]
  rfl

/-- Compensation formula for every nonnegative measurable test of jump time, left value
and signed jump. The jump sum is integrated via its almost everywhere measurable version. -/
theorem compensation (hξ : IsXi ξ μ) {H : ℝ≥0 × ℝ × ℝ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ ω, ∑' s : jumpTimes (ξ ω),
        H (s.1, Function.leftLim (ξ ω) s.1, signedJump (ξ ω) s.1) ∂μ) =
      ∫⁻ s in Ioi (0 : ℝ≥0), ∫⁻ ω, ∫⁻ z, H (s, ξ ω s, z) ∂levyMeasure ∂μ ∂lebNN := by
  obtain ⟨Z, hZ, hv⟩ := exists_measurable_cadlag_version hξ.measurable hξ.cadlag
  have hleft : (∫⁻ ω, ∑' s : jumpTimes (ξ ω),
      H (s.1, Function.leftLim (ξ ω) s.1, signedJump (ξ ω) s.1) ∂μ) =
      ∫⁻ ω, ∫⁻ p, H p ∂jumpMeasure (Z ω) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hv] with ω hw
    rw [lintegral_jumpMeasure _ hH]
    exact congrArg (fun f : ℝ≥0 → ℝ => ∑' s : jumpTimes f,
      H (s.1, Function.leftLim f s.1, signedJump f s.1)) hw.symm
  let T (n : ℕ) : ℝ≥0 := n + 1
  let I (n : ℕ) : Set ℝ≥0 := Ioc 0 (T n)
  let A (n : ℕ) : Set (ℝ≥0 × ℝ × ℝ) := {p | p.1 ≤ T n}
  have hT : Monotone T := by intro n m hnm; dsimp [T]; gcongr
  have hI : Monotone I := fun _ _ hnm => Ioc_subset_Ioc_right (hT hnm)
  have hA : Monotone A := fun _ _ hnm _ hp => hp.trans (hT hnm)
  have hIu : (⋃ n, I n) = Ioi 0 := by
    refine (iUnion_subset fun _ => Ioc_subset_Ioi_self).antisymm ?_
    intro s hs
    obtain ⟨n, hn⟩ := exists_nat_ge s
    exact mem_iUnion.mpr ⟨n, hs, hn.trans le_self_add⟩
  have hAu : (⋃ n, A n) = univ := by
    apply eq_univ_of_forall
    intro p
    obtain ⟨n, hn⟩ := exists_nat_ge p.1
    exact mem_iUnion.mpr ⟨n, hn.trans le_self_add⟩
  have hme (n : ℕ) : Measurable (fun ω => ∫⁻ p in A n, H p ∂jumpMeasure (Z ω)) := by
    have hm : MeasurableSet (A n) := measurableSet_le measurable_fst measurable_const
    simp_rw [← lintegral_indicator hm]
    exact (Measure.measurable_lintegral (hH.indicator hm)).comp (measurable_jumpMeasure.comp hZ)
  rw [hleft]
  have hl (ω : Ω) : (∫⁻ p, H p ∂jumpMeasure (Z ω)) =
      ⨆ n, ∫⁻ p in A n, H p ∂jumpMeasure (Z ω) := by
    calc
      (∫⁻ p, H p ∂jumpMeasure (Z ω)) = ∫⁻ p in ⋃ n, A n, H p ∂jumpMeasure (Z ω) := by
        rw [hAu, Measure.restrict_univ]
      _ = _ := setLIntegral_iUnion_of_directed H hA.directed_le
  simp_rw [hl]
  rw [lintegral_iSup hme (fun _ _ hnm _ => lintegral_mono_set (hA hnm))]
  rw [← hIu, setLIntegral_iUnion_of_directed _ hI.directed_le]
  congr 1
  funext n
  change (∫⁻ ω, ∫⁻ p in {p : ℝ≥0 × ℝ × ℝ | p.1 ≤ T n}, H p ∂jumpMeasure (Z ω) ∂μ) = _
  simp_rw [← lintegral_windowMeasure_eq_restrict (T n) _ hH]
  exact compensation_window_aux hξ (by dsimp [T]; positivity) Z hZ hv
    (H := fun p => H (p.1.1, p.1.2, p.2))
    (hH.comp (MeasurableEquiv.prodAssoc : Mark ≃ᵐ (ℝ≥0 × ℝ × ℝ)).measurable)

/-- The expected sum of the (q)-th powers of the daughter masses, for exponents
with negative Laplace exponent. -/
theorem lintegral_daughterMass_rpow (hξ : IsXi ξ μ) {q : ℝ} (hq : 3 / 2 < q)
    (hPsi : Psi q < 0) :
    (∫⁻ ω, ∑' s : jumpTimes (ξ ω), ENNReal.ofReal
      ((Real.exp (Function.leftLim (ξ ω) s.1) *
        (1 - Real.exp (signedJump (ξ ω) s.1))) ^ q) ∂μ) =
      (∫⁻ x, ENNReal.ofReal ((1 - x) ^ q) ∂nu) / ENNReal.ofReal (-Psi q) := by
  let := isProbabilityMeasure hξ
  let d (z : ℝ) := ENNReal.ofReal ((1 - Real.exp z) ^ q)
  let H (p : ℝ≥0 × ℝ × ℝ) := ENNReal.ofReal (Real.exp (q * p.2.1)) * d p.2.2
  have hd : Measurable d := by dsimp [d]; fun_prop
  have hH : Measurable H := by unfold H; fun_prop
  -- On the support of the jumps the daughter mass is nonnegative.
  have hnorm' (s : ℝ≥0) (x z : ℝ) (hz : z ≤ 0) : H (s, x, z) =
      ENNReal.ofReal ((Real.exp x * (1 - Real.exp z)) ^ q) := by
    change ENNReal.ofReal (Real.exp (q * x)) * d z = _
    have hb : 0 ≤ 1 - Real.exp z := sub_nonneg.mpr (Real.exp_le_one_iff.mpr hz)
    rw [Real.mul_rpow (Real.exp_nonneg _) hb, ← Real.exp_mul, mul_comm x q,
      ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hleft : (∫⁻ ω, ∑' s : jumpTimes (ξ ω), ENNReal.ofReal
      ((Real.exp (Function.leftLim (ξ ω) s.1) *
        (1 - Real.exp (signedJump (ξ ω) s.1))) ^ q) ∂μ) =
      ∫⁻ ω, ∑' s : jumpTimes (ξ ω),
        H (s.1, Function.leftLim (ξ ω) s.1, signedJump (ξ ω) s.1) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [ae_signedJump_mem hξ] with ω hw
    exact tsum_congr fun s => (hnorm' s.1 _ _ (hw s.1).2).symm
  rw [hleft, compensation hξ hH]
  have hmark : (∫⁻ z, d z ∂levyMeasure) = ∫⁻ x, ENNReal.ofReal ((1 - x) ^ q) ∂nu := by
    rw [levyMeasure, lintegral_map hd Real.measurable_log]
    apply lintegral_congr_ae
    filter_upwards [ae_mem_nu] with x hx
    have hx0 : 0 < x := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hx.1
    simp [d, Real.exp_log hx0]
  have hmgf (s : ℝ≥0) : mgf (fun ω => ξ ω s) μ q = Real.exp ((s : ℝ) * Psi q) := by
    have he := hξ.laplace 0 s zero_le q (by linarith)
    rw [NNReal.coe_zero, sub_zero] at he
    change (∫ ω, Real.exp (q * (ξ ω s - ξ ω 0)) ∂μ) = _ at he
    change (∫ ω, Real.exp (q * ξ ω s) ∂μ) = _
    rw [← he]
    exact integral_congr_ae (hξ.zero.mono fun ω hw => by simp [hw])
  have hexp (s : ℝ≥0) : Integrable (fun ω => Real.exp (q * ξ ω s)) μ := by
    by_contra hn
    exact (Real.exp_ne_zero _) ((hmgf s).symm.trans (mgf_undef hn))
  have hmean (s : ℝ≥0) :
      ∫⁻ ω, ENNReal.ofReal (Real.exp (q * ξ ω s)) ∂μ =
        ENNReal.ofReal (Real.exp ((s : ℝ) * Psi q)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hexp s)
      (ae_of_all _ fun _ => Real.exp_nonneg _)]
    exact congrArg ENNReal.ofReal (hmgf s)
  have heval (s : ℝ≥0) : Measurable (fun ω => ENNReal.ofReal (Real.exp (q * ξ ω s))) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul (hξ.measurable s))).ennreal_ofReal
  simp_rw [H, lintegral_const_mul _ hd, lintegral_mul_const _ (heval _), hmean]
  rw [lintegral_mul_const _ (by fun_prop), hmark]
  have htime : (∫⁻ s in Ioi (0 : ℝ≥0), ENNReal.ofReal (Real.exp ((s : ℝ) * Psi q)) ∂lebNN) =
      (ENNReal.ofReal (-Psi q))⁻¹ := by
    change (∫⁻ s : Ici (0 : ℝ) in {x | 0 < (x : ℝ)},
      ENNReal.ofReal (Real.exp ((s : ℝ) * Psi q)) ∂volume.comap Subtype.val) = _
    rw [setLIntegral_subtype (s := Ici (0 : ℝ)) measurableSet_Ici {x | 0 < (x : ℝ)}
      (fun s : ℝ => ENNReal.ofReal (Real.exp (s * Psi q)))]
    have hi : ((↑) : Ici (0 : ℝ) → ℝ) '' {x | 0 < (x : ℝ)} = Ioi 0 := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x, hx.le⟩, hx, rfl⟩
    rw [hi]
    simp_rw [mul_comm _ (Psi q)]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi hPsi 0)
      (ae_of_all _ fun _ => Real.exp_nonneg _), integral_exp_mul_Ioi hPsi 0]
    simp only [mul_zero, Real.exp_zero, neg_div, one_div]
    rw [← inv_neg, ENNReal.ofReal_inv_of_pos (neg_pos.mpr hPsi)]
  rw [htime, div_eq_mul_inv, mul_comm]

/-- Almost surely no daughter mass equals a specified deterministic value. -/
theorem ae_daughterMass_ne_const (hξ : IsXi ξ μ) (a : ℝ) :
    ∀ᵐ ω ∂μ, ∀ s : jumpTimes (ξ ω),
      Real.exp (Function.leftLim (ξ ω) s.1) *
        (1 - Real.exp (signedJump (ξ ω) s.1)) ≠ a := by
  let : NullSingletonClass levyMeasure := levyMeasure_nullSingleton
  let B (p : ℝ≥0 × ℝ × ℝ) : Prop := Real.exp p.2.1 * (1 - Real.exp p.2.2) = a
  let H (p : ℝ≥0 × ℝ × ℝ) : ℝ≥0∞ := {p | B p}.indicator 1 p
  have hm : MeasurableSet {p | B p} := measurableSet_eq_fun
    (by fun_prop) measurable_const
  have hH : Measurable H := measurable_one.indicator hm
  have hzero (s : ℝ≥0) (x : ℝ) : ∫⁻ z, H (s, x, z) ∂levyMeasure = 0 := by
    let S : Set ℝ := {z | B (s, x, z)}
    have hS : MeasurableSet S := (measurable_const.prodMk
      (measurable_const.prodMk measurable_id)) hm
    have hu : S.Subsingleton := by
      intro z hz z' hz'
      have h : Real.exp x * (1 - Real.exp z) = Real.exp x * (1 - Real.exp z') :=
        hz.trans hz'.symm
      have hh := mul_left_cancel₀ (Real.exp_ne_zero x) h
      exact Real.exp_injective (by linarith)
    change ∫⁻ z, S.indicator 1 z ∂levyMeasure = 0
    rw [lintegral_indicator_one hS]
    by_cases h : S.Nonempty
    · obtain ⟨z, hz⟩ := h
      exact measure_mono_null (fun y hy => hu hy hz) (measure_singleton z)
    · rw [not_nonempty_iff_eq_empty.mp h, measure_empty]
  have h := compensation hξ hH
  simp only [hzero, lintegral_zero] at h
  have hz := (lintegral_eq_zero_iff' (aemeasurable_jumpSum hξ hH)).mp h
  filter_upwards [hz] with ω hw s hs
  have hterm := ENNReal.le_tsum (f := fun s : jumpTimes (ξ ω) =>
    H (s.1, Function.leftLim (ξ ω) s.1, signedJump (ξ ω) s.1)) s
  change (∑' s : jumpTimes (ξ ω), H (s.1, Function.leftLim (ξ ω) s.1,
    signedJump (ξ ω) s.1)) = 0 at hw
  rw [hw, show H (s.1, Function.leftLim (ξ ω) s.1, signedJump (ξ ω) s.1) = 1 from
    indicator_of_mem (show (_, _, _) ∈ {p | B p} from hs) _] at hterm
  exact one_ne_zero (nonpos_iff_eq_zero.mp hterm)

private theorem ae_jump_in_initial_window (hξ : IsXi ξ μ) {T : ℝ≥0} (hT : 0 < T) :
    ∀ᵐ ω ∂μ, ∃ s ∈ Ioc 0 T, signedJump (ξ ω) s ≠ 0 := by
  let := isProbabilityMeasure hξ
  let U : Set Ω := {ω | ∀ s ∈ Ioc 0 T, signedJump (ξ ω) s = 0}
  let d (k : ℕ) (z : ℝ) := 1 - Real.exp (-markCutoff k z)
  have hc (k : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (d k) :=
    contDiff_const.sub (Real.contDiff_exp.comp (markCutoff k).contDiff.neg)
  have hdz (k : ℕ) : d k =ᶠ[𝓝 0] 0 := by
    filter_upwards [markCutoff_zero k] with z hz
    have hh : markCutoff k z = 0 := hz
    simp [d, hh]
  have hdc (k : ℕ) : HasCompactSupport (d k) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (markCutoff k).hasCompactSupport.isCompact
    intro x hx
    apply subset_tsupport
    intro h
    exact hx (by simp [d, show markCutoff k x = 0 from h])
  have hdpos (k : ℕ) (z : ℝ) : 0 ≤ d k z :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (markCutoff k).nonneg))
  let C (k : ℕ) := ∫ z, d k z ∂levyMeasure
  have hC (r : ℝ) : ∃ k, r < C k := by
    by_contra! h
    have hi (k : ℕ) : ∫⁻ z, ENNReal.ofReal (d k z) ∂levyMeasure = ENNReal.ofReal (C k) :=
      (ofReal_integral_eq_lintegral_ofReal
        (integrable_mark_test (hc k).continuous (hdc k) (hdz k)) (ae_of_all _ (hdpos k))).symm
    have hh := lintegral_liminf_le (μ := levyMeasure) (u := atTop)
      (fun k => (hc k).continuous.measurable.ennreal_ofReal)
    have hlim : ∀ᵐ z ∂levyMeasure, liminf (fun k => ENNReal.ofReal (d k z)) atTop =
        ENNReal.ofReal (1 - Real.exp (-1)) := by
      filter_upwards [ae_mem_levyMeasure] with z hz
      have he : (fun k => ENNReal.ofReal (d k z)) =ᶠ[atTop]
          fun _ => ENNReal.ofReal (1 - Real.exp (-1)) :=
        (eventually_markCutoff_one hz).mono fun k hk => by simp [d, hk]
      rw [liminf_congr he, liminf_const]
    have hpos : 0 < 1 - Real.exp (-1) := sub_pos.mpr
      (Real.exp_lt_one_iff.mpr (by norm_num))
    have hne := ENNReal.ofReal_ne_zero_iff.mpr hpos
    rw [lintegral_congr_ae hlim, lintegral_const, levyMeasure_univ,
      ENNReal.mul_top hne, top_le_iff] at hh
    simp_rw [hi] at hh
    have hbound := liminf_le_liminf (f := atTop)
      (Eventually.of_forall fun k => ENNReal.ofReal_le_ofReal (h k))
    rw [hh, liminf_const] at hbound
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hbound)
  have hU (k : ℕ) : μ U ≤ ENNReal.ofReal (Real.exp (-(T : ℝ) * C k)) := by
    let b := markCutoff k
    let L (ω : Ω) := ∑' s : Ioc 0 T, b (signedJump (ξ ω) s.1)
    let X (n : ℕ) (i : Fin (n + 1)) (ω : Ω) :=
      ξ ω (pointGridTime T (n + 1) (i.val + 1)) - ξ ω (pointGridTime T (n + 1) i)
    let W (n : ℕ) (ω : Ω) := Real.exp (-(∑ i, b (X n i ω)))
    let V (ω : Ω) := Real.exp (-L ω)
    have hmX (n : ℕ) (i : Fin (n + 1)) : Measurable (X n i) :=
      (hξ.measurable _).sub (hξ.measurable _)
    have hmW (n : ℕ) : Measurable (W n) := Real.continuous_exp.measurable.comp
      ((Finset.measurable_sum _ fun i _ => b.continuous.measurable.comp (hmX n i)).neg)
    obtain ⟨ε, hε, hsmall⟩ := Metric.eventually_nhds_iff.mp (markCutoff_zero k)
    have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => W n ω) atTop (𝓝 (V ω)) := by
      filter_upwards [hξ.cadlag] with ω hw
      exact Real.continuous_exp.continuousAt.tendsto.comp
        (tendsto_gridSum_jumpSum ⟨ξ ω, hw⟩ hT (H := fun p => b p.2.2)
          (b.continuous.comp (continuous_snd.comp continuous_snd)) hε
          (fun _ _ _ hz => hsmall (by simpa [Real.dist_eq] using hz))).neg
    have hmV : AEMeasurable V μ :=
      aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (hmW n).aemeasurable) hlim
    have hVbound : μ U ≤ ∫⁻ ω, ENNReal.ofReal (V ω) ∂μ := by
      apply meas_le_lintegral₀ hmV.ennreal_ofReal
      intro ω hw
      have hB (s : Ioc 0 T) : b (signedJump (ξ ω) s.1) = 0 := by
        rw [hw s.1 s.2]
        exact (markCutoff_zero k).self_of_nhds
      simp [V, L, hB]
    have hupper (n : ℕ) (ω : Ω) : W n ω ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => b.nonneg))
    have hlimE : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (W n ω) ∂μ) atTop
        (𝓝 (∫⁻ ω, ENNReal.ofReal (V ω) ∂μ)) :=
      tendsto_lintegral_of_dominated_convergence (fun _ => 1)
        (fun n => (hmW n).ennreal_ofReal)
        (fun n => ae_of_all _ fun ω => ENNReal.ofReal_le_one.mpr (hupper n ω))
        (by simp) (hlim.mono fun _ h => ENNReal.continuous_ofReal.continuousAt.tendsto.comp h)
    let G : C₀(ℝ, ℝ) := ⟨⟨d k, (hc k).continuous⟩, (hdc k).is_zero_at_infty⟩
    let p (n : ℕ) := ∫ ω, d k (ξ ω (T / (n + 1 : ℝ≥0))) ∂μ
    have ht : Tendsto (fun n : ℕ => (T : ℝ) / (n + 1)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
      · simpa [div_eq_mul_inv, one_div] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (T : ℝ)
      · exact div_pos (by exact_mod_cast hT) (by positivity)
    have hrate : Tendsto (fun n : ℕ => (n + 1 : ℝ) * p n) atTop (𝓝 ((T : ℝ) * C k)) := by
      refine (((tendsto_smallTime_integral hξ G (hc k) (hdc k) (hdz k)).comp ht).const_mul
        (T : ℝ)).congr fun n => ?_
      dsimp only [Function.comp_def, G, p]
      have hcoe : (((T : ℝ) / (n + 1)).toNNReal) = T / (n + 1 : ℝ≥0) := by
        apply Subtype.ext
        have hh : 0 ≤ (T : ℝ) / (n + 1) := by positivity
        simp [Real.coe_toNNReal _ hh]
      rw [hcoe]
      have hTr : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
      field_simp [hTr]
      rfl
    have hE (n : ℕ) : (∫ ω, W n ω ∂μ) = (1 - p n) ^ (n + 1) := by
      have hind : iIndepFun (X n) μ :=
        hξ.indep (n + 1) (fun i => pointGridTime T (n + 1) i.val)
          (fun _ _ hij => pointGridTime_monotone T (Nat.succ_ne_zero n) hij)
      let Y (i : Fin (n + 1)) (ω : Ω) := Real.exp (-b (X n i ω))
      have hmY (i : Fin (n + 1)) : Measurable (Y i) :=
        Real.continuous_exp.measurable.comp (b.continuous.measurable.comp (hmX n i)).neg
      have hYi (i : Fin (n + 1)) : Integrable (Y i) μ := (integrable_const 1).mono'
        (hmY i).aestronglyMeasurable (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr b.nonneg))
      have hprod (ω : Ω) : W n ω = ∏ i, Y i ω := by
        simp [W, Y, ← Finset.sum_neg_distrib, Real.exp_sum]
      have hmean (i : Fin (n + 1)) : (∫ ω, Y i ω ∂μ) = 1 - p n := by
        obtain ⟨ν, _, hν⟩ :=
          BGW.Probability.Levy.exists_levy_convolution_semigroup triple valid_triple
        have hmap : μ.map (X n i) = μ.map (fun ω => ξ ω (T / (n + 1 : ℝ≥0))) := by
          have he : (fun ω => ξ ω (T / (n + 1 : ℝ≥0)) - ξ ω 0) =ᵐ[μ]
              (fun ω => ξ ω (T / (n + 1 : ℝ≥0))) :=
            hξ.zero.mono fun _ hw => by simp [hw]
          rw [← Measure.map_congr he, map_increment_eq_semigroup hξ hν zero_le, tsub_zero]
          change μ.map (fun ω => ξ ω (pointGridTime T (n + 1) (i.val + 1)) -
            ξ ω (pointGridTime T (n + 1) i)) = _
          rw [map_increment_eq_semigroup hξ hν
            (pointGridTime_monotone T (Nat.succ_ne_zero n) (Nat.le_succ i.val)),
            pointGridTime_width T (Nat.succ_ne_zero n)]
          push_cast
          rfl
        have hi : (∫ ω, d k (X n i ω) ∂μ) = p n := by
          unfold p
          rw [← integral_map (hmX n i).aemeasurable (hc k).continuous.aestronglyMeasurable,
            hmap, integral_map (hξ.measurable _).aemeasurable
              (hc k).continuous.aestronglyMeasurable]
        have he : (∫ ω, (1 : ℝ) - Y i ω ∂μ) = p n := hi
        rw [integral_sub (integrable_const _) (hYi i), integral_const, probReal_univ, smul_eq_mul,
          one_mul] at he
        linarith
      have hindY : iIndepFun Y μ := hind.comp (fun _ z => Real.exp (-b z))
        (fun _ => Real.continuous_exp.measurable.comp b.continuous.measurable.neg)
      simp_rw [hprod]
      rw [hindY.integral_fun_prod_eq_prod_integral (fun i => (hmY i).aestronglyMeasurable)]
      simp [hmean]
    have he (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (W n ω) ∂μ ≤
        ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * p n))) := by
      have hw0 (ω : Ω) : 0 ≤ W n ω := Real.exp_nonneg _
      have hWi : Integrable (W n) μ :=
        (integrable_const 1).mono' (hmW n).aestronglyMeasurable (ae_of_all _ fun ω => by
          simpa only [Real.norm_eq_abs, abs_of_nonneg (hw0 ω)] using hupper n ω)
      rw [← ofReal_integral_eq_lintegral_ofReal hWi (ae_of_all _ hw0), hE]
      apply ENNReal.ofReal_le_ofReal
      have hnonneg : 0 ≤ 1 - p n := by
        apply sub_nonneg.mpr
        have hI : (∫ ω, d k (ξ ω (T / (n + 1 : ℝ≥0))) ∂μ) ≤ ∫ _ : Ω, (1 : ℝ) ∂μ :=
          integral_mono_of_nonneg (μ := μ) (ae_of_all _ fun _ => hdpos k _)
            (integrable_const _) (ae_of_all _ fun _ => sub_le_self _ (Real.exp_nonneg _))
        simpa [p] using hI
      have hh : 1 - p n ≤ Real.exp (-p n) := by
        have hx := Real.add_one_le_exp (-p n)
        linarith
      have hcast : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; rfl
      calc
        _ ≤ Real.exp (-p n) ^ (n + 1) := pow_le_pow_left₀ hnonneg hh _
        _ = _ := by rw [← Real.exp_nat_mul, hcast, mul_neg]
    have hsmallLim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp hrate.neg)
    have hlimbound := le_of_tendsto_of_tendsto hlimE hsmallLim (Eventually.of_forall he)
    exact hVbound.trans (by simpa [neg_mul] using hlimbound)
  have hzero : μ U = 0 := by
    apply le_antisymm _ zero_le
    by_contra! h
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-(T : ℝ) * n))) atTop (𝓝 0) := by
      have hT' : (0 : ℝ) < T := by exact_mod_cast hT
      have hn : Tendsto (fun n : ℕ => -(T : ℝ) * n) atTop atBot := by
        simpa only [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp
          ((tendsto_const_mul_atTop_of_pos hT').2
            (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (Real.tendsto_exp_atBot.comp hn)
    obtain ⟨n, hn⟩ := (hlim.eventually_lt_const h).exists
    obtain ⟨k, hk⟩ := hC n
    have hT' : (0 : ℝ) < T := by exact_mod_cast hT
    have hh := mul_le_mul_of_nonpos_left hk.le (neg_nonpos.mpr hT'.le)
    exact (hU k).not_gt ((ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hh)).trans_lt hn)
  apply ae_iff.mpr
  simpa only [not_exists, not_and, not_not] using hzero

/-- Centering the process at a deterministic time gives another driver. -/
theorem isXi_shift (hξ : IsXi ξ μ) (a : ℝ≥0) :
    IsXi (fun ω s => ξ ω (a + s) - ξ ω a) μ := by
  refine ⟨fun s => (hξ.measurable _).sub (hξ.measurable _), ?_, ?_, ?_, ?_⟩
  · exact hξ.cadlag.mono fun ω hw => (DLoc.shift a ⟨ξ ω, hw⟩).2
  · exact Eventually.of_forall fun ω => by simp
  · intro n u hu
    apply (hξ.indep n (fun i => a + u i) (fun _ _ hij => add_le_add_right (hu hij) a)).congr
    intro i
    exact Eventually.of_forall fun ω => by dsimp; ring
  · intro s t hst q hq
    have he (ω : Ω) : ξ ω (a + t) - ξ ω a - (ξ ω (a + s) - ξ ω a) =
        ξ ω (a + t) - ξ ω (a + s) := by ring
    simp_rw [he]
    rw [hξ.laplace _ _ (add_le_add_right hst a) q hq]
    push_cast
    ring_nf

private theorem ae_jump_in_window (hξ : IsXi ξ μ) {a b : ℝ≥0} (hab : a < b) :
    ∀ᵐ ω ∂μ, ∃ s ∈ Ioc a b, signedJump (ξ ω) s ≠ 0 := by
  let η (ω : Ω) (s : ℝ≥0) := ξ ω (a + s) - ξ ω a
  filter_upwards [ae_jump_in_initial_window (isXi_shift hξ a) (tsub_pos_of_lt hab),
    hξ.cadlag] with ω ⟨s, hs, hj⟩ hcad
  refine ⟨a + s, ⟨lt_add_of_pos_right _ hs.1, ?_⟩, ?_⟩
  · have hh := add_le_add_right hs.2 a
    rwa [add_tsub_cancel_of_le hab.le] at hh
  · have hleft := BGW.StableTrees.leftLim_add_time_of_eq hcad (DLoc.shift a ⟨ξ ω, hcad⟩).2
      hs.1 (c := ξ ω a) (fun u => by change ξ ω (a + u) = ξ ω a + η ω u; dsimp [η]; ring)
    change Function.leftLim (ξ ω) (a + s) = ξ ω a + Function.leftLim (η ω) s at hleft
    have he : signedJump (ξ ω) (a + s) = signedJump (η ω) s := by
      unfold signedJump
      rw [hleft]
      dsimp [η]
      ring
    exact he ▸ hj

/-- Almost surely every nonempty open time interval contains a jump. -/
theorem ae_jumps_dense (hξ : IsXi ξ μ) :
    ∀ᵐ ω ∂μ, ∀ a b : ℝ≥0, a < b → ∃ s ∈ Ioo a b, signedJump (ξ ω) s ≠ 0 := by
  let Q (r : ℚ) : ℝ≥0 := (r : ℝ).toNNReal
  have hrat (r r' : ℚ) : ∀ᵐ ω ∂μ, Q r < Q r' →
      ∃ s ∈ Ioc (Q r) (Q r'), signedJump (ξ ω) s ≠ 0 := by
    by_cases h : Q r < Q r'
    · exact (ae_jump_in_window hξ h).mono fun _ hs _ => hs
    · exact Eventually.of_forall fun _ hh => (h hh).elim
  filter_upwards [ae_all_iff.mpr (fun r => ae_all_iff.mpr (hrat r))] with ω hw a b hab
  obtain ⟨r, hr, hra⟩ := exists_rat_btwn (show (a : ℝ) < b from hab)
  obtain ⟨r', hrr', hr'b⟩ := exists_rat_btwn hra
  have hr0 : 0 ≤ (r : ℝ) := a.2.trans hr.le
  have hr'0 : 0 ≤ (r' : ℝ) := hr0.trans hrr'.le
  have hQ : (Q r : ℝ) = r := Real.coe_toNNReal _ hr0
  have hQ' : (Q r' : ℝ) = r' := Real.coe_toNNReal _ hr'0
  have hlt : Q r < Q r' := by change (Q r : ℝ) < Q r'; simpa only [hQ, hQ'] using hrr'
  obtain ⟨s, hs, hj⟩ := hw r r' hlt
  refine ⟨s, ⟨lt_trans ?_ hs.1, lt_of_le_of_lt hs.2 ?_⟩, hj⟩
  · change (a : ℝ) < Q r
    simpa only [hQ] using hr
  · change (Q r' : ℝ) < b
    simpa only [hQ'] using hr'b

end PlanarMapsGrowthFragmentations.Xi
