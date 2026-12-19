/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.JumpsGrid
public import PlanarMapsGrowthFragmentations.Limit.JumpsFixedTime
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Probability.Moments.Variance

/-!
# First moment estimates for jumps on compact horizons
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ZeroAtInfty
open BGW.Probability BGW.Probability.Levy

namespace PlanarMapsGrowthFragmentations.Xi

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → ℝ≥0 → ℝ}

private noncomputable def sampledIncrement (f : ℝ≥0 → ℝ) (T : ℝ≥0)
    (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  f (pointGridTime T (n + 1) (i.val + 1)) - f (pointGridTime T (n + 1) i)

private theorem map_sampledIncrement (hξ : IsXi ξ μ) (T : ℝ≥0) (n : ℕ) (i : Fin (n + 1)) :
    μ.map (fun ω => sampledIncrement (ξ ω) T n i) =
      μ.map (fun ω => ξ ω (T / (n + 1 : ℝ≥0))) := by
  obtain ⟨ν, _, hν⟩ := exists_levy_convolution_semigroup triple valid_triple
  let d := T / (n + 1 : ℝ≥0)
  have he : (fun ω => ξ ω d - ξ ω 0) =ᵐ[μ] fun ω => ξ ω d :=
    hξ.zero.mono fun ω hw => by simp [hw]
  rw [← Measure.map_congr he, map_increment_eq_semigroup hξ hν zero_le, tsub_zero]
  unfold sampledIncrement
  rw [map_increment_eq_semigroup hξ hν
    (pointGridTime_monotone T (Nat.succ_ne_zero n) (Nat.le_succ i.val)),
    pointGridTime_width T (Nat.succ_ne_zero n)]
  push_cast
  rfl

private theorem measurable_sampledIncrement (hξ : IsXi ξ μ) (T : ℝ≥0) (n : ℕ) (i : Fin (n + 1)) :
    Measurable (fun ω => sampledIncrement (ξ ω) T n i) :=
  (hξ.measurable _).sub (hξ.measurable _)

private theorem integrable_boundedTest [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : Measurable X) (g : C₀(ℝ, ℝ)) : Integrable (fun ω => g (X ω)) μ :=
  (integrable_const ‖g.toBCF‖).mono' ((map_continuous g).measurable.comp hX).aestronglyMeasurable
    (ae_of_all _ fun ω => g.toBCF.norm_coe_le_norm (X ω))

private theorem integral_sampledIncrement (hξ : IsXi ξ μ)
    (T : ℝ≥0) (n : ℕ) (i : Fin (n + 1)) (g : C₀(ℝ, ℝ)) :
    (∫ ω, g (sampledIncrement (ξ ω) T n i) ∂μ) =
      ∫ ω, g (ξ ω (T / (n + 1 : ℝ≥0))) ∂μ := by
  rw [← integral_map (measurable_sampledIncrement hξ T n i).aemeasurable
    (map_continuous g).aestronglyMeasurable, map_sampledIncrement hξ,
    integral_map (hξ.measurable _).aemeasurable (map_continuous g).aestronglyMeasurable]

private theorem tendsto_integral_gridMarks (hξ : IsXi ξ μ) {T : ℝ≥0} (hT : 0 < T)
    (g : C₀(ℝ, ℝ)) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g : ℝ → ℝ))
    (hgc : HasCompactSupport (g : ℝ → ℝ)) (hgz : (g : ℝ → ℝ) =ᶠ[𝓝 0] 0) :
    Tendsto (fun n : ℕ => ∫ ω, ∑ i : Fin (n + 1), g (sampledIncrement (ξ ω) T n i) ∂μ)
      atTop (𝓝 ((T : ℝ) * ∫ z, g z ∂levyMeasure)) := by
  let := isProbabilityMeasure hξ
  have hd : Tendsto (fun n : ℕ => (T : ℝ) / (n + 1)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa [div_eq_mul_inv, one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (T : ℝ)
    · exact div_pos (by exact_mod_cast hT) (by positivity)
  have hlim := ((tendsto_smallTime_integral hξ g hg hgc hgz).comp hd).const_mul (T : ℝ)
  refine hlim.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Function.comp_def]
  rw [integral_finsetSum _ (fun i _ =>
    integrable_boundedTest (measurable_sampledIncrement hξ T n i) g)]
  simp_rw [integral_sampledIncrement hξ]
  have hcoe : (((T : ℝ) / (n + 1)).toNNReal) = T / (n + 1 : ℝ≥0) := by
    apply Subtype.ext
    have hh : 0 ≤ (T : ℝ) / (n + 1) := by positivity
    simp [Real.coe_toNNReal _ hh]
  have hTr : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [hcoe, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  field_simp [hTr, hn]

/-- A nonnegative smooth test with zero Lévy integral vanishes at every jump almost surely. -/
theorem ae_test_eq_zero_at_jumps (hξ : IsXi ξ μ)
    (g : C₀(ℝ, ℝ)) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g : ℝ → ℝ))
    (hgc : HasCompactSupport (g : ℝ → ℝ)) (hgz : (g : ℝ → ℝ) =ᶠ[𝓝 0] 0)
    (hgn : ∀ z, 0 ≤ g z) (hgi : (∫ z, g z ∂levyMeasure) = 0) :
    ∀ᵐ ω ∂μ, ∀ s, g (signedJump (ξ ω) s) = 0 := by
  let := isProbabilityMeasure hξ
  obtain ⟨ε, hε, hsmall⟩ := Metric.eventually_nhds_iff.mp hgz
  have hT (T : ℝ≥0) (hT : 0 < T) :
      ∀ᵐ ω ∂μ, ∀ s ∈ Ioc 0 T, g (signedJump (ξ ω) s) = 0 := by
    let W (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
      ∑ i : Fin (n + 1), ENNReal.ofReal (g (sampledIncrement (ξ ω) T n i))
    have hm (n : ℕ) : Measurable (W n) :=
      Finset.measurable_sum _ fun i _ =>
        ((map_continuous g).measurable.comp (measurable_sampledIncrement hξ T n i)).ennreal_ofReal
    have hmean (n : ℕ) : ∫⁻ ω, W n ω ∂μ =
        ENNReal.ofReal (∫ ω, ∑ i : Fin (n + 1), g (sampledIncrement (ξ ω) T n i) ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal
        (integrable_finsetSum _ fun i _ =>
          integrable_boundedTest (measurable_sampledIncrement hξ T n i) g)
        (ae_of_all _ fun ω => Finset.sum_nonneg fun i _ => hgn _)]
      simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => hgn _)]
      rfl
    have hmeanlim : Tendsto (fun n => ∫⁻ ω, W n ω ∂μ) atTop (𝓝 0) := by
      simp only [hmean]
      simpa only [Function.comp_def, hgi, mul_zero, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_integral_gridMarks hξ hT g hg hgc hgz)
    have hFatou := lintegral_liminf_le (μ := μ) (u := atTop) hm
    rw [hmeanlim.liminf_eq] at hFatou
    have hzero := (lintegral_eq_zero_iff (Measurable.liminf hm)).mp (nonpos_iff_eq_zero.mp hFatou)
    filter_upwards [hξ.cadlag, hzero] with ω hw hz s hs
    have hp := tendsto_gridSum_jumpSum ⟨ξ ω, hw⟩ hT
      (H := fun p => ENNReal.ofReal (g p.2.2))
      (ENNReal.continuous_ofReal.comp ((map_continuous g).comp
        (continuous_snd.comp continuous_snd))) hε
      (fun _ _ z hz => by
        have h : g z = 0 := hsmall (by simpa [Real.dist_eq] using hz)
        simp [h])
    change liminf (fun n => W n ω) atTop = 0 at hz
    change Tendsto (fun n => W n ω) atTop
      (𝓝 (∑' s : Ioc 0 T, ENNReal.ofReal (g (signedJump (ξ ω) s.1)))) at hp
    rw [hp.liminf_eq] at hz
    have hle := ENNReal.le_tsum
      (f := fun s : Ioc 0 T => ENNReal.ofReal (g (signedJump (ξ ω) s.1))) ⟨s, hs⟩
    rw [hz] at hle
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp hle)) (hgn _)
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => hT (n + 1) (by positivity))] with ω hw s
  rcases eq_or_lt_of_le (zero_le (a := s)) with hs | hs
  · rw [← hs, signedJump_zero]
    exact hgz.self_of_nhds
  · obtain ⟨n, hn⟩ := exists_nat_ge s
    exact hw n s ⟨hs, hn.trans (by simp)⟩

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

private theorem grid_secondMoment_bound (hξ : IsXi ξ μ) {T : ℝ≥0} (hT : 0 < T)
    (g : C₀(ℝ, ℝ)) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g : ℝ → ℝ))
    (hgc : HasCompactSupport (g : ℝ → ℝ)) (hgz : (g : ℝ → ℝ) =ᶠ[𝓝 0] 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, (∫ ω,
      (∑ i : Fin (n + 1), g (sampledIncrement (ξ ω) T n i)) ^ 2 ∂μ) ≤ B := by
  let := isProbabilityMeasure hξ
  let V (n : ℕ) (i : Fin (n + 1)) (ω : Ω) := g (sampledIncrement (ξ ω) T n i)
  let A (n : ℕ) := ∫ ω, ∑ i, V n i ω ∂μ
  let D (n : ℕ) := ∫ ω, ∑ i, V n i ω ^ 2 ∂μ
  have hA := tendsto_integral_gridMarks hξ hT g hg hgc hgz
  let g₂ := g * g
  have hg₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g₂ : ℝ → ℝ) := hg.mul hg
  have hc₂ : HasCompactSupport (g₂ : ℝ → ℝ) := hgc.mul_right
  have hz₂ : (g₂ : ℝ → ℝ) =ᶠ[𝓝 0] 0 := by
    filter_upwards [hgz] with x hx
    change g x * g x = 0
    rw [hx]
    simp
  have hD : Tendsto D atTop (𝓝 ((T : ℝ) * ∫ z, g₂ z ∂levyMeasure)) := by
    simpa [D, V, g₂, pow_two] using tendsto_integral_gridMarks hξ hT g₂ hg₂ hc₂ hz₂
  have hBD := Metric.isBounded_range_of_tendsto _ (hD.add (hA.pow 2))
  obtain ⟨B, hB⟩ := hBD.bddAbove
  refine ⟨max B 0, le_max_right _ _, fun n => ?_⟩
  have hm (i : Fin (n + 1)) : MemLp (V n i) 2 μ :=
    memLp_of_bounded (a := -‖g.toBCF‖) (b := ‖g.toBCF‖)
      (ae_of_all _ fun ω => abs_le.mp (g.toBCF.norm_coe_le_norm (sampledIncrement (ξ ω) T n i)))
      (((map_continuous g).measurable.comp
        (measurable_sampledIncrement hξ T n i)).aestronglyMeasurable) 2
  have hind : iIndepFun (V n) μ := by
    have hinc := hξ.indep (n + 1) (fun i => pointGridTime T (n + 1) i.val)
      (fun i j hij => pointGridTime_monotone T (Nat.succ_ne_zero n) hij)
    exact hinc.comp (fun _ => g) (fun _ => (map_continuous g).measurable)
  have he := IndepFun.variance_sum (s := Finset.univ) (fun i _ => hm i)
    (fun i _ j _ hij => hind.indepFun hij)
  rw [variance_eq_sub (memLp_finsetSum' _ fun i _ => hm i)] at he
  simp only [Pi.pow_apply, Finset.sum_apply] at he
  have hV : (∑ i, variance (V n i) μ) ≤ D n := by
    unfold D
    rw [integral_finsetSum _ (fun i _ => (memLp_two_iff_integrable_sq
      (hm i).aestronglyMeasurable).mp (hm i))]
    exact Finset.sum_le_sum fun i _ => variance_le_expectation_sq (hm i).aestronglyMeasurable
  have hbound : D n + A n ^ 2 ≤ B := hB ⟨n, rfl⟩
  change (∫ ω, (∑ i, V n i ω) ^ 2 ∂μ) - A n ^ 2 = _ at he
  exact (by linarith : (∫ ω, (∑ i, V n i ω) ^ 2 ∂μ) ≤ B).trans (le_max_left _ _)

/-- The expected sum of a smooth mark test over jumps on `(0,T]` is its Lévy integral
times the length of the interval. -/
theorem lintegral_jumpMarks (hξ : IsXi ξ μ) {T : ℝ≥0} (hT : 0 < T)
    (g : C₀(ℝ, ℝ)) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g : ℝ → ℝ))
    (hgc : HasCompactSupport (g : ℝ → ℝ)) (hgz : (g : ℝ → ℝ) =ᶠ[𝓝 0] 0)
    (hgn : ∀ z, 0 ≤ g z) :
    (∫⁻ ω, ∑' s : Ioc 0 T, ENNReal.ofReal (g (signedJump (ξ ω) s.1)) ∂μ) =
      ENNReal.ofReal ((T : ℝ) * ∫ z, g z ∂levyMeasure) := by
  let := isProbabilityMeasure hξ
  obtain ⟨ε, hε, hsmall⟩ := Metric.eventually_nhds_iff.mp hgz
  let W (n : ℕ) (ω : Ω) := ∑ i : Fin (n + 1), g (sampledIncrement (ξ ω) T n i)
  let L (ω : Ω) := ∑' s : Ioc 0 T, g (signedJump (ξ ω) s.1)
  have hm (n : ℕ) : Measurable (W n) := Finset.measurable_sum _ fun i _ =>
    (map_continuous g).measurable.comp (measurable_sampledIncrement hξ T n i)
  have hbound (n : ℕ) (ω : Ω) : 0 ≤ W n ω ∧ W n ω ≤ (n + 1 : ℝ) * ‖g.toBCF‖ := by
    refine ⟨Finset.sum_nonneg fun _ _ => hgn _, ?_⟩
    calc
      W n ω ≤ ∑ _ : Fin (n + 1), ‖g.toBCF‖ := by
        apply Finset.sum_le_sum
        intro i _
        exact (le_abs_self _).trans (g.toBCF.norm_coe_le_norm _)
      _ = _ := by simp
  have hmem (n : ℕ) : MemLp (W n) 2 μ :=
    memLp_of_bounded (ae_of_all _ fun ω => hbound n ω) (hm n).aestronglyMeasurable 2
  have hint (n : ℕ) : Integrable (fun ω => W n ω ^ 2) μ :=
    (memLp_two_iff_integrable_sq (hm n).aestronglyMeasurable).mp (hmem n)
  obtain ⟨B, hB, hBM⟩ := grid_secondMoment_bound hξ hT g hg hgc hgz
  have hui := uniformIntegrable_of_square hm (fun n ω => (hbound n ω).1) hint hB hBM
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => W n ω) atTop (𝓝 (L ω)) := by
    filter_upwards [hξ.cadlag] with ω hw
    exact tendsto_gridSum_jumpSum ⟨ξ ω, hw⟩ hT (H := fun p => g p.2.2)
      ((map_continuous g).comp (continuous_snd.comp continuous_snd)) hε
      (fun _ _ _ hz => hsmall (by simpa [Real.dist_eq] using hz))
  have hL1 := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    (fun n => (hm n).aestronglyMeasurable) (hui.memLp_of_ae_tendsto hlim) hui.1 hlim
  have hLimit := tendsto_integral_of_L1' L
    (Eventually.of_forall fun n => (hmem n).integrable (by simp)) hL1
  have he := tendsto_nhds_unique hLimit (tendsto_integral_gridMarks hξ hT g hg hgc hgz)
  have hLnonneg : 0 ≤ᵐ[μ] L := ae_of_all _ fun ω => tsum_nonneg fun _ => hgn _
  rw [← he, ofReal_integral_eq_lintegral_ofReal (hui.integrable_of_ae_tendsto hlim) hLnonneg]
  apply lintegral_congr_ae
  filter_upwards [hξ.cadlag, hlim] with ω hw hω
  have hp := tendsto_gridSum_jumpSum ⟨ξ ω, hw⟩ hT
    (H := fun p => ENNReal.ofReal (g p.2.2))
    (ENNReal.continuous_ofReal.comp ((map_continuous g).comp
      (continuous_snd.comp continuous_snd))) hε
    (fun _ _ z hz => by
      have h : g z = 0 := hsmall (by simpa [Real.dist_eq] using hz)
      simp [h])
  exact tendsto_nhds_unique (hp.congr fun n =>
    (ENNReal.ofReal_sum_of_nonneg fun _ _ => hgn _).symm)
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hω)

private theorem indepFun_value_increment (hξ : IsXi ξ μ) {s t : ℝ≥0} (hst : s ≤ t) :
    IndepFun (fun ω => ξ ω s) (fun ω => ξ ω t - ξ ω s) μ := by
  let u : Fin 3 → ℝ≥0 := ![0, s, t]
  have hu : Monotone u := Fin.monotone_iff_le_succ.mpr (by
    intro i
    fin_cases i
    · exact zero_le
    · exact hst)
  have he := (hξ.indep 2 u hu).indepFun (i := (0 : Fin 2)) (j := 1) (by decide)
  have hzero : (fun ω => ξ ω s - ξ ω 0) =ᵐ[μ] fun ω => ξ ω s :=
    hξ.zero.mono fun ω hω => by simp [hω]
  exact he.congr hzero (EventuallyEq.rfl)

/-- The expected bounded continuous time-position test is continuous in time. -/
theorem continuous_integral_value (hξ : IsXi ξ μ) (F : BoundedContinuousFunction (ℝ≥0 × ℝ) ℝ) :
    Continuous (fun t => ∫ ω, F (t, ξ ω t) ∂μ) := by
  let := isProbabilityMeasure hξ
  apply continuous_iff_seqContinuous.mpr
  intro u t hu
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
  · intro n
    exact (F.continuous.measurable.comp
      (measurable_const.prodMk (hξ.measurable (u n)))).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact ae_of_all _ fun ω => F.norm_coe_le_norm _
  · filter_upwards [hξ.cadlag, ae_signedJump_eq_zero hξ t] with ω hw hj
    have hc : ContinuousAt (ξ ω) t := by
      apply continuousAt_iff_continuous_left'_right'.mpr
      refine ⟨?_, hw.isRightContinuous t⟩
      change Tendsto (ξ ω) (𝓝[<] t) (𝓝 (ξ ω t))
      have he : Function.leftLim (ξ ω) t = ξ ω t := (sub_eq_zero.mp hj).symm
      simpa only [he] using hw.tendsto_nhdsLT_leftLim t
    exact F.continuous.continuousAt.tendsto.comp (hu.prodMk_nhds (hc.tendsto.comp hu))

private theorem tendsto_gridMean {T : ℝ≥0} (q : ℝ≥0 → ℝ) (hq : Continuous q)
    (C : ℝ) (hqB : ∀ s, ‖q s‖ ≤ C) :
    Tendsto (fun n : ℕ => ((T : ℝ) / (n + 1)) *
      ∑ i : Fin (n + 1), q (pointGridTime T (n + 1) i))
      atTop (𝓝 (∫ s in Ioc 0 T, q s ∂lebNN)) := by
  classical
  let I (n : ℕ) (i : Fin (n + 1)) :=
    Ioc (pointGridTime T (n + 1) i) (pointGridTime T (n + 1) (i.val + 1))
  let step (n : ℕ) (s : ℝ≥0) :=
    ∑ i : Fin (n + 1), (I n i).indicator (fun _ => q (pointGridTime T (n + 1) i)) s
  have hc (n : ℕ) (i : Fin (n + 1)) : I n i ⊆ Ioc 0 T := by
    intro s hs
    exact ⟨zero_le.trans_lt hs.1, hs.2.trans ((pointGridTime_monotone T (Nat.succ_ne_zero n)
      i.isLt).trans_eq (pointGridTime_end T (Nat.succ_ne_zero n)))⟩
  have hstep (n : ℕ) {s : ℝ≥0} (hs : s ∈ Ioc 0 T) :
      step n s = q (pointGridTime T (n + 1) (jumpGridCell hs n)) := by
    unfold step
    rw [Finset.sum_eq_single (jumpGridCell hs n)]
    · exact indicator_of_mem (jumpGridCell_mem hs n) _
    · intro i _ hi
      apply indicator_of_notMem
      intro hx
      have hy := jumpGridCell_mem hs n
      rcases lt_or_gt_of_ne hi with hlt | hlt
      · exact not_lt_of_ge (hx.2.trans
          (pointGridTime_monotone T (Nat.succ_ne_zero n) hlt)) hy.1
      · exact not_lt_of_ge (hy.2.trans
          (pointGridTime_monotone T (Nat.succ_ne_zero n) hlt)) hx.1
    · simp
  let m := lebNN.restrict (Ioc 0 T)
  have hm : IsFiniteMeasure m := by
    refine ⟨?_⟩
    change lebNN.restrict (Ioc 0 T) univ < ∞
    rw [Measure.restrict_apply_univ, lebNN_Ioc]
    exact ENNReal.coe_lt_top
  have hae : ∀ᵐ s ∂m, s ∈ Ioc 0 T := ae_restrict_mem measurableSet_Ioc
  have hd : Tendsto (fun n => ∫ s, step n s ∂m) atTop (𝓝 (∫ s, q s ∂m)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => C)
    · intro n
      exact (Finset.measurable_sum _ fun _ _ =>
        measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact hae.mono fun s hs => hstep n hs ▸ hqB _
    · filter_upwards [hae] with s hs
      simp only [hstep _ hs]
      exact hq.continuousAt.tendsto.comp ((tendsto_jumpGridCell hs).1.mono_right nhdsWithin_le_nhds)
  refine hd.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [step]
  have hmI (i : Fin (n + 1)) : MeasurableSet (I n i) := measurableSet_Ioc
  rw [integral_finsetSum (Finset.univ : Finset (Fin (n + 1))) (fun i _ =>
    (integrable_const (q (pointGridTime T (n + 1) i))).indicator (hmI i))]
  have hmVal (i : Fin (n + 1)) : m (I n i) = ((T / (n + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    change lebNN.restrict (Ioc 0 T) (I n i) = _
    rw [Measure.restrict_apply (hmI i), inter_eq_left.mpr (hc n i)]
    change lebNN (Ioc (pointGridTime T (n + 1) i)
      (pointGridTime T (n + 1) (i.val + 1))) = _
    rw [lebNN_Ioc, pointGridTime_width T (Nat.succ_ne_zero n)]
    push_cast
    rfl
  simp_rw [integral_indicator (hmI _), setIntegral_const, smul_eq_mul, Measure.real, hmVal]
  simp [Finset.mul_sum, ENNReal.toReal_add, ENNReal.natCast_ne_top]

private theorem tendsto_integral_gridWeighted (hξ : IsXi ξ μ) {T : ℝ≥0} (hT : 0 < T)
    (F : BoundedContinuousFunction (ℝ≥0 × ℝ) ℝ) (g : C₀(ℝ, ℝ))
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g : ℝ → ℝ))
    (hgc : HasCompactSupport (g : ℝ → ℝ)) (hgz : (g : ℝ → ℝ) =ᶠ[𝓝 0] 0) :
    Tendsto (fun n : ℕ => ∫ ω, ∑ i : Fin (n + 1),
      F (pointGridTime T (n + 1) i, ξ ω (pointGridTime T (n + 1) i)) *
        g (sampledIncrement (ξ ω) T n i) ∂μ)
      atTop (𝓝 ((∫ s in Ioc 0 T, ∫ ω, F (s, ξ ω s) ∂μ ∂lebNN) *
        ∫ z, g z ∂levyMeasure)) := by
  let := isProbabilityMeasure hξ
  let q (s : ℝ≥0) := ∫ ω, F (s, ξ ω s) ∂μ
  have hqB (s : ℝ≥0) : ‖q s‖ ≤ ‖F‖ :=
    by simpa [q] using
      (norm_integral_le_of_norm_le_const (μ := μ)
        (ae_of_all _ fun ω => F.norm_coe_le_norm (s, ξ ω s)))
  have hR := tendsto_gridMean (T := T) q (continuous_integral_value hξ F) ‖F‖ hqB
  have hd : Tendsto (fun n : ℕ => (T : ℝ) / (n + 1)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa [div_eq_mul_inv, one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (T : ℝ)
    · exact div_pos (by exact_mod_cast hT) (by positivity)
  have hlim := hR.mul ((tendsto_smallTime_integral hξ g hg hgc hgz).comp hd)
  refine hlim.congr' (Eventually.of_forall fun n => ?_)
  let a (i : Fin (n + 1)) := pointGridTime T (n + 1) i
  have hm (i : Fin (n + 1)) : Measurable (fun ω => F (a i, ξ ω (a i))) :=
    F.continuous.measurable.comp (measurable_const.prodMk (hξ.measurable _))
  have hi (i : Fin (n + 1)) : Integrable (fun ω =>
      F (a i, ξ ω (a i)) * g (sampledIncrement (ξ ω) T n i)) μ :=
    (integrable_boundedTest (measurable_sampledIncrement hξ T n i) g).bdd_mul
      (hm i).aestronglyMeasurable (ae_of_all _ fun _ => F.norm_coe_le_norm _)
  have hfactor (i : Fin (n + 1)) :
      (∫ ω, F (a i, ξ ω (a i)) * g (sampledIncrement (ξ ω) T n i) ∂μ) =
      q (a i) * ∫ ω, g (ξ ω (T / (n + 1 : ℝ≥0))) ∂μ := by
    have hind := indepFun_value_increment hξ
      (pointGridTime_monotone T (Nat.succ_ne_zero n) (Nat.le_succ i.val))
    have hg' := hind.comp
      (φ := fun x => F (a i, x)) (ψ := g)
      (F.continuous.measurable.comp (measurable_const.prodMk measurable_id))
      (map_continuous g).measurable
    rw [show (∫ ω, F (a i, ξ ω (a i)) * g (sampledIncrement (ξ ω) T n i) ∂μ) =
        q (a i) * ∫ ω, g (sampledIncrement (ξ ω) T n i) ∂μ from
      hg'.integral_fun_mul_eq_mul_integral (hm i).aestronglyMeasurable
        ((map_continuous g).measurable.comp
          (measurable_sampledIncrement hξ T n i)).aestronglyMeasurable,
      integral_sampledIncrement hξ]
  dsimp only [Function.comp_def]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [hfactor, ← Finset.sum_mul]
  have hcoe : (((T : ℝ) / (n + 1)).toNNReal) = T / (n + 1 : ℝ≥0) := by
    apply Subtype.ext
    have hh : 0 ≤ (T : ℝ) / (n + 1) := by positivity
    simp [Real.coe_toNNReal _ hh]
  have hTr : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  rw [hcoe]
  field_simp [hTr]
  simp [a, mul_comm]

/-- Compensation on a compact horizon for nonnegative bounded continuous time-position tests
and nonnegative smooth compactly supported mark tests that vanish near zero. -/
theorem lintegral_jumpWeighted (hξ : IsXi ξ μ) {T : ℝ≥0} (hT : 0 < T)
    (F : BoundedContinuousFunction (ℝ≥0 × ℝ) ℝ) (g : C₀(ℝ, ℝ))
    (hFn : ∀ p, 0 ≤ F p) (hgn : ∀ z, 0 ≤ g z)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g : ℝ → ℝ))
    (hgc : HasCompactSupport (g : ℝ → ℝ)) (hgz : (g : ℝ → ℝ) =ᶠ[𝓝 0] 0) :
    (∫⁻ ω, ∑' s : Ioc 0 T, ENNReal.ofReal
      (F (s.1, Function.leftLim (ξ ω) s.1) * g (signedJump (ξ ω) s.1)) ∂μ) =
      ENNReal.ofReal ((∫ s in Ioc 0 T, ∫ ω, F (s, ξ ω s) ∂μ ∂lebNN) *
        ∫ z, g z ∂levyMeasure) := by
  let := isProbabilityMeasure hξ
  obtain ⟨ε, hε, hsmall⟩ := Metric.eventually_nhds_iff.mp hgz
  let H (p : ℝ≥0 × ℝ × ℝ) := F (p.1, p.2.1) * g p.2.2
  have hH : Continuous H :=
    (F.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).mul
      ((map_continuous g).comp (continuous_snd.comp continuous_snd))
  have hH0 (s : ℝ≥0) (x z : ℝ) (hz : |z| < ε) : H (s, x, z) = 0 := by
    have h : g z = 0 := hsmall (by simpa [Real.dist_eq] using hz)
    simp [H, h]
  let W (n : ℕ) (ω : Ω) := ∑ i : Fin (n + 1),
    H (pointGridTime T (n + 1) i, ξ ω (pointGridTime T (n + 1) i),
      sampledIncrement (ξ ω) T n i)
  let V (n : ℕ) (ω : Ω) := ∑ i : Fin (n + 1), g (sampledIncrement (ξ ω) T n i)
  let L (ω : Ω) := ∑' s : Ioc 0 T, H (s.1, Function.leftLim (ξ ω) s.1, signedJump (ξ ω) s.1)
  have hm (n : ℕ) : Measurable (W n) := Finset.measurable_sum _ fun i _ =>
    hH.measurable.comp
      (measurable_const.prodMk ((hξ.measurable _).prodMk (measurable_sampledIncrement hξ T n i)))
  have hW (n : ℕ) (ω : Ω) : 0 ≤ W n ω ∧ W n ω ≤ ‖F‖ * V n ω := by
    refine ⟨Finset.sum_nonneg fun _ _ => mul_nonneg (hFn _) (hgn _), ?_⟩
    unfold W V
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans (F.norm_coe_le_norm _)) (hgn _)
  have hV (n : ℕ) (ω : Ω) : V n ω ≤ (n + 1 : ℝ) * ‖g.toBCF‖ := by
    calc
      V n ω ≤ ∑ _ : Fin (n + 1), ‖g.toBCF‖ :=
        Finset.sum_le_sum fun i _ => (le_abs_self _).trans (g.toBCF.norm_coe_le_norm _)
      _ = _ := by simp
  have hmem (n : ℕ) : MemLp (W n) 2 μ :=
    memLp_of_bounded (ae_of_all _ fun ω => ⟨(hW n ω).1, (hW n ω).2.trans
      (mul_le_mul_of_nonneg_left (hV n ω) (norm_nonneg _))⟩) (hm n).aestronglyMeasurable 2
  have hint (n : ℕ) : Integrable (fun ω => W n ω ^ 2) μ :=
    (memLp_two_iff_integrable_sq (hm n).aestronglyMeasurable).mp (hmem n)
  obtain ⟨B, hB, hBM⟩ := grid_secondMoment_bound hξ hT g hg hgc hgz
  have hsq (n : ℕ) : (∫ ω, W n ω ^ 2 ∂μ) ≤ ‖F‖ ^ 2 * B := by
    have hiV : Integrable (fun ω => V n ω ^ 2) μ := by
      have hvMeas : Measurable (V n) := Finset.measurable_sum _ fun i _ =>
        (map_continuous g).measurable.comp (measurable_sampledIncrement hξ T n i)
      apply (memLp_two_iff_integrable_sq hvMeas.aestronglyMeasurable).mp
      exact memLp_of_bounded (ae_of_all _ fun ω => ⟨Finset.sum_nonneg fun _ _ => hgn _,
        hV n ω⟩) hvMeas.aestronglyMeasurable 2
    calc
      (∫ ω, W n ω ^ 2 ∂μ) ≤ ∫ ω, ‖F‖ ^ 2 * V n ω ^ 2 ∂μ := by
        apply integral_mono (hint n) (hiV.const_mul _)
        intro ω
        simpa [mul_pow] using pow_le_pow_left₀ (hW n ω).1 (hW n ω).2 2
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hBM n) (sq_nonneg _)
  have hui := uniformIntegrable_of_square hm (fun n ω => (hW n ω).1) hint
    (mul_nonneg (sq_nonneg ‖F‖) hB) hsq
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => W n ω) atTop (𝓝 (L ω)) := by
    filter_upwards [hξ.cadlag] with ω hw
    exact tendsto_gridSum_jumpSum ⟨ξ ω, hw⟩ hT hH hε hH0
  have hL1 := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    (fun n => (hm n).aestronglyMeasurable) (hui.memLp_of_ae_tendsto hlim) hui.1 hlim
  have hLimit := tendsto_integral_of_L1' L
    (Eventually.of_forall fun n => (hmem n).integrable (by simp)) hL1
  have he := tendsto_nhds_unique hLimit (tendsto_integral_gridWeighted hξ hT F g hg hgc hgz)
  have hLnonneg : 0 ≤ᵐ[μ] L := ae_of_all _ fun _ =>
    tsum_nonneg fun _ => mul_nonneg (hFn _) (hgn _)
  rw [← he, ofReal_integral_eq_lintegral_ofReal (hui.integrable_of_ae_tendsto hlim) hLnonneg]
  apply lintegral_congr_ae
  filter_upwards [hξ.cadlag, hlim] with ω hw hω
  have hp := tendsto_gridSum_jumpSum ⟨ξ ω, hw⟩ hT (H := fun p => ENNReal.ofReal (H p))
    (ENNReal.continuous_ofReal.comp hH) hε (fun s x z hz => by simp [hH0 s x z hz])
  exact tendsto_nhds_unique (hp.congr fun n =>
    (ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg (hFn _) (hgn _)).symm)
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hω)

end PlanarMapsGrowthFragmentations.Xi
