/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary27Limit
public import PlanarMapsGrowthFragmentations.Results.Theorem1
public import PlanarMapsGrowthFragmentations.Paths.LawRepresentation
public import PlanarMapsGrowthFragmentations.Statements.Scaling

/-!
# Corollary 27 from Theorem 1
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

universe u

namespace PlanarMapsGrowthFragmentations

open Corollary27Proof

private theorem discrete_approximation_error (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun k => limsup (fun n => boltzmann (n + 1)
      {T | ε < dist (approxHeight (heightWindow k) (perimeterThreshold k) (layerPath (n + 1) T))
        (normHeight (n + 1) T)}) atTop) atTop (𝓝 0) := by
  obtain ⟨C, K, _, _, htail⟩ := measure_approxHeight_error_le
  let a := ε / 2
  have ha : 0 < a := half_pos hε
  have hmesh : Tendsto (fun n : ℕ => (√((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).inv_tendsto_atTop
  let B (k : ℕ) : ℝ := K / (heightWindow k : ℝ) ^ 5 +
    ((heightWindow k : ℝ) / a + 1) * (C * √(perimeterThreshold k) / a ^ 5)
  have hB (k : ℕ) :
      limsup (fun n => boltzmann (n + 1)
        {T | ε < dist (approxHeight (heightWindow k) (perimeterThreshold k) (layerPath (n + 1) T))
          (normHeight (n + 1) T)}) atTop ≤ ENNReal.ofReal (B k) := by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hmesh.eventually (Iio_mem_nhds (show 0 < 2 * a by positivity))]
      with n hn
    have H := htail (heightWindow k) (heightWindow_pos k) (perimeterThreshold k) a
      (perimeterThreshold_pos k) ha (n + 1) (by omega) (mem_Iio.mp hn).le
    rwa [show 2 * a = ε by dsimp [a]; ring] at H
  have hEq (k : ℕ) : B k =
      K * ((heightWindow k : ℝ)⁻¹) ^ 5 + C / a ^ 5 *
        (((heightWindow k : ℝ)⁻¹) / a + ((heightWindow k : ℝ)⁻¹) ^ 2) := by
    have hw : 0 < (heightWindow k : ℝ) := heightWindow_pos k
    unfold B perimeterThreshold
    rw [show ((heightWindow k : ℝ)⁻¹) ^ 4 = (((heightWindow k : ℝ)⁻¹) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
    field_simp [hw.ne', ha.ne']
  have hinv := tendsto_heightWindow.inv_tendsto_atTop
  have hzero : Tendsto B atTop (𝓝 0) := by
    apply Tendsto.congr (f₁ := fun k => K * ((heightWindow k : ℝ)⁻¹) ^ 5 + C / a ^ 5 *
      (((heightWindow k : ℝ)⁻¹) / a + ((heightWindow k : ℝ)⁻¹) ^ 2)) (fun k => (hEq k).symm)
    have h := ((hinv.pow 5).const_mul K).add
      (((hinv.div_const a).add (hinv.pow 2)).const_mul (C / a ^ 5))
    rw [show K * (0 : ℝ) ^ 5 + C / a ^ 5 * (0 / a + 0 ^ 2) = 0 by simp] at h
    exact h
  have hzero' : Tendsto (ENNReal.ofReal ∘ B) atTop (𝓝 (ENNReal.ofReal 0)) :=
    (ENNReal.continuous_ofReal.tendsto 0).comp hzero
  rw [ENNReal.ofReal_zero] at hzero'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero'
    (fun _ => bot_le) hB

/-- Corollary 27 follows from the `J₁` convergence in Theorem 1. -/
theorem corollary27_of_theorem1 : Theorem1.{u} → Corollary27.{u} := by
  intro h₁ Ω _ μ _ ξ hξ
  obtain ⟨hsum, hlaw⟩ := h₁ Ω μ ξ hξ
  refine ⟨finiteExtinction Ω μ ξ hξ, ?_⟩
  let Z (ω : Ω) (t : ℝ≥0) :=
    growthFragmentation (1 / 2) 1 (ξ ω) (2 * tTri / aTri * t)
  let H (ω : Ω) : ℝ := aTri / (2 * tTri) * (extinctionTime (1 / 2) 1 (ξ ω)).toReal
  let P (n : ℕ) := boltzmann (n + 1)
  let Y (n : ℕ) (T : Triangulation) := layerPath (n + 1) T
  have (n : ℕ) : IsProbabilityMeasure (P n) := boltzmannProbability _ (by omega)
  have hY : TendstoInLaw atTop P Y μ Z :=
    TendstoInLawJoint.comp_tendsto hlaw (tendsto_add_atTop_nat 1)
  let Φ (k : ℕ) (x : (ℝ≥0 → Ell3Dec) × Unit) :=
    approxHeight (heightWindow k) (perimeterThreshold k) x.1
  have hΦc (k : ℕ) : Continuous fun x : CadlagPath Ell3Dec × Unit => Φ k (⇑x.1, x.2) :=
    (continuous_approxHeight _ (perimeterThreshold_pos k)).comp continuous_fst
  have hΦ (k : ℕ) : Measurable fun x : CadlagPath Ell3Dec × Unit => Φ k (⇑x.1, x.2) :=
    (hΦc k).measurable
  have hY' (k n : ℕ) : AEMeasurable (fun T => Φ k (Y n T, ())) (P n) :=
    (hY.aePath n).aemeasurable_comp aemeasurable_const (hΦ k)
  have hZ' (k : ℕ) : AEMeasurable (fun ω => Φ k (Z ω, ())) μ :=
    hY.aePath_limit.aemeasurable_comp aemeasurable_const (hΦ k)
  have hZlim : ∀ᵐ ω ∂μ, Tendsto (fun k => Φ k (Z ω, ())) atTop (𝓝 (H ω)) :=
    ae_tendsto_approxHeight_growthFragmentation hξ hsum
  have hHZ : AEMeasurable H μ := aemeasurable_of_tendsto_metrizable_ae atTop hZ' hZlim
  have hHY (n : ℕ) : AEMeasurable (normHeight (n + 1)) (P n) := aemeasurable_normHeight _
  have htest (k : ℕ) (g : ℝ →ᵇ ℝ) : Tendsto
      (fun n => ∫ T, g (Φ k (Y n T, ())) ∂P n) atTop
      (𝓝 (∫ ω, g (Φ k (Z ω, ())) ∂μ)) := by
    apply hY.tendsto_integral_comp (Φ := Φ k) (hΦ k) _ g
    filter_upwards [hY.aePath_limit.2] with ω hω
    intro w b hw hj hb
    have Ht := tendsto_ofFun hw hω hj
    have hc := (hΦc k).tendsto (CadlagPath.ofFun (Z ω), ())
    have Hc := hc.comp (Ht.prodMk_nhds hb)
    change Tendsto (fun n => Φ k (⇑(CadlagPath.ofFun (w n)), b n)) atTop
      (𝓝 (Φ k (⇑(CadlagPath.ofFun (Z ω)), ()))) at Hc
    simpa only [CadlagPath.coe_ofFun hω, CadlagPath.coe_ofFun (hw _)] using Hc
  let U (n : ℕ) : ProbabilityMeasure ℝ :=
    ⟨(P n).map (normHeight (n + 1)), inferInstance⟩
  let V : ProbabilityMeasure ℝ := ⟨μ.map H, inferInstance⟩
  have hUV : Tendsto U atTop (𝓝 V) := by
    apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
    intro g ⟨C, hC⟩ ⟨L, hL⟩
    let gb : ℝ →ᵇ ℝ := ⟨⟨g, hL.continuous⟩, ⟨C, hC⟩⟩
    have hg n := integral_map (hHY n) hL.continuous.measurable.aestronglyMeasurable
    have hg' := integral_map hHZ hL.continuous.measurable.aestronglyMeasurable
    change Tendsto (fun n => ∫ y, g y ∂(P n).map (normHeight (n + 1))) atTop
      (𝓝 (∫ y, g y ∂μ.map H))
    simp_rw [hg, hg']
    refine tendsto_integral_of_approx hHY hHZ hY' hZ' hL hC (fun k => htest k gb)
      discrete_approximation_error ?_
    intro ε hε
    have hprob := tendstoInMeasure_of_tendsto_ae (fun k => (hZ' k).aestronglyMeasurable) hZlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendstoInMeasure_iff_dist.mp hprob) ε hε) (fun _ => bot_le) ?_
    intro k
    apply measure_mono
    intro ω h
    change ε ≤ dist (Φ k (Z ω, ())) (H ω)
    exact (show ε < dist (Φ k (Z ω, ())) (H ω) from h).le
  intro f hf ⟨C, hC⟩
  let fb := BoundedContinuousFunction.ofNormedAddCommGroup f hf C
    (fun x => by simpa only [Real.norm_eq_abs] using hC x)
  have he := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hUV) fb
  have hm n := integral_map (hHY n) hf.measurable.aestronglyMeasurable
  have hm' := integral_map hHZ hf.measurable.aestronglyMeasurable
  change Tendsto (fun n => ∫ y, f y ∂(P n).map (normHeight (n + 1))) atTop
    (𝓝 (∫ y, f y ∂μ.map H)) at he
  simp_rw [hm, hm'] at he
  exact (tendsto_add_atTop_iff_nat (f := fun p => ∫ T, f (normHeight p T) ∂boltzmann p) 1).1 he

end PlanarMapsGrowthFragmentations
