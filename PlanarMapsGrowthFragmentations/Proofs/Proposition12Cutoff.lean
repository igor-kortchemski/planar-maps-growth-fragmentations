/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition12Inputs
public import PlanarMapsGrowthFragmentations.Proofs.Proposition12Substitution
public import PlanarMapsGrowthFragmentations.Limit.CellMoments
public import PlanarMapsGrowthFragmentations.Proofs.Proposition12Diagonal

/-!
# Removing the positive perimeter cutoff in the limiting clock
-/

@[expose] public section

open Filter Set Topology MeasureTheory

universe u
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.Proposition12Node

open LampertiPath K4InverseSampling

/-- On each compact interval before absorption, the limiting perimeter has a positive
lower bound. -/
theorem cellXTilde_posLowerBound {y : ℝ≥0 → ℝ} (hy : IsCadlag y)
    {T : ℝ≥0} (hT : T ∈ beforeAbsorption (rootLifetime y)) :
    ∃ d > 0, ∀ t ≤ T, d ≤ cellXTilde y (2 * tTri * t) := by
  let V := inverseClock (3 / 2) y (2 * tTri * T)
  obtain ⟨L, hL⟩ := (isBounded_iff_bddBelow_bddAbove.mp
    (isBounded_image_of_isCadlag_of_isCompact hy (isCompact_Icc (a := 0) (b := V)))).1
  refine ⟨Real.exp L, Real.exp_pos _, ?_⟩
  intro t ht
  have hc : 2 * tTri * t ≤ 2 * tTri * T :=
    mul_le_mul_of_nonneg_left ht (zero_le : 0 ≤ 2 * tTri)
  have ht' : ((2 * tTri * t : ℝ≥0) : ℝ≥0∞) < lifetime (3 / 2) y :=
    (ENNReal.coe_le_coe.mpr hc).trans_lt (before_rootLifetime_iff.mp hT)
  have hv := (strictMonoOn_inverseClock hy).monotoneOn ht' (before_rootLifetime_iff.mp hT) hc
  rw [cellXTilde, lamperti_eq_exp hy ht']
  exact Real.exp_le_exp.mpr (hL (mem_image_of_mem y ⟨zero_le, hv⟩))

/-- With a positive cutoff, the first entrance occurs strictly before the lifetime. -/
theorem cutoffTime_lt_rootLifetime {y : ℝ≥0 → ℝ} (hy : IsCadlag y)
    (hdecay : Tendsto y atTop atBot) {ε : ℝ} (hε : 0 < ε) :
    cutoffTime ε y < rootLifetime y := by
  obtain ⟨T, hT, _, hs⟩ := smallBeforeAbsorption_cellXTilde hy hdecay ε hε
  have hεT := (le_abs_self (cellXTilde y (2 * tTri * T))).trans (hs T le_rfl).le
  exact (iInf₂_le T hεT).trans_lt hT

/-- As the cutoff decreases to zero, its entrance time tends to the lifetime. -/
theorem tendsto_cutoffTime {y : ℝ≥0 → ℝ} (hy : IsCadlag y)
    (hdecay : Tendsto y atTop atBot) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => cutoffTime (ε n) y) atTop (𝓝 (rootLifetime y)) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    obtain ⟨R, hrR, hR⟩ := exists_between hr
    have hfin : R ≠ ⊤ := ne_of_lt (hR.trans_le le_top)
    have hpre : R.toNNReal ∈ beforeAbsorption (rootLifetime y) := by
      change (R.toNNReal : ℝ≥0∞) < rootLifetime y
      rw [ENNReal.coe_toNNReal hfin]
      exact hR
    obtain ⟨d, hd, hlow⟩ := cellXTilde_posLowerBound hy hpre
    filter_upwards [hε0.eventually (Iio_mem_nhds hd)] with n hn
    refine hrR.trans_le (le_iInf₂ fun t ht => ?_)
    by_contra! h
    have htR : t ≤ R.toNNReal := by
      apply ENNReal.coe_le_coe.mp
      rw [ENNReal.coe_toNNReal hfin]
      exact h.le
    exact (not_le_of_gt hn) ((hlow t htR).trans ht)
  · intro r hr
    exact Eventually.of_forall fun n => (cutoffTime_lt_rootLifetime hy hdecay (hε n)).trans hr


/-- The height clock held at its limiting value after the peeling lifetime. -/
noncomputable def stoppedLampertiHeight (y : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ≥0 :=
  open Classical in
  if t ∈ beforeAbsorption (rootLifetime y) then lampertiHeight y t
  else aTri / (2 * tTri) * (lifetime (1 / 2) y).toNNReal

/-- When both lifetimes are finite, the stopped height clock is continuous, including at the
peeling lifetime. -/
theorem continuous_stoppedLampertiHeight {y : ℝ≥0 → ℝ} (hy : IsCadlag y)
    (hζ : lifetime (3 / 2) y ≠ ⊤) (hB : lifetime (1 / 2) y ≠ ⊤) :
    Continuous (stoppedLampertiHeight y) := by
  classical
  let c : ℝ≥0 := 2 * tTri
  let T := (lifetime (3 / 2) y).toNNReal / c
  have hc : 0 < c := peelingSpeed_pos
  have hT : c * T = (lifetime (3 / 2) y).toNNReal := mul_div_cancel₀ _ hc.ne'
  have hpre (t : ℝ≥0) : t ∈ beforeAbsorption (rootLifetime y) ↔ t < T := by
    rw [before_rootLifetime_iff, ← ENNReal.coe_toNNReal hζ, ENNReal.coe_lt_coe, ← hT]
    exact (mul_lt_mul_iff_right₀ hc)
  let B := aTri / c * (lifetime (1 / 2) y).toNNReal
  have hconst : ∀ t ≥ T, stoppedLampertiHeight y t = B := by
    intro t ht
    rw [stoppedLampertiHeight, ite_eq_right (not_lt_of_ge ht ∘ (hpre t).mp)]
  have heq : ∀ t < T, stoppedLampertiHeight y t = lampertiHeight y t := by
    intro t ht
    rw [stoppedLampertiHeight, ite_eq_left ((hpre t).mpr ht)]
  apply continuous_iff_continuousAt.mpr
  intro t
  rcases lt_trichotomy t T with ht | rfl | ht
  · have heq' : lampertiHeight y =ᶠ[𝓝 t] stoppedLampertiHeight y := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      exact (heq s hs).symm
    refine ((continuousOn_lampertiHeight hy).continuousAt ?_).congr heq'
    exact mem_of_superset (Iio_mem_nhds ht) fun s hs => (hpre s).mpr hs
  · refine continuousAt_iff_continuous_left'_right'.mpr ⟨?_, ?_⟩
    · have hscale : Tendsto (fun s : ℝ≥0 => c * s) (𝓝[<] T)
          (𝓝[<] (lifetime (3 / 2) y).toNNReal) := by
        apply tendsto_nhdsWithin_iff.mpr
        refine ⟨?_, ?_⟩
        · rw [← hT]
          exact (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs
          rw [mem_Iio, ← hT]
          exact mul_lt_mul_of_pos_left hs hc
      have hinv := (tendsto_inverseClock_lifetime hy hζ).comp hscale
      have hclock := (tendsto_clock_atTop (γ := 1 / 2) hy).comp hinv
      have hout := tendsto_const_nhds.mul ((ENNReal.tendsto_toNNReal hB).comp hclock)
        (a := aTri / c)
      change Tendsto (stoppedLampertiHeight y) (𝓝[<] T) (𝓝 (stoppedLampertiHeight y T))
      rw [hconst T le_rfl]
      apply hout.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (heq s hs).symm
    · change Tendsto (stoppedLampertiHeight y) (𝓝[>] T) (𝓝 (stoppedLampertiHeight y T))
      rw [hconst T le_rfl]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s (hs : T < s)
      exact (hconst s hs.le).symm
  · have heq' : (fun _ : ℝ≥0 => B) =ᶠ[𝓝 t] stoppedLampertiHeight y := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact (hconst s hs.le).symm
    exact continuousAt_const.congr heq'

/-- The cutoff height is the continuous stopped clock evaluated at the capped peeling time. -/
theorem cutoffLimitPair_snd {y : ℝ≥0 → ℝ} (hy : IsCadlag y)
    (hdecay : Tendsto y atTop atBot) {ε : ℝ} (hε : 0 < ε) (t : ℝ≥0) :
    (cutoffLimitPair ε y t).2 = stoppedLampertiHeight y (min t (cutoffTime ε y).toNNReal) := by
  have hσ := cutoffTime_lt_rootLifetime hy hdecay hε
  have hfin := ne_of_lt (hσ.trans_le le_top)
  have ht : min t (cutoffTime ε y).toNNReal ∈ beforeAbsorption (rootLifetime y) := by
    change ((min t (cutoffTime ε y).toNNReal : ℝ≥0) : ℝ≥0∞) < _
    rw [ENNReal.coe_min, ENNReal.coe_toNNReal hfin]
    exact (min_le_right _ _).trans_lt hσ
  classical
  rw [stoppedLampertiHeight, ite_eq_left ht, coe_lampertiHeight_eq_integral hy hdecay ht]
  unfold cutoffLimitPair
  rw [← ENNReal.coe_toNNReal hfin, ← ENNReal.coe_min, ENNReal.coe_toReal]
  rfl


/-- Cutoff limit paths converge to the perimeter paired with its full stopped height clock. -/
theorem j1Tendsto_cutoffLimitPair {y : ℝ≥0 → ℝ} (hy : IsCadlag y)
    (hdecay : Tendsto y atTop atBot) (hζ : lifetime (3 / 2) y ≠ ⊤)
    (hB : lifetime (1 / 2) y ≠ ⊤) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hε0 : Tendsto ε atTop (𝓝 0)) :
    J1Tendsto (fun n => cutoffLimitPair (ε n) y)
      (fun t => (cellXTilde y (2 * tTri * t), (stoppedLampertiHeight y t : ℝ))) := by
  classical
  have hc : ((2 * tTri : ℝ≥0) : ℝ≥0∞) ≠ 0 := by exact_mod_cast peelingSpeed_pos.ne'
  have hz : rootLifetime y ≠ ⊤ := ENNReal.div_ne_top hζ hc
  let Z := (rootLifetime y).toNNReal
  let σ n := (cutoffTime (ε n) y).toNNReal
  have hσ : Tendsto σ atTop (𝓝 Z) :=
    (ENNReal.tendsto_toNNReal hz).comp (tendsto_cutoffTime hy hdecay hε hε0)
  have hσZ (n : ℕ) : σ n ≤ Z := ENNReal.toNNReal_mono hz
    (cutoffTime_lt_rootLifetime hy hdecay (hε n)).le
  have hb (t : ℝ≥0) : stoppedLampertiHeight y (min t Z) = stoppedLampertiHeight y t := by
    rcases le_total t Z with h | h
    · rw [min_eq_left h]
    · have hnot (s : ℝ≥0) (hs : Z ≤ s) : s ∉ beforeAbsorption (rootLifetime y) := by
        change ¬ (s : ℝ≥0∞) < _
        apply not_lt_of_ge
        rw [← ENNReal.coe_toNNReal hz]
        exact_mod_cast hs
      rw [min_eq_right h, stoppedLampertiHeight, ite_eq_right (hnot Z le_rfl),
        stoppedLampertiHeight, ite_eq_right (hnot t h)]
  have hcont : Continuous fun t => (stoppedLampertiHeight y t : ℝ) :=
    NNReal.continuous_coe.comp (continuous_stoppedLampertiHeight hy hζ hB)
  have huc := (isCompact_Icc (a := 0) (b := Z)).uniformContinuousOn_of_continuous hcont.continuousOn
  refine ⟨fun _ => OrderIso.refl _, ?_, ?_⟩
  · rw [Metric.tendstoUniformly_iff]
    intro δ hδ
    exact Eventually.of_forall fun _ _ => by simpa using hδ
  · intro R
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    obtain ⟨η, hη, hnear⟩ := Metric.uniformContinuousOn_iff.mp huc δ hδ
    filter_upwards [Metric.tendsto_nhds.mp hσ η hη] with n hn t _
    have hdist : dist (min t Z) (min t (σ n)) < η := by
      rw [NNReal.dist_eq]
      simp only [NNReal.coe_min]
      exact (abs_min_sub_min_le_max _ _ _ _).trans_lt
        (max_lt (by simpa using hη) (by rwa [NNReal.dist_eq, abs_sub_comm] at hn))
    have hr := hnear (min t Z) (show min t Z ∈ Icc 0 Z from ⟨zero_le, min_le_right _ _⟩)
      (min t (σ n))
      (show min t (σ n) ∈ Icc 0 Z from ⟨zero_le, (min_le_right _ _).trans (hσZ n)⟩) hdist
    rw [hb] at hr
    change dist (cellXTilde y (2 * tTri * t), (stoppedLampertiHeight y t : ℝ))
      (cutoffLimitPair (ε n) y t) < δ
    rw [show cutoffLimitPair (ε n) y t = (cellXTilde y (2 * tTri * t),
      (stoppedLampertiHeight y (min t (σ n)) : ℝ)) from
        Prod.ext rfl (cutoffLimitPair_snd hy hdecay (hε n) t)]
    simpa [Prod.dist_eq] using hr


/-- The limiting pair when the size cutoff is removed. -/
noncomputable def fullLimitPair (y : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ × ℝ :=
  (cellXTilde y (2 * tTri * t), (stoppedLampertiHeight y t : ℝ))

/-- The laws of the cutoff limits converge to the full stopped height-clock law, marked by
the peeling lifetime. -/
theorem cutoffLimit_tendstoInLawJoint (h13 : HeightClockInput.{u})
    {A : PeelingAlgorithm} (hA : A.IsLayers)
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hε0 : Tendsto ε atTop (𝓝 0)) :
    TendstoInLawJoint atTop (fun _ => μ) (fun n ω => cutoffLimitPair (ε n) (ξ ω))
      (fun n ω => cutoffTime (ε n) (ξ ω)) μ
      (fun ω => fullLimitPair (ξ ω)) (fun ω => rootLifetime (ξ ω)) := by
  have hins (n : ℕ) := h13 A hA Ω μ ξ hξ (ε n) (hε n)
  have hY (n : ℕ) : AEPath μ (fun ω => cutoffLimitPair (ε n) (ξ ω)) :=
    (hins n).aePath_limit
  have hS (n : ℕ) : AEMeasurable (fun ω => cutoffTime (ε n) (ξ ω)) μ :=
    (hins n).aemeasurable_mark_limit
  have hreg : ∀ᵐ ω ∂μ, IsCadlag (ξ ω) ∧ Tendsto (ξ ω) atTop atBot ∧
      lifetime (3 / 2) (ξ ω) ≠ ⊤ ∧ lifetime (1 / 2) (ξ ω) ≠ ⊤ := by
    filter_upwards [hξ.cadlag, Xi.ae_tendsto_atBot hξ,
      CellMoments.ae_lifetime_lt_top hξ (by norm_num : (0 : ℝ) < 3 / 2),
      CellMoments.ae_lifetime_lt_top hξ (by norm_num : (0 : ℝ) < 1 / 2)]
      with ω hc hd hζ hB
    exact ⟨hc, hd, hζ.ne, hB.ne⟩
  have hconv : ∀ᵐ ω ∂μ,
      J1Tendsto (fun n => cutoffLimitPair (ε n) (ξ ω)) (fullLimitPair (ξ ω)) ∧
      Tendsto (fun n => cutoffTime (ε n) (ξ ω)) atTop (𝓝 (rootLifetime (ξ ω))) := by
    filter_upwards [hreg] with ω ⟨hc, hd, hζ, hB⟩
    exact ⟨j1Tendsto_cutoffLimitPair hc hd hζ hB hε hε0, tendsto_cutoffTime hc hd hε hε0⟩
  have hRc : AEMeasurable (fun ω => rootLifetime (ξ ω)) μ :=
    aemeasurable_of_tendsto_metrizable_ae atTop hS (hconv.mono fun _ h => h.2)
  have hZc : ∀ᵐ ω ∂μ, IsCadlag (fullLimitPair (ξ ω)) := by
    filter_upwards [hreg] with ω ⟨hc, hd, hζ, hB⟩
    have hX : IsCadlag (fun t => cellXTilde (ξ ω) (2 * tTri * t)) :=
      isCadlag_comp_monotone (isCadlag_lamperti hc hd) (continuous_const.mul continuous_id)
        (fun _ _ h => mul_le_mul_of_nonneg_left h (zero_le : 0 ≤ 2 * tTri))
    have hHeight := (NNReal.continuous_coe.comp
      (continuous_stoppedLampertiHeight hc hζ hB)).isCadlag
    exact hX.continuous_comp₂ (φ := Prod.mk) hHeight continuous_id
  have hZm (t : ℝ≥0) : AEMeasurable (fun ω => fullLimitPair (ξ ω) t) μ := by
    apply aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (hY n).1 t)
    filter_upwards [hreg] with ω ⟨hc, hd, hζ, hB⟩
    have hs (n : ℕ) := cutoffLimitPair_snd hc hd (hε n) t
    have hc' : ((2 * tTri : ℝ≥0) : ℝ≥0∞) ≠ 0 := by exact_mod_cast peelingSpeed_pos.ne'
    have hz : rootLifetime (ξ ω) ≠ ⊤ := ENNReal.div_ne_top hζ hc'
    have ht := (ENNReal.tendsto_toNNReal hz).comp (tendsto_cutoffTime hc hd hε hε0)
    have hmin : Tendsto (fun n => min t (cutoffTime (ε n) (ξ ω)).toNNReal) atTop
        (𝓝 (min t (rootLifetime (ξ ω)).toNNReal)) :=
      (tendsto_const_nhds (x := t)).min ht
    have hsecond := ((NNReal.continuous_coe.comp
      (continuous_stoppedLampertiHeight hc hζ hB)).tendsto _).comp hmin
    have he : stoppedLampertiHeight (ξ ω) (min t (rootLifetime (ξ ω)).toNNReal) =
        stoppedLampertiHeight (ξ ω) t := by
      rcases le_total t (rootLifetime (ξ ω)).toNNReal with h | h
      · rw [min_eq_left h]
      · classical
        have hcast : rootLifetime (ξ ω) ≤ (t : ℝ≥0∞) := by
          rw [← ENNReal.coe_toNNReal hz]
          exact ENNReal.coe_le_coe.mpr h
        rw [min_eq_right h, stoppedLampertiHeight, ite_eq_right, stoppedLampertiHeight,
          ite_eq_right]
        · exact not_lt_of_ge hcast
        · change ¬ (((rootLifetime (ξ ω)).toNNReal : ℝ≥0) : ℝ≥0∞) < _
          rw [ENNReal.coe_toNNReal hz]
          exact lt_irrefl _
    rw [fullLimitPair, ← he]
    let x := cellXTilde (ξ ω) (2 * tTri * t)
    have hcprod : Tendsto (fun n => (x,
        (stoppedLampertiHeight (ξ ω) (min t (cutoffTime (ε n) (ξ ω)).toNNReal) : ℝ)))
        atTop (𝓝 (x, (stoppedLampertiHeight (ξ ω) (min t (rootLifetime (ξ ω)).toNNReal) : ℝ))) :=
      tendsto_const_nhds.prodMk_nhds hsecond
    refine hcprod.congr ?_
    intro n
    exact Prod.ext rfl (hs n).symm
  exact tendstoInLawJoint_of_ae_tendsto hY hS ⟨hZm, hZc⟩ hRc hconv


/-- Weak convergence of the cutoff limit laws. -/
theorem tendsto_cutoffLimit_jointLaw (h13 : HeightClockInput.{u})
    {A : PeelingAlgorithm} (hA : A.IsLayers)
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => jointLaw μ (fun ω => cutoffLimitPair (ε n) (ξ ω))
      (fun ω => cutoffTime (ε n) (ξ ω))) atTop
      (𝓝 (jointLaw μ (fun ω => fullLimitPair (ξ ω)) (fun ω => rootLifetime (ξ ω)))) :=
  (cutoffLimit_tendstoInLawJoint h13 hA hξ hε hε0).tendsto_jointLaw

/-- On every diverging sequence of positive perimeters, one can send the cutoff to zero while
retaining joint convergence of the stopped observations. -/
theorem exists_tendsto_diagonal_cutoff_jointLaw (h13 : HeightClockInput.{u})
    {A : PeelingAlgorithm} (hA : A.IsLayers)
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hε0 : Tendsto ε atTop (𝓝 0)) {p : ℕ → ℕ} (hp : Tendsto p atTop atTop)
    (hp1 : ∀ n, 1 ≤ p n) (lower : ℕ → ℕ) :
    letI : ∀ n, IsProbabilityMeasure (boltzmann (p n)) :=
      fun n => boltzmannProbability (p n) (hp1 n)
    ∃ m : ℕ → ℕ, StrictMono m ∧ (∀ n, lower n ≤ m n) ∧
      Tendsto (fun n => jointLaw (boltzmann (p (m n))) (cutoffPair A (ε n) (p (m n)))
        (fun T => cutoffIndex A (ε n) (p (m n)) T /
          ENNReal.ofReal ((p (m n) : ℝ) ^ (3 / 2 : ℝ)))) atTop
        (𝓝 (jointLaw μ (fun ω => fullLimitPair (ξ ω)) (fun ω => rootLifetime (ξ ω)))) := by
  let : ∀ n, IsProbabilityMeasure (boltzmann (p n)) :=
    fun n => boltzmannProbability (p n) (hp1 n)
  let : PseudoMetricSpace (ProbabilityMeasure (CadlagPath (ℝ × ℝ) × ℝ≥0∞)) :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
  exact exists_tendsto_diagonal (fun n => tendsto_cutoff_jointLaw h13 hA hξ (hε n) hp hp1)
    (tendsto_cutoffLimit_jointLaw h13 hA hξ hε hε0) lower

end PlanarMapsGrowthFragmentations.Proposition12Node
