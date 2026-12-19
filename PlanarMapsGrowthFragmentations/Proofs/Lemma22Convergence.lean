/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma22Projection
public import PlanarMapsGrowthFragmentations.Proofs.Lemma22Tail
public import PlanarMapsGrowthFragmentations.Proofs.Lemma22Height
public import PlanarMapsGrowthFragmentations.Limit.TailAtomless

/-!
# Convergence of the global tail supremum
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace PlanarMapsGrowthFragmentations.Lemma22Proof

open Lemma21Proof

private noncomputable def layer (A : PeelingAlgorithm) (p : ℕ) (T : Triangulation)
    (u : Ulam) (t : ℝ≥0) : ℝ :=
  (A.sizeAtHeight T u ⌊√(p : ℝ) * t⌋₊ : ℝ) / p

private noncomputable def layerTime (p r : ℕ) : ℝ≥0 := (r / √(p : ℝ)).toNNReal

private theorem floor_layerTime {p : ℕ} (hp : 1 ≤ p) (r : ℕ) :
    ⌊√(p : ℝ) * (layerTime p r : ℝ)⌋₊ = r := by
  have hs : 0 < √(p : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hp)
  rw [layerTime, Real.coe_toNNReal _ (div_nonneg (Nat.cast_nonneg _) hs.le)]
  rw [mul_comm, div_mul_cancel₀ _ hs.ne', Nat.floor_natCast]

private theorem discreteTail_eq {A : PeelingAlgorithm} {p : ℕ} (hp : 1 ≤ p) (k : ℕ)
    (T : Triangulation) : discreteTail A p k T = ⨆ t, mass k (fun u => layer A p T u t) := by
  apply le_antisymm
  · apply iSup_le
    intro r
    exact le_iSup_of_le (f := fun t => mass k (fun u => layer A p T u t)) (layerTime p r)
      (by simp [mass, layer, floor_layerTime hp])
  · apply iSup_le
    intro t
    exact le_iSup (fun r : ℕ => ∑' u : ↥(ulamBlock k)ᶜ,
      ENNReal.ofReal (((A.sizeAtHeight T u r : ℝ) / p) ^ 3)) ⌊√(p : ℝ) * t⌋₊

private noncomputable def heightWindow (n : ℕ) : ℝ≥0 := (n : ℝ≥0) + 2

private theorem project_aemeasurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k n : ℕ} {M : ℝ} (hM : 0 ≤ M) {x : Ω → ℝ≥0 → block n → ℝ} (hx : AEPath μ x) :
    AEMeasurable (projectedWindow k n M (heightWindow n) x) μ := by
  have hc := continuous_window_comp
    (continuous_const.min (continuous_projectedMass k n)) hM (fun _ => min_le_left _ _)
    (heightWindow n)
  exact (hc.measurable.comp_aemeasurable hx.aemeasurable_ofFun).congr <|
    hx.2.mono fun ω hω => by simp [projectedWindow, CadlagPath.coe_ofFun hω]

private theorem limit_window_tendsto {M : ℝ} (hM : 0 ≤ M) (k : ℕ)
    {z : Ulam → ℝ≥0 → ℝ}
    (hs : (∑' u, ⨆ t, ENNReal.ofReal (z u t ^ 3)) ≠ ⊤) :
    Tendsto (fun n => projectedWindow k n M (heightWindow n)
      (fun (_ : Unit) t u => z u t) ()) atTop (𝓝 (clip M (⨆ t, mass k (fun u => z u t)))) := by
  let x (n : ℕ) (_ : Unit) (t : ℝ≥0) (u : block n) := z u t
  let W n := projectedWindow k n M (heightWindow n) (x n) ()
  let X := clip M (⨆ t, mass k (fun u => z u t))
  have hW (n : ℕ) : W n ≤ X :=
    projectedWindow_le (x := x n) (y := fun _ => z) hM () fun _ _ => rfl
  change Tendsto W atTop (𝓝 X)
  apply tendsto_order.2
  refine ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun n => (hW n).trans_lt ha⟩
  by_cases ha0 : a < 0
  · exact Eventually.of_forall fun _ => ha0.trans_le (projectedWindow_nonneg (x := x _) hM ())
  let η := (X - a) / 3
  have hη : 0 < η := by dsimp [η]; linarith
  have hsmall : ENNReal.ofReal (a + η) < ENNReal.ofReal X :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < X)).2 (by dsimp [η]; linarith)
  change ENNReal.ofReal (a + η) < ENNReal.ofReal (clip M _) at hsmall
  rw [ofReal_clip] at hsmall
  obtain ⟨t, ht⟩ := lt_iSup_iff.1 (hsmall.trans_le (min_le_right _ _))
  have hmass : a + η < clip M (mass k (fun u => z u t)) := by
    have hh := lt_min (hsmall.trans_le (min_le_left _ _)) ht
    rw [← ofReal_clip] at hh
    exact lt_of_not_ge fun h => hh.not_ge (ENNReal.ofReal_le_ofReal h)
  obtain ⟨N, hN⟩ := exists_nat_ge (t : ℝ)
  have he := Generations.tendsto_ulamBlock_compl_tsum hs
  filter_upwards [eventually_ge_atTop N, he.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hη))]
    with n hn htail
  have htn : (t : ℝ) ≤ heightWindow n := by
    have hnn : (N : ℝ) ≤ n := by exact_mod_cast hn
    simp [heightWindow]
    linarith
  have hm : mass n (fun u => z u t) ≤ ENNReal.ofReal η :=
    (ENNReal.tsum_le_tsum fun _ => le_iSup _ t).trans htail.le
  have hc := (clip_mono M ((projectedMass_bounds k n (fun u => z u t)).2.trans
    (add_le_add le_rfl hm))).trans (clip_add_le hM hη.le _)
  rw [clip_ofReal hM (projectedMass_nonneg k n _)] at hc
  have hw : min M (projectedMass k n (fun u => z u t)) ≤ W n :=
    le_window_of_le (f := fun s => min M (projectedMass k n (x n () s)))
      hM (fun _ => min_le_left _ _) htn
  exact lt_of_add_lt_add_right (hmass.trans_le (hc.trans (add_le_add hw le_rfl)))

private theorem discrete_error {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (h : Lemma21Inputs Ω μ ξ)
    {A : PeelingAlgorithm} (hA : A.IsLayers) {M : ℝ} (hM : 0 ≤ M)
    (k : ℕ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => limsup (fun p =>
      boltzmann (p + 1) {T | η < dist
        (projectedWindow k n M (heightWindow n) (fun T t u => layer A (p + 1) T u t) T)
        (clip M (discreteTail A (p + 1) k T))}) atTop) atTop (𝓝 0) := by
  obtain ⟨C, _, hheight⟩ := normalized_height_tail
  have hH (n : ℕ) : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hzero : Tendsto (fun n : ℕ => ENNReal.ofReal (C / ((n : ℝ) + 1) ^ 5)) atTop (𝓝 0) := by
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 5 |>.const_mul C
    have hr : Tendsto (fun n : ℕ => C / ((n : ℝ) + 1) ^ 5) atTop (𝓝 0) := by
      simpa [div_pow, div_eq_mul_inv] using ht
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hr
  have htail := tendsto_limsup_discreteTail h hA hη
  apply tendsto_order.2
  refine ⟨fun a ha => (not_lt_of_ge bot_le ha).elim, fun a ha => ?_⟩
  obtain ⟨b, hb, c, hc, hbc⟩ := ENNReal.exists_add_lt_of_add_lt
    (show (0 : ℝ≥0∞) + 0 < a by simpa using ha)
  filter_upwards [htail.eventually (gt_mem_nhds hb), hzero.eventually (gt_mem_nhds hc)]
    with n hn hn'
  refine lt_of_le_of_lt (limsup_le_of_le (h := ?_)) hbc
  have hev := eventually_lt_of_limsup_lt hn
  have hshift : Tendsto (fun p : ℕ => p + 1) atTop atTop :=
    (tendsto_add_atTop_iff_nat 1).2 tendsto_id
  filter_upwards [hshift.eventually hev] with p hp
  let D := {T | ENNReal.ofReal η < discreteTail A (p + 1) n T}
  let B := {T : Triangulation | ((n : ℝ) + 1) * √((p + 1 : ℕ) : ℝ) ≤
    ((⨆ x, T.height x : ℕ) : ℝ)}
  have hD : boltzmann (p + 1) D < b := hp
  have hB : boltzmann (p + 1) B < c := (hheight (p + 1) (by omega) _ (hH n)).trans_lt hn'
  refine (measure_mono_ae (t := D ∪ B) ?_).trans
    ((measure_union_le D B).trans (add_le_add hD.le hB.le))
  filter_upwards [BoltzmannProbability.ae_finite_perimeter (p + 1)] with T hT herr
  by_contra hb'
  have hD' : T ∉ D := fun ht => hb' (Or.inl ht)
  have hB' : T ∉ B := fun ht => hb' (Or.inr ht)
  let x (T : Triangulation) (t : ℝ≥0) (u : block n) := layer A (p + 1) T u t
  change η < dist (projectedWindow k n M (heightWindow n) x T)
    (clip M (discreteTail A (p + 1) k T)) at herr
  rw [discreteTail_eq (by omega)] at herr
  have hw := projectedWindow_le hM (k := k) (n := n) (H := heightWindow n)
    (x := x) (y := fun T => layer A (p + 1) T) T (fun _ _ => rfl)
  let : Finite T.Dart := hT.1
  have he := clip_sup_le_projectedWindow_add hM hη.le (k := k) (n := n)
    (H := heightWindow n) (x := x) (y := fun T => layer A (p + 1) T) T (fun _ _ => rfl)
    (fun t => (le_iSup (fun t => mass n (fun u => layer A (p + 1) T u t)) t).trans
      (by simpa only [← discreteTail_eq (by omega : 1 ≤ p + 1)] using le_of_not_gt hD'))
    (fun t ht u => by
      have hh : ((⨆ x, T.height x : ℕ) : ℝ) < ((n : ℝ) + 1) * √((p + 1 : ℕ) : ℝ) :=
        lt_of_not_ge hB'
      have ht' : (heightWindow n : ℝ) < t := by exact_mod_cast ht
      rw [layer, rescaled_size_eq_zero (by omega : 1 ≤ p + 1) hh (by
        simp [heightWindow] at ht'
        linarith) u, Nat.cast_zero, zero_div])
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hw)] at herr
  linarith

private theorem clip_threshold {M δ : ℝ} (hδ : 0 ≤ δ) (hM : δ < M) (s : ℝ≥0∞) :
    δ < clip M s ↔ ENNReal.ofReal δ < s := by
  have he : δ < clip M s ↔ ENNReal.ofReal δ < ENNReal.ofReal (clip M s) := by
    constructor
    · intro h
      exact (ENNReal.ofReal_lt_ofReal_iff (hδ.trans_lt h)).2 h
    · exact fun h => lt_of_not_ge fun h' => h.not_ge (ENNReal.ofReal_le_ofReal h')
  rw [he, ofReal_clip, lt_min_iff]
  exact and_iff_right ((ENNReal.ofReal_lt_ofReal_iff (hδ.trans_lt hM)).2 hM)

private theorem clip_level {M δ : ℝ} (hδ : 0 ≤ δ) (hM : δ < M) {s : ℝ≥0∞} :
    clip M s = δ → s = ENNReal.ofReal δ := by
  intro h
  have he := ofReal_clip (M := M) s
  rw [h] at he
  have hlt : ENNReal.ofReal δ < ENNReal.ofReal M :=
    (ENNReal.ofReal_lt_ofReal_iff (hδ.trans_lt hM)).2 hM
  have hs : s < ENNReal.ofReal M := by
    by_contra! hge
    rw [min_eq_left hge] at he
    exact hlt.ne he
  rwa [min_eq_right hs.le, eq_comm] at he

private noncomputable def windowTest {Marks : Type*} [TopologicalSpace Marks] {k n : ℕ}
    {M : ℝ} (hM : 0 ≤ M) (g : ℝ →ᵇ ℝ) : (CadlagPath (block n → ℝ) × Marks) →ᵇ ℝ :=
  g.compContinuous ⟨fun q => window (heightWindow n) fun t =>
    min M (projectedMass k n (q.1 t)),
    (continuous_window_comp (continuous_const.min (continuous_projectedMass k n)) hM
      (fun _ => min_le_left _ _) (heightWindow n)).comp continuous_fst⟩

private theorem integral_windowTest {Ω Marks : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Marks] [TopologicalSpace Marks] [PolishSpace Marks] [BorelSpace Marks]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {k n : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {Y : Ω → ℝ≥0 → block n → ℝ} {S : Ω → Marks} (hY : AEPath μ Y) (hS : AEMeasurable S μ)
    (g : ℝ →ᵇ ℝ) :
    (∫ q, windowTest (k := k) (n := n) hM g q
      ∂(jointLaw μ Y S : Measure (CadlagPath (block n → ℝ) × Marks))) =
      ∫ ω, g (projectedWindow k n M (heightWindow n) Y ω) ∂μ := by
  rw [toMeasure_jointLaw, integral_map (hY.aemeasurable_pairPath hS)
    (windowTest (k := k) (n := n) (Marks := Marks) hM g).continuous.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hY.ofFun_ae_eq] with ω hω
  change g (window (heightWindow n) (fun t =>
    min M (projectedMass k n ((CadlagPath.ofFun (Y ω)) t)))) = _
  rw [hω]
  rfl

private theorem tendsto_integral_window {Ω Ω' Marks : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Marks]
    [TopologicalSpace Marks] [PolishSpace Marks] [BorelSpace Marks]
    {P : ℕ → Measure Ω} [∀ p, IsProbabilityMeasure (P p)]
    {μ : Measure Ω'} [IsProbabilityMeasure μ] {k n : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {Y : ℕ → Ω → ℝ≥0 → block n → ℝ} {Z : Ω' → ℝ≥0 → block n → ℝ}
    {S : ℕ → Ω → Marks} {R : Ω' → Marks}
    (h : TendstoInLawJoint atTop P Y S μ Z R) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun p => ∫ ω, g (projectedWindow k n M (heightWindow n) (Y p) ω) ∂P p)
      atTop (𝓝 (∫ ω, g (projectedWindow k n M (heightWindow n) Z ω) ∂μ)) := by
  have hc := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h.tendsto_jointLaw
    (windowTest (k := k) (n := n) hM g)
  rw [integral_windowTest hM h.aePath_limit h.aemeasurable_mark_limit] at hc
  exact hc.congr fun p => integral_windowTest hM (h.aePath p) (h.aemeasurable_mark p) g

set_option maxHeartbeats 600000 in
/-- The probability of crossing a positive level converges for each fixed block. -/
theorem tendsto_discreteTail_probability {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (h : Lemma22Inputs Ω μ ξ)
    {A : PeelingAlgorithm} (hA : A.IsLayers) {k : ℕ} (_hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun p => boltzmann p {T | ENNReal.ofReal δ < discreteTail A p k T}) atTop
      (𝓝 (μ {ω | ENNReal.ofReal δ < TailAtomless.tailSup (1 / 2) (2 * tTri / aTri) ξ k ω})) := by
  let M := δ + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hδM : δ < M := by dsimp [M]; linarith
  let P (p : ℕ) := boltzmann (p + 1)
  let (p : ℕ) : IsProbabilityMeasure (P p) := boltzmannProbability (p + 1) (by omega)
  let z (ω : Ω) := cellAt (1 / 2) (2 * tTri / aTri) (ξ ω)
  let X (p : ℕ) (T : Triangulation) := clip M (discreteTail A (p + 1) k T)
  let Z (ω : Ω) := clip M (TailAtomless.tailSup (1 / 2) (2 * tTri / aTri) ξ k ω)
  let X' (n p : ℕ) := projectedWindow k n M (heightWindow n)
    (fun T t u => layer A (p + 1) T u t)
  let Z' (n : ℕ) := projectedWindow k n M (heightWindow n) (fun ω t u => z ω u t)
  have hlaw (n : ℕ) : TendstoInLawJoint atTop P
      (fun p T t (u : block n) => layer A (p + 1) T u t) (fun _ _ => fun _ : block n => ())
      μ (fun ω t (u : block n) => z ω u t) (fun _ _ => ()) :=
    (h.corollary19 A hA Ω μ ξ h.driving (block n)).comp_tendsto
      ((tendsto_add_atTop_iff_nat 1).2 tendsto_id)
  have hXm (n p : ℕ) : AEMeasurable (X' n p) (P p) :=
    project_aemeasurable hM ((hlaw n).aePath p)
  have hZm (n : ℕ) : AEMeasurable (Z' n) μ :=
    project_aemeasurable hM (hlaw n).aePath_limit
  have hzconv : ∀ᵐ ω ∂μ, Tendsto (fun n => Z' n ω) atTop (𝓝 (Z ω)) := by
    filter_upwards [h.supremum_summable] with ω hw
    exact limit_window_tendsto hM k hw
  have hZ : AEMeasurable Z μ := aemeasurable_of_tendsto_metrizable_ae' hZm hzconv
  have hX (p : ℕ) : AEMeasurable (X p) (P p) := by
    apply Measurable.comp_aemeasurable (g := clip M)
      (ENNReal.measurable_toReal.comp (measurable_const.min measurable_id))
    apply AEMeasurable.iSup
    intro r
    apply AEMeasurable.tsum
    intro u
    let F : Finset Ulam := {u.1}
    let v : F := ⟨u.1, Finset.mem_singleton_self _⟩
    have hm := (((measurable_pi_apply v).comp_aemeasurable
      ((h.corollary19 A hA Ω μ ξ h.driving F).1 (p + 1) |>.1 (layerTime (p + 1) r))).pow_const 3)
    apply ENNReal.measurable_ofReal.comp_aemeasurable
    change AEMeasurable (fun T => layer A (p + 1) T u (layerTime (p + 1) r) ^ 3) (P p) at hm
    simpa only [layer, floor_layerTime (by omega : 1 ≤ p + 1)] using hm
  let Lp (p : ℕ) : ProbabilityMeasure ℝ := ProbabilityMeasure.map ⟨P p, inferInstance⟩ (X p)
  let L₀ : ProbabilityMeasure ℝ := ProbabilityMeasure.map ⟨μ, inferInstance⟩ Z
  have hLp (p : ℕ) : (Lp p : Measure ℝ) = (P p).map (X p) := rfl
  have hL₀ : (L₀ : Measure ℝ) = μ.map Z := rfl
  have hw : Tendsto Lp atTop (𝓝 L₀) := by
    rw [tendsto_iff_forall_lipschitz_integral_tendsto]
    rintro g ⟨C, hC⟩ ⟨L, hL⟩
    simp only [hLp, hL₀,
      integral_map (hX _) hL.continuous.aestronglyMeasurable,
      integral_map hZ hL.continuous.aestronglyMeasurable]
    refine tendsto_integral_of_approx (m := atTop) hX hZ (U' := X') (V' := Z')
      hXm hZm hL hC ?_ ?_ ?_
    · intro n
      let g' : ℝ →ᵇ ℝ := ⟨⟨g, hL.continuous⟩, C, hC⟩
      exact tendsto_integral_window hM (hlaw n) g'
    · exact fun η hη => discrete_error h.toLemma21Inputs hA hM k hη
    · intro η hη
      let E n := {ω | η < dist (Z' n ω) (Z ω)}
      have hm (n : ℕ) : NullMeasurableSet (E n) μ :=
        ((hZm n).dist hZ).nullMeasurable measurableSet_Ioi
      change Tendsto (fun n => μ (E n)) atTop (𝓝 0)
      simp_rw [← lintegral_indicator_one₀ (hm _)]
      rw [← lintegral_zero (μ := μ)]
      refine tendsto_lintegral_of_dominated_convergence' (fun _ => 1)
        (fun n => aemeasurable_const.indicator₀ (hm n))
        (fun n => Eventually.of_forall fun ω => indicator_le_self _ _ ω) (by simp) ?_
      filter_upwards [hzconv] with ω hω
      refine tendsto_const_nhds.congr' ((Metric.tendsto_nhds.1 hω η hη).mono fun n hn => ?_)
      have hn' : ω ∉ E n := not_lt_of_ge hn.le
      exact (indicator_of_notMem hn' _).symm
  have hn : (L₀ : Measure ℝ) (frontier (Ioi δ)) = 0 := by
    rw [frontier_Ioi, hL₀,
      Measure.map_apply_of_aemeasurable hZ (MeasurableSet.singleton _)]
    have ht : 0 < tTri :=
      div_pos (NNReal.sqrt_pos.mpr (by norm_num))
        (mul_pos (by norm_num) (NNReal.sqrt_pos.mpr NNReal.pi_pos))
    have hc : 0 < 2 * tTri / aTri := by
      apply div_pos (mul_pos (by norm_num) ht)
      unfold aTri
      positivity
    apply measure_mono_null _
      (TailAtomless.measure_tailSup_singleton_eq_zero h.driving
        (TailAtomless.restartInputs h.driving hc k) hδ)
    exact fun ω hω => clip_level hδ.le hδM (by simpa [Z] using hω)
  have hprob := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hw hn
  have hlimit : (L₀ : Measure ℝ) (Ioi δ) =
      μ {ω | ENNReal.ofReal δ < TailAtomless.tailSup (1 / 2) (2 * tTri / aTri) ξ k ω} := by
    rw [hL₀, Measure.map_apply_of_aemeasurable hZ measurableSet_Ioi]
    congr 1
    ext ω
    exact clip_threshold hδ.le hδM _
  rw [hlimit] at hprob
  apply (tendsto_add_atTop_iff_nat 1).1
  refine hprob.congr fun p => ?_
  rw [hLp, Measure.map_apply_of_aemeasurable (hX p) measurableSet_Ioi]
  change boltzmann (p + 1) _ = boltzmann (p + 1) _
  congr 1
  ext T
  exact clip_threshold hδ.le hδM _

end PlanarMapsGrowthFragmentations.Lemma22Proof
