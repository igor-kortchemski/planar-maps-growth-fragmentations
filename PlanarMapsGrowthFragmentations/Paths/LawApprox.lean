/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.LawWeak
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Converging together for `J₁`

* `tendstoInLawJoint_of_approx`: if `(Y' k n, S' k n) ⇒ (Z' k, R' k)` in `n` for every `k`, and if
  the approximations `Y' k n` of `Y n` and `Z' k` of `Z` are uniformly good on compacts in
  probability when `k` is large, then `(Y n, S n) ⇒ (Z, R)`.
* `TendstoInLawJoint.slutsky`, `TendstoInLaw.slutsky`: Slutsky's lemma.
* `TendstoInLawJoint.comp_timeChange`, `TendstoInLaw.comp_timeChange`: random time changes that
  converge to the identity do not change the limit.

All error probabilities are outer measures of sets that need not be measurable. The version
`tendstoInLawJoint_of_approx_j1Near` has the weaker error events `¬ J1Near T η`.
-/

@[expose] public section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal BoundedContinuousFunction Uniformity

namespace PlanarMapsGrowthFragmentations

/-! ## Converging together in a metric space -/

section Abstract

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The expectations of a bounded Lipschitz function at two random points differ by at most a
multiple of the probability that they are far apart. -/
theorem abs_integral_sub_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {φ : X → ℝ} {L : ℝ≥0} {C : ℝ} (hL : LipschitzWith L φ)
    (hC : ∀ x y, dist (φ x) (φ y) ≤ C) {A B : Ω → X} (hA : AEMeasurable A μ)
    (hB : AEMeasurable B μ) {ε : ℝ} (hε : 0 ≤ ε) :
    |∫ ω, φ (A ω) ∂μ - ∫ ω, φ (B ω) ∂μ| ≤ L * ε + C * (μ {ω | ε < dist (A ω) (B ω)}).toReal := by
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  have hC0 : 0 ≤ C := dist_nonneg.trans (hC (A ω₀) (A ω₀))
  have hint {D : Ω → X} (hD : AEMeasurable D μ) : Integrable (fun ω => φ (D ω)) μ := by
    refine Integrable.of_bound (hL.continuous.measurable.comp_aemeasurable hD).aestronglyMeasurable
      (|φ (A ω₀)| + C) (Eventually.of_forall fun ω => ?_)
    have h := hC (D ω) (A ω₀)
    rw [Real.dist_eq] at h
    rw [Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (φ (D ω)) (φ (A ω₀))]
  let s := toMeasurable μ {ω | ε < dist (A ω) (B ω)}
  have hs : MeasurableSet s := measurableSet_toMeasurable _ _
  have hg : Integrable (fun ω => L * ε + s.indicator (fun _ => C) ω) μ :=
    (integrable_const _).add ((integrable_const C).indicator hs)
  have hle (ω : Ω) : ‖φ (A ω) - φ (B ω)‖ ≤ L * ε + s.indicator (fun _ => C) ω := by
    rw [← dist_eq_norm]
    by_cases hω : ε < dist (A ω) (B ω)
    · have hωs : ω ∈ s := subset_toMeasurable μ {ω | ε < dist (A ω) (B ω)} hω
      rw [indicator_of_mem hωs]
      exact (hC _ _).trans (le_add_of_nonneg_left (by positivity))
    · have h₁ : 0 ≤ s.indicator (fun _ => C) ω := indicator_nonneg (fun _ _ => hC0) ω
      have h₂ : (L : ℝ) * dist (A ω) (B ω) ≤ L * ε :=
        mul_le_mul_of_nonneg_left (not_lt.1 hω) L.2
      linarith [hL.dist_le_mul (A ω) (B ω)]
  rw [← integral_sub (hint hA) (hint hB), ← Real.norm_eq_abs]
  calc ‖∫ ω, φ (A ω) - φ (B ω) ∂μ‖ ≤ ∫ ω, L * ε + s.indicator (fun _ => C) ω ∂μ :=
        norm_integral_le_of_norm_le hg (Eventually.of_forall hle)
    _ = L * ε + C * (μ {ω | ε < dist (A ω) (B ω)}).toReal := by
        rw [integral_add (integrable_const _) ((integrable_const C).indicator hs),
          integral_indicator_const C hs, measureReal_def, measure_toMeasurable]
        simp [mul_comm]

variable {ι κ : Type*} {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω' : Type*}
  [MeasurableSpace Ω'] {l : Filter ι} {m : Filter κ} [m.NeBot] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {ν : Measure Ω'} [IsProbabilityMeasure ν]
  {U : ∀ n, Ω n → X} {V : Ω' → X} {U' : κ → ∀ n, Ω n → X} {V' : κ → Ω' → X}

/-- Converging together, for the expectation of one bounded Lipschitz function. -/
theorem tendsto_integral_of_approx (hU : ∀ n, AEMeasurable (U n) (μ n)) (hV : AEMeasurable V ν)
    (hU' : ∀ k n, AEMeasurable (U' k n) (μ n)) (hV' : ∀ k, AEMeasurable (V' k) ν)
    {φ : X → ℝ} {L : ℝ≥0} {C : ℝ} (hL : LipschitzWith L φ) (hC : ∀ x y, dist (φ x) (φ y) ≤ C)
    (hconv : ∀ k, Tendsto (fun n => ∫ ω, φ (U' k n ω) ∂μ n) l (𝓝 (∫ ω, φ (V' k ω) ∂ν)))
    (herr : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun k => limsup (fun n => μ n {ω | ε < dist (U' k n ω) (U n ω)}) l) m (𝓝 0))
    (herr' : ∀ ε : ℝ, 0 < ε → Tendsto (fun k => ν {ω | ε < dist (V' k ω) (V ω)}) m (𝓝 0)) :
    Tendsto (fun n => ∫ ω, φ (U n ω) ∂μ n) l (𝓝 (∫ ω, φ (V ω) ∂ν)) := by
  obtain ⟨ω₀⟩ : Nonempty Ω' := nonempty_of_isProbabilityMeasure ν
  have hC0 : 0 ≤ C := dist_nonneg.trans (hC (V ω₀) (V ω₀))
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let ε : ℝ := δ / (8 * (L + 1))
  have hε : 0 < ε := by positivity
  have hLε : L * ε ≤ δ / 8 := by
    have h : (L + 1 : ℝ) * ε = δ / 8 := by
      simp only [ε]
      field_simp
    nlinarith
  let α : ℝ := δ / (8 * (C + 1))
  have hα : 0 < α := by positivity
  have hCα {p : ℝ≥0∞} (hp : p < ENNReal.ofReal α) : C * p.toReal ≤ δ / 8 := by
    have h₁ : p.toReal ≤ α := ENNReal.toReal_le_of_le_ofReal hα.le hp.le
    have h₂ : (C + 1) * α = δ / 8 := by
      simp only [α]
      field_simp
    nlinarith [mul_le_mul_of_nonneg_left h₁ hC0]
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal α := ENNReal.ofReal_pos.2 hα
  obtain ⟨k, hk, hk'⟩ := (((herr ε hε).eventually (gt_mem_nhds hpos)).and
    ((herr' ε hε).eventually (gt_mem_nhds hpos))).exists
  filter_upwards [eventually_lt_of_limsup_lt hk,
    Metric.tendsto_nhds.1 (hconv k) (δ / 4) (by positivity)] with n hn hnk
  have e₁ := (abs_integral_sub_integral_le hL hC (hU' k n) (hU n) hε.le).trans
    (add_le_add hLε (hCα hn))
  have e₂ := (abs_integral_sub_integral_le hL hC (hV' k) hV hε.le).trans
    (add_le_add hLε (hCα hk'))
  rw [Real.dist_eq] at hnk ⊢
  rw [abs_lt] at hnk ⊢
  rw [abs_le] at e₁ e₂
  constructor <;> linarith [e₁.1, e₁.2, e₂.1, e₂.2, hnk.1, hnk.2]

end Abstract

/-! ## The metric on paths and marks -/

private theorem limsup_add_le_add {ι : Type*} {l : Filter ι} (u v : ι → ℝ≥0∞) :
    limsup (fun n => u n + v n) l ≤ limsup u l + limsup v l := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin => ?_
  obtain ⟨h₁, h₂⟩ := ENNReal.add_lt_top.1 hfin
  have hε2 : ((ε / 2 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simpa using hε.ne'
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_lt_of_limsup_lt (ENNReal.lt_add_right h₁.ne hε2),
    eventually_lt_of_limsup_lt (ENNReal.lt_add_right h₂.ne hε2)] with n a b
  refine (add_le_add a.le b.le).trans (le_of_eq ?_)
  rw [add_add_add_comm, ← ENNReal.coe_add, add_halves]

private theorem limsup_eq_zero_of_tendsto{ι : Type*} {l : Filter ι} {u : ι → ℝ≥0∞}
    (h : Tendsto u l (𝓝 0)) : limsup u l = 0 := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  · exact h.limsup_eq

/-- One scale for the paths and the marks: far apart pairs come from paths that are not `J1Near` or
from marks that are far apart. -/
private theorem exists_scale {E M ρ : Type*} [MetricSpace E] [MetricSpace M] [PseudoMetricSpace ρ]
    {i : CadlagPath E × M → ρ} (hi : UniformContinuous i) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : ℝ≥0) (η : ℝ), 0 < η ∧ ∀ (f g : CadlagPath E) (x y : M), J1Near T η f g →
      dist x y ≤ η → dist (i (f, x)) (i (g, y)) < ε := by
  have h := mem_map.1 (hi (Metric.dist_mem_uniformity hε))
  rw [uniformity_prod] at h
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_inf_iff_superset.1 h
  obtain ⟨U', hU', hUU'⟩ := hU
  obtain ⟨V', hV', hVV'⟩ := hV
  obtain ⟨p, hp, h₁⟩ := CadlagPath.hasBasis_uniformity.mem_iff.1 hU'
  obtain ⟨η, hη, h₂⟩ := Metric.mem_uniformity_dist.1 hV'
  refine ⟨p.1, min p.2 (η / 2), lt_min hp (half_pos hη), fun f g x y hfg hxy => ?_⟩
  refine hUV (show ((f, x), (g, y)) ∈ U ∩ V from ⟨hUU' ?_, hVV' ?_⟩)
  · exact h₁ (J1Near.mono hfg le_rfl (min_le_left _ _))
  · exact h₂ ((hxy.trans (min_le_right _ _)).trans_lt (half_lt_self hη))

private theorem measure_far_le {E M Ω : Type*} [MetricSpace E] [MetricSpace M]
    [PseudoMetricSpace (CadlagPath E × M)] [MeasurableSpace Ω] {T : ℝ≥0} {η ε : ℝ}
    (h : ∀ (f g : CadlagPath E) (x y : M), J1Near T η f g → dist x y ≤ η →
      dist (f, x) (g, y) < ε) (P : Measure Ω) {A B : Ω → ℝ≥0 → E} (a b : Ω → M)
    (hA : ∀ᵐ ω ∂P, IsCadlag (A ω)) (hB : ∀ᵐ ω ∂P, IsCadlag (B ω)) :
    P {ω | ε < dist (pairPath A a ω) (pairPath B b ω)} ≤
      P {ω | ¬ J1Near T η (A ω) (B ω)} + P {ω | η < dist (a ω) (b ω)} := by
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [hA, hB] with ω h₁ h₂ hω
  by_contra hnot
  simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_lt] at hnot
  refine lt_asymm (show ε < dist (pairPath A a ω) (pairPath B b ω) from hω) (h _ _ _ _ ?_ hnot.2)
  rw [CadlagPath.coe_ofFun h₁, CadlagPath.coe_ofFun h₂]
  exact hnot.1

private theorem integral_jointLaw {E M Ω : Type*} [MetricSpace E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace M]
    [PolishSpace M] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Ω → ℝ≥0 → E} {a : Ω → M} (hA : AEPath P A)
    (ha : AEMeasurable a P) {φ : CadlagPath E × M → ℝ} (hφ : Continuous φ) :
    ∫ x, φ x ∂(jointLaw P A a : Measure (CadlagPath E × M)) = ∫ ω, φ (pairPath A a ω) ∂P := by
  rw [toMeasure_jointLaw, integral_map (hA.aemeasurable_pairPath ha) hφ.aestronglyMeasurable]

section Approx

variable {E M ι κ : Type*} [MetricSpace E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
  [MeasurableSpace E] [BorelSpace E] [MetricSpace M] [CompleteSpace M]
  [TopologicalSpace.SeparableSpace M] [MeasurableSpace M] [BorelSpace M]
  {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω' : Type*} [MeasurableSpace Ω']
  {l : Filter ι} [l.IsCountablyGenerated] {m : Filter κ} [m.NeBot] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {ν : Measure Ω'} [IsProbabilityMeasure ν]
  {Y : ∀ n, Ω n → ℝ≥0 → E} {S : ∀ n, Ω n → M} {Z : Ω' → ℝ≥0 → E} {R : Ω' → M}
  {Y' : κ → ∀ n, Ω n → ℝ≥0 → E} {S' : κ → ∀ n, Ω n → M} {Z' : κ → Ω' → ℝ≥0 → E} {R' : κ → Ω' → M}

/-- **Converging together**, with the errors on the paths measured by `J1Near`. -/
theorem tendstoInLawJoint_of_approx_j1Near (hY : ∀ n, AEPath (μ n) (Y n))
    (hS : ∀ n, AEMeasurable (S n) (μ n)) (hZ : AEPath ν Z) (hR : AEMeasurable R ν)
    (hconv : ∀ k, TendstoInLawJoint l μ (Y' k) (S' k) ν (Z' k) (R' k))
    (herrY : ∀ (T : ℝ≥0) (η : ℝ), 0 < η → Tendsto
      (fun k => limsup (fun n => μ n {ω | ¬ J1Near T η (Y' k n ω) (Y n ω)}) l) m (𝓝 0))
    (herrS : ∀ η : ℝ, 0 < η → Tendsto
      (fun k => limsup (fun n => μ n {ω | η < dist (S' k n ω) (S n ω)}) l) m (𝓝 0))
    (herrZ : ∀ (T : ℝ≥0) (η : ℝ), 0 < η →
      Tendsto (fun k => ν {ω | ¬ J1Near T η (Z' k ω) (Z ω)}) m (𝓝 0))
    (herrR : ∀ η : ℝ, 0 < η → Tendsto (fun k => ν {ω | η < dist (R' k ω) (R ω)}) m (𝓝 0)) :
    TendstoInLawJoint l μ Y S ν Z R := by
  let _ : MetricSpace (CadlagPath E) := UniformSpace.metricSpace _
  rw [tendstoInLawJoint_iff_tendsto hY hS hZ hR, tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro φ ⟨C, hC⟩ ⟨L, hL⟩
  rw [integral_jointLaw hZ hR hL.continuous]
  simp only [integral_jointLaw (hY _) (hS _) hL.continuous]
  refine tendsto_integral_of_approx (m := m) (U' := fun k n => pairPath (Y' k n) (S' k n))
    (V' := fun k => pairPath (Z' k) (R' k)) (fun n => (hY n).aemeasurable_pairPath (hS n))
    (hZ.aemeasurable_pairPath hR)
    (fun k n => ((hconv k).aePath n).aemeasurable_pairPath ((hconv k).aemeasurable_mark n))
    (fun k => (hconv k).aePath_limit.aemeasurable_pairPath (hconv k).aemeasurable_mark_limit)
    hL hC (fun k => ?_) (fun ε hε => ?_) fun ε hε => ?_
  · have h := tendsto_iff_forall_lipschitz_integral_tendsto.1 (hconv k).tendsto_jointLaw φ ⟨C, hC⟩
      ⟨L, hL⟩
    rw [integral_jointLaw (hconv k).aePath_limit (hconv k).aemeasurable_mark_limit
      hL.continuous] at h
    simpa only [integral_jointLaw ((hconv k).aePath _) ((hconv k).aemeasurable_mark _)
      hL.continuous] using h
  · obtain ⟨T, η, hη, h⟩ := exists_scale (E := E) (M := M) uniformContinuous_id hε
    have hsum := (herrY T η hη).add (herrS η hη)
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
      fun k => ?_
    exact (limsup_le_limsup (Eventually.of_forall fun n =>
      measure_far_le h (μ n) _ _ ((hconv k).aePath n).2 (hY n).2)).trans (limsup_add_le_add _ _)
  · obtain ⟨T, η, hη, h⟩ := exists_scale (E := E) (M := M) uniformContinuous_id hε
    have hsum := (herrZ T η hη).add (herrR η hη)
    rw [add_zero] at hsum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
      fun k => measure_far_le h ν _ _ (hconv k).aePath_limit.2 hZ.2

omit [CompleteSpace E] [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E] in
private theorem setOf_not_j1Near_subset {Ω : Type*} {A B : Ω → ℝ≥0 → E} {T : ℝ≥0} {η : ℝ}
    (hη : 0 < η) : {ω | ¬ J1Near T η (A ω) (B ω)} ⊆ {ω | ∃ t ≤ T, η < dist (A ω t) (B ω t)} := by
  intro ω hω
  by_contra h
  simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at h
  exact hω (J1Near.of_dist_le hη.le h)

/-- **Converging together.** For every `k` the approximations `(Y' k n, S' k n)` converge in law to
`(Z' k, R' k)`. If, when `k` is large, they are close to `(Y n, S n)`, uniformly on every `[0, T]`
and with a probability that tends to `1` uniformly in `n` large, and `(Z' k, R' k)` is close to
`(Z, R)`, then `(Y n, S n)` converges in law to `(Z, R)`. -/
theorem tendstoInLawJoint_of_approx (hY : ∀ n, AEPath (μ n) (Y n))
    (hS : ∀ n, AEMeasurable (S n) (μ n)) (hZ : AEPath ν Z) (hR : AEMeasurable R ν)
    (hconv : ∀ k, TendstoInLawJoint l μ (Y' k) (S' k) ν (Z' k) (R' k))
    (herrY : ∀ (T : ℝ≥0) (η : ℝ), 0 < η → Tendsto (fun k => limsup
      (fun n => μ n {ω | ∃ t ≤ T, η < dist (Y' k n ω t) (Y n ω t)}) l) m (𝓝 0))
    (herrS : ∀ η : ℝ, 0 < η → Tendsto
      (fun k => limsup (fun n => μ n {ω | η < dist (S' k n ω) (S n ω)}) l) m (𝓝 0))
    (herrZ : ∀ (T : ℝ≥0) (η : ℝ), 0 < η →
      Tendsto (fun k => ν {ω | ∃ t ≤ T, η < dist (Z' k ω t) (Z ω t)}) m (𝓝 0))
    (herrR : ∀ η : ℝ, 0 < η → Tendsto (fun k => ν {ω | η < dist (R' k ω) (R ω)}) m (𝓝 0)) :
    TendstoInLawJoint l μ Y S ν Z R := by
  refine tendstoInLawJoint_of_approx_j1Near hY hS hZ hR hconv (fun T η hη => ?_) herrS
    (fun T η hη => ?_) herrR
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (herrY T η hη)
      (fun _ => zero_le) fun k => limsup_le_limsup (Eventually.of_forall fun n =>
        measure_mono (setOf_not_j1Near_subset hη))
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (herrZ T η hη)
      (fun _ => zero_le) fun k => measure_mono (setOf_not_j1Near_subset hη)

/-! ## Slutsky's lemma -/

variable {Y₁ : ∀ n, Ω n → ℝ≥0 → E} {S₁ : ∀ n, Ω n → M}

/-- Slutsky's lemma, with the errors on the paths measured by `J1Near`. -/
theorem TendstoInLawJoint.slutsky_j1Near (h : TendstoInLawJoint l μ Y S ν Z R)
    (hY₁ : ∀ n, AEPath (μ n) (Y₁ n)) (hS₁ : ∀ n, AEMeasurable (S₁ n) (μ n))
    (herrY : ∀ (T : ℝ≥0) (η : ℝ), 0 < η →
      Tendsto (fun n => μ n {ω | ¬ J1Near T η (Y n ω) (Y₁ n ω)}) l (𝓝 0))
    (herrS : ∀ η : ℝ, 0 < η → Tendsto (fun n => μ n {ω | η < dist (S n ω) (S₁ n ω)}) l (𝓝 0)) :
    TendstoInLawJoint l μ Y₁ S₁ ν Z R := by
  refine tendstoInLawJoint_of_approx_j1Near (m := pure ()) hY₁ hS₁ h.aePath_limit
    h.aemeasurable_mark_limit (fun _ => h) (fun T η hη => ?_) (fun η hη => ?_) (fun T η hη => ?_)
    fun η hη => ?_
  · simp only [limsup_eq_zero_of_tendsto (herrY T η hη)]
    exact tendsto_const_nhds
  · simp only [limsup_eq_zero_of_tendsto (herrS η hη)]
    exact tendsto_const_nhds
  · simp only [J1Near.refl _ hη.le, not_true_eq_false, ofPred_false, measure_empty]
    exact tendsto_const_nhds
  · simp only [dist_self, not_lt.2 hη.le, ofPred_false, measure_empty]
    exact tendsto_const_nhds

/-- **Slutsky's lemma**, jointly with marks: random paths and marks that are close in probability,
uniformly on compacts, to others that converge in law, converge to the same limit. -/
theorem TendstoInLawJoint.slutsky (h : TendstoInLawJoint l μ Y S ν Z R)
    (hY₁ : ∀ n, AEPath (μ n) (Y₁ n)) (hS₁ : ∀ n, AEMeasurable (S₁ n) (μ n))
    (herrY : ∀ (T : ℝ≥0) (η : ℝ), 0 < η →
      Tendsto (fun n => μ n {ω | ∃ t ≤ T, η < dist (Y n ω t) (Y₁ n ω t)}) l (𝓝 0))
    (herrS : ∀ η : ℝ, 0 < η → Tendsto (fun n => μ n {ω | η < dist (S n ω) (S₁ n ω)}) l (𝓝 0)) :
    TendstoInLawJoint l μ Y₁ S₁ ν Z R :=
  h.slutsky_j1Near hY₁ hS₁ (fun T η hη => tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (herrY T η hη) (fun _ => zero_le) fun _ =>
      measure_mono (setOf_not_j1Near_subset hη)) herrS

omit [MetricSpace M] [CompleteSpace M] [TopologicalSpace.SeparableSpace M] [BorelSpace M]
  [MeasurableSpace M] in
/-- **Slutsky's lemma** for random paths. -/
theorem TendstoInLaw.slutsky (h : TendstoInLaw l μ Y ν Z) (hY₁ : ∀ n, AEPath (μ n) (Y₁ n))
    (herrY : ∀ (T : ℝ≥0) (η : ℝ), 0 < η →
      Tendsto (fun n => μ n {ω | ∃ t ≤ T, η < dist (Y n ω t) (Y₁ n ω t)}) l (𝓝 0)) :
    TendstoInLaw l μ Y₁ ν Z :=
  TendstoInLawJoint.slutsky h hY₁ (fun _ => aemeasurable_const) herrY fun η hη => by
    simp only [dist_self, not_lt.2 hη.le, ofPred_false, measure_empty]
    exact tendsto_const_nhds

end Approx

/-! ## Random time changes -/

section TimeChange

variable {E : Type*} [MetricSpace E] [TopologicalSpace.SeparableSpace E] [MeasurableSpace E]
  [BorelSpace E]

/-- The evaluation is jointly measurable in the path and the time. -/
theorem CadlagPath.measurable_eval₂ : Measurable fun p : CadlagPath E × ℝ≥0 => p.1 p.2 := by
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) (p : CadlagPath E × ℝ≥0) =>
    extend (n : ℝ≥0) (restrict (n : ℝ≥0) p.1) p.2) (fun n => ?_) (tendsto_pi_nhds.2 fun p => ?_)
  · have hc : Measurable (clampTime (n : ℝ≥0)) := (continuous_clampTime _).measurable
    exact BGW.Skorokhod.measurable_eval₂.comp
      (((measurable_restrict _).comp measurable_fst).prodMk (hc.comp measurable_snd))
  · obtain ⟨k, hk⟩ := exists_nat_ge p.2
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (extend_restrict_apply p.1 (hk.trans (by exact_mod_cast hn))).symm

variable [CompleteSpace E]

/-- A random path at a random time is a.e. measurable. -/
theorem AEPath.aemeasurable_eval {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℝ≥0 → E} (hY : AEPath μ Y) {τ : Ω → ℝ≥0} (hτ : AEMeasurable τ μ) :
    AEMeasurable (fun ω => Y ω (τ ω)) μ := by
  refine (CadlagPath.measurable_eval₂.comp_aemeasurable
    (hY.aemeasurable_ofFun.prodMk hτ)).congr ?_
  filter_upwards [hY.ofFun_ae_eq] with ω hω
  exact congrFun hω _

/-- A random path after a random time change is a random path. -/
theorem AEPath.comp_timeChange {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℝ≥0 → E} (hY : AEPath μ Y) {c : Ω → ℝ≥0 ≃o ℝ≥0}
    (hc : ∀ t, AEMeasurable (fun ω => c ω t) μ) : AEPath μ fun ω t => Y ω (c ω t) :=
  ⟨fun t => hY.aemeasurable_eval (hc t), hY.2.mono fun ω hω =>
    isCadlag_comp_monotone hω (c ω).continuous (c ω).monotone⟩

variable {M ι : Type*} [MetricSpace M] [CompleteSpace M]
  [TopologicalSpace.SeparableSpace M] [MeasurableSpace M] [BorelSpace M]
  {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω' : Type*} [MeasurableSpace Ω']
  {l : Filter ι} [l.IsCountablyGenerated] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {ν : Measure Ω'} [IsProbabilityMeasure ν]
  {Y : ∀ n, Ω n → ℝ≥0 → E} {S : ∀ n, Ω n → M} {Z : Ω' → ℝ≥0 → E} {R : Ω' → M}
  {c : ∀ n, Ω n → ℝ≥0 ≃o ℝ≥0}

/-- **Random time changes.** If the random increasing bijections `c n` converge to the identity,
uniformly on compacts in probability, then `Y n ∘ c n` has the same limit in law as `Y n`, jointly
with the marks. -/
theorem TendstoInLawJoint.comp_timeChange (h : TendstoInLawJoint l μ Y S ν Z R)
    (hcm : ∀ n t, AEMeasurable (fun ω => c n ω t) (μ n))
    (hc : ∀ (T : ℝ≥0) (η : ℝ), 0 < η →
      Tendsto (fun n => μ n {ω | ∃ t ≤ T, η < dist (c n ω t) t}) l (𝓝 0)) :
    TendstoInLawJoint l μ (fun n ω t => Y n ω (c n ω t)) S ν Z R := by
  refine h.slutsky_j1Near (fun n => (h.aePath n).comp_timeChange (hcm n)) h.aemeasurable_mark
    (fun T η hη => ?_) fun η hη => ?_
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hc T η hη)
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    by_contra hnot
    simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at hnot
    exact hω (J1Near.of_local (c n ω) hnot fun t _ => by simpa using hη.le)
  · simp only [dist_self, not_lt.2 hη.le, ofPred_false, measure_empty]
    exact tendsto_const_nhds

omit [MetricSpace M] [CompleteSpace M] [TopologicalSpace.SeparableSpace M] [BorelSpace M]
  [MeasurableSpace M] in
/-- **Random time changes**, without marks. -/
theorem TendstoInLaw.comp_timeChange (h : TendstoInLaw l μ Y ν Z)
    (hcm : ∀ n t, AEMeasurable (fun ω => c n ω t) (μ n))
    (hc : ∀ (T : ℝ≥0) (η : ℝ), 0 < η →
      Tendsto (fun n => μ n {ω | ∃ t ≤ T, η < dist (c n ω t) t}) l (𝓝 0)) :
    TendstoInLaw l μ (fun n ω t => Y n ω (c n ω t)) ν Z :=
  TendstoInLawJoint.comp_timeChange h hcm hc

end TimeChange

end PlanarMapsGrowthFragmentations
