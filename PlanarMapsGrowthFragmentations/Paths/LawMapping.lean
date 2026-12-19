/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.LawApprox
public import BGW.Probability.WeakConvergence
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Continuous mapping for `TendstoInLawJoint`

`J1ContinuousAt Φ f x` is the sequential continuity of `Φ` at the path `f` and the mark `x`, along
càdlàg paths. Let `(Y n, S n) ⇒ (Z, R)`.

* `TendstoInLawJoint.tendsto_integral`: convergence of the expectations of a bounded functional
  that is almost surely continuous at `(Z, R)`.
* `TendstoInLawJoint.tendsto_integral_comp`: convergence in law of `Φ (Y n, S n)`, for `Φ` with
  values in a topological space (for instance `ℝ`).
* `TendstoInLawJoint.map`: convergence in law of `Ψ (Y n, S n)`, for `Ψ` with values in paths and
  marks.

Special cases: `TendstoInLawJoint.postcomp` and `TendstoInLaw.postcomp` (continuous maps of the
values), `TendstoInLawJoint.postcomp_mark` (continuous maps of the values and of the mark),
`TendstoInLawJoint.map_mark`, `TendstoInLawJoint.prodMk_const` (marks that converge in probability
to a constant), `TendstoInLawJoint.const_smul` and `TendstoInLaw.const_smul` (multiplication by
`a n → b`), `TendstoInLawFamily.coord`, `TendstoInLawFamily.tendsto_integral_marks`, and
`TendstoInLawJoint.tendsto_integral_eval` (values at a time of continuity of the limit).
-/

@[expose] public section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal BoundedContinuousFunction Uniformity

namespace PlanarMapsGrowthFragmentations

/-- Sequential continuity of `Φ` at `(f, x)`, for `J₁` and along càdlàg paths. -/
def J1ContinuousAt {E M W : Type*} [PseudoMetricSpace E] [TopologicalSpace M] [TopologicalSpace W]
    (Φ : (ℝ≥0 → E) × M → W) (f : ℝ≥0 → E) (x : M) : Prop :=
  ∀ (u : ℕ → ℝ≥0 → E) (y : ℕ → M), (∀ n, IsCadlag (u n)) → J1Tendsto u f →
    Tendsto y atTop (𝓝 x) → Tendsto (fun n => Φ (u n, y n)) atTop (𝓝 (Φ (f, x)))

theorem J1ContinuousAt.continuousAt {E M W : Type*} [MetricSpace E] [TopologicalSpace M]
    [FirstCountableTopology M] [TopologicalSpace W] {Φ : (ℝ≥0 → E) × M → W} {f : CadlagPath E}
    {x : M} (h : J1ContinuousAt Φ f x) :
    ContinuousAt (fun p : CadlagPath E × M => Φ (⇑p.1, p.2)) (f, x) := by
  refine tendsto_of_seq_tendsto fun u hu => ?_
  exact h _ _ (fun n => (u n).1.isCadlag)
    (CadlagPath.tendsto_nhds_iff_j1Tendsto.1 ((continuous_fst.tendsto (f, x)).comp hu))
    ((continuous_snd.tendsto (f, x)).comp hu)

/-! ## Measurable functionals of a random path and a mark -/

section Functional

variable {E M Ω β : Type*} [MetricSpace E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [MeasurableSpace Ω] [MeasurableSpace β]
  {P : Measure Ω} {A : Ω → ℝ≥0 → E} {a : Ω → M}

/-- A functional that is measurable on càdlàg paths gives an a.e. measurable random element. -/
theorem AEPath.aemeasurable_comp (hA : AEPath P A) (ha : AEMeasurable a P)
    {Φ : (ℝ≥0 → E) × M → β} (hm : Measurable fun p : CadlagPath E × M => Φ (⇑p.1, p.2)) :
    AEMeasurable (fun ω => Φ (A ω, a ω)) P := by
  refine (hm.comp_aemeasurable (hA.aemeasurable_pairPath ha)).congr ?_
  filter_upwards [hA.ofFun_ae_eq] with ω hω
  exact congrArg (fun f => Φ (f, a ω)) hω

/-- The expectation of a functional that is measurable on càdlàg paths depends only on the law on
`CadlagPath E × M`. -/
theorem AEPath.integral_map_pairPath (hA : AEPath P A) (ha : AEMeasurable a P)
    {Φ : (ℝ≥0 → E) × M → ℝ} (hm : Measurable fun p : CadlagPath E × M => Φ (⇑p.1, p.2)) :
    ∫ p, Φ (⇑p.1, p.2) ∂(P.map (pairPath A a)) = ∫ ω, Φ (A ω, a ω) ∂P := by
  rw [integral_map (hA.aemeasurable_pairPath ha) hm.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [hA.ofFun_ae_eq] with ω hω
  exact congrArg (fun f => Φ (f, a ω)) hω

private theorem integral_clamp [TopologicalSpace M] [BorelSpace M] [IsProbabilityMeasure P]
    (hA : AEPath P A) (ha : AEMeasurable a P) {Φ : (ℝ≥0 → E) × M → ℝ}
    (hm : Measurable fun p : CadlagPath E × M => Φ (⇑p.1, p.2)) {C : ℝ}
    (hb : ∀ f x, IsCadlag f → |Φ (f, x)| ≤ C) {g : ℝ →ᵇ ℝ} (hg : ∀ x, |x| ≤ C → g x = x) :
    ∫ x, g x ∂(((jointLaw P A a).map fun p => Φ (⇑p.1, p.2) : ProbabilityMeasure ℝ) : Measure ℝ) =
      ∫ ω, Φ (A ω, a ω) ∂P := by
  rw [ProbabilityMeasure.toMeasure_map, toMeasure_jointLaw,
    integral_map hm.aemeasurable g.continuous.aestronglyMeasurable,
    ← hA.integral_map_pairPath ha hm]
  exact integral_congr_ae (Eventually.of_forall fun p => hg _ (hb _ _ p.1.isCadlag))

end Functional

/-! ## The continuous mapping theorem -/

section Mapping

variable {E M ι : Type*} [MetricSpace E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace M] [PolishSpace M] [MeasurableSpace M]
  [BorelSpace M] {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω' : Type*} [MeasurableSpace Ω']
  {l : Filter ι} [l.IsCountablyGenerated] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {ν : Measure Ω'} [IsProbabilityMeasure ν]
  {Y : ∀ n, Ω n → ℝ≥0 → E} {S : ∀ n, Ω n → M} {Z : Ω' → ℝ≥0 → E} {R : Ω' → M}

/-- **Continuous mapping for expectations.** The functional `Φ` is measurable and bounded on
càdlàg paths, and continuous at almost every point of the limit. -/
theorem TendstoInLawJoint.tendsto_integral (h : TendstoInLawJoint l μ Y S ν Z R)
    {Φ : (ℝ≥0 → E) × M → ℝ} (hm : Measurable fun p : CadlagPath E × M => Φ (⇑p.1, p.2))
    {C : ℝ} (hb : ∀ f x, IsCadlag f → |Φ (f, x)| ≤ C)
    (hc : ∀ᵐ ω ∂ν, J1ContinuousAt Φ (Z ω) (R ω)) :
    Tendsto (fun n => ∫ ω, Φ (Y n ω, S n ω) ∂μ n) l (𝓝 (∫ ω, Φ (Z ω, R ω) ∂ν)) := by
  let _ : PseudoMetricSpace (CadlagPath E × M) :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
  let F : CadlagPath E × M → ℝ := fun p => Φ (⇑p.1, p.2)
  have hF : ∀ᵐ p ∂(jointLaw ν Z R : Measure (CadlagPath E × M)), ContinuousAt F p := by
    rw [toMeasure_jointLaw, ae_map_iff (h.aePath_limit.aemeasurable_pairPath
      h.aemeasurable_mark_limit) (IsGδ.setOfPred_continuousAt F).measurableSet]
    filter_upwards [hc, h.aePath_limit.ofFun_ae_eq] with ω hω hZ
    rw [← hZ] at hω
    exact hω.continuousAt
  have hlim := BGW.Probability.tendsto_map_of_ae_continuousAt h.tendsto_jointLaw
    (fun _ => hm.aemeasurable) hF
  let g : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (fun x => max (-|C|) (min |C| x)) (by fun_prop) |C|
    fun x => abs_le.2 ⟨le_max_left _ _, max_le (by linarith [abs_nonneg C]) (min_le_left _ _)⟩
  have hg (x : ℝ) (hx : |x| ≤ C) : g x = x := by
    have hx' := abs_le.1 (hx.trans (le_abs_self C))
    change max (-|C|) (min |C| x) = x
    rw [min_eq_right hx'.2, max_eq_right hx'.1]
  have := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim g
  rw [integral_clamp h.aePath_limit h.aemeasurable_mark_limit hm hb hg] at this
  exact this.congr fun n => integral_clamp (h.aePath n) (h.aemeasurable_mark n) hm hb hg

/-- **Continuous mapping for functionals with values in a topological space** `W`: the laws of
`Φ (Y n, S n)` converge weakly to the law of `Φ (Z, R)`. -/
theorem TendstoInLawJoint.tendsto_integral_comp {W : Type*} [TopologicalSpace W]
    [MeasurableSpace W] [OpensMeasurableSpace W] (h : TendstoInLawJoint l μ Y S ν Z R)
    {Φ : (ℝ≥0 → E) × M → W} (hm : Measurable fun p : CadlagPath E × M => Φ (⇑p.1, p.2))
    (hc : ∀ᵐ ω ∂ν, J1ContinuousAt Φ (Z ω) (R ω)) (g : W →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, g (Φ (Y n ω, S n ω)) ∂μ n) l (𝓝 (∫ ω, g (Φ (Z ω, R ω)) ∂ν)) :=
  h.tendsto_integral (Φ := fun z => g (Φ z)) (g.continuous.measurable.comp hm)
    (fun _ _ _ => g.norm_coe_le_norm _)
    (hc.mono fun _ hω u y hu huf hy => (g.continuous.tendsto _).comp (hω u y hu huf hy))

variable {E' M' : Type*} [PseudoMetricSpace E'] [MeasurableSpace E'] [TopologicalSpace M']
  [MeasurableSpace M']

/-- **Continuous mapping for maps with values in paths and marks.** The map `Ψ` is measurable on
càdlàg paths, sends càdlàg paths to càdlàg paths, and is continuous at almost every point of the
limit. -/
theorem TendstoInLawJoint.map (h : TendstoInLawJoint l μ Y S ν Z R)
    {Ψ : (ℝ≥0 → E) × M → (ℝ≥0 → E') × M'}
    (hm : Measurable fun p : CadlagPath E × M => Ψ (⇑p.1, p.2))
    (hcad : ∀ f x, IsCadlag f → IsCadlag (Ψ (f, x)).1)
    (hc : ∀ᵐ ω ∂ν, ∀ (u : ℕ → ℝ≥0 → E) (y : ℕ → M), (∀ n, IsCadlag (u n)) → J1Tendsto u (Z ω) →
      Tendsto y atTop (𝓝 (R ω)) → J1Tendsto (fun n => (Ψ (u n, y n)).1) (Ψ (Z ω, R ω)).1 ∧
        Tendsto (fun n => (Ψ (u n, y n)).2) atTop (𝓝 (Ψ (Z ω, R ω)).2)) :
    TendstoInLawJoint l μ (fun n ω => (Ψ (Y n ω, S n ω)).1) (fun n ω => (Ψ (Y n ω, S n ω)).2) ν
      (fun ω => (Ψ (Z ω, R ω)).1) fun ω => (Ψ (Z ω, R ω)).2 := by
  have hn (n : ι) := (h.aePath n).aemeasurable_comp (h.aemeasurable_mark n) hm
  have hl := h.aePath_limit.aemeasurable_comp h.aemeasurable_mark_limit hm
  refine ⟨fun n => ⟨fun t => ((measurable_pi_apply t).comp measurable_fst).comp_aemeasurable (hn n),
    measurable_snd.comp_aemeasurable (hn n)⟩, ⟨fun t => ((measurable_pi_apply t).comp
      measurable_fst).comp_aemeasurable hl, measurable_snd.comp_aemeasurable hl⟩,
    fun n => (h.aePath n).2.mono fun ω hω => hcad _ _ hω,
    h.aePath_limit.2.mono fun ω hω => hcad _ _ hω, ?_⟩
  rintro Φ hΦ ⟨C, hC⟩ hcΦ
  refine h.tendsto_integral (Φ := fun z => Φ (Ψ z)) (hΦ.comp hm) (fun f x _ => hC _) ?_
  filter_upwards [hc, h.aePath_limit.2] with ω hω hZ u y hu huf hy
  obtain ⟨h₁, h₂⟩ := hω u y hu huf hy
  exact hcΦ _ _ _ _ (fun n => hcad _ _ (hu n)) (hcad _ _ hZ) h₁ h₂

end Mapping

/-! ## Postcomposition -/

/-- The values of a càdlàg path on a compact set form a totally bounded set. -/
theorem totallyBounded_image_of_isCadlag {X E : Type*} [LinearOrder X] [TopologicalSpace X]
    [PseudoMetricSpace E] {f : X → E} (hf : IsCadlag f) {K : Set X} (hK : IsCompact K) :
    TotallyBounded (f '' K) := by
  refine Metric.totallyBounded_iff.2 fun ε hε => ?_
  refine hK.induction_on (p := fun s => ∃ t : Set E, t.Finite ∧ f '' s ⊆ ⋃ y ∈ t, Metric.ball y ε)
    ⟨∅, finite_empty, by simp⟩ (fun s s' hs ⟨t, ht, h⟩ => ⟨t, ht, (image_mono hs).trans h⟩) ?_ ?_
  · rintro s s' ⟨t, ht, h⟩ ⟨t', ht', h'⟩
    refine ⟨t ∪ t', ht.union ht', ?_⟩
    rw [image_union, biUnion_union]
    exact union_subset_union h h'
  · intro x _
    obtain ⟨a, ha⟩ := hf.tendsto_nhdsLT x
    have h₁ := eventually_nhdsWithin_iff.1 (ha.eventually (Metric.ball_mem_nhds a hε))
    have h₂ := eventually_nhdsWithin_iff.1
      ((hf.isRightContinuous x).eventually (Metric.ball_mem_nhds (f x) hε))
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (h₁.and h₂), {a, f x}, by simp, ?_⟩
    rintro _ ⟨y, ⟨hy₁, hy₂⟩, rfl⟩
    simp only [mem_insert_iff, mem_singleton_iff, iUnion_iUnion_eq_or_left, iUnion_iUnion_eq_left,
      mem_union]
    rcases lt_trichotomy y x with hlt | rfl | hgt
    · exact Or.inl (hy₁ hlt)
    · exact Or.inr (Metric.mem_ball_self hε)
    · exact Or.inr (hy₂ hgt)

/-- `J₁` convergence is preserved by a continuous map of the values and of a convergent
parameter. -/
theorem J1Tendsto.comp_continuous₂ {E E' M : Type*} [PseudoMetricSpace E] [CompleteSpace E]
    [PseudoMetricSpace E'] [PseudoMetricSpace M] {u : ℕ → ℝ≥0 → E} {f : ℝ≥0 → E}
    (h : J1Tendsto u f) (hf : IsCadlag f) {y : ℕ → M} {x : M} (hy : Tendsto y atTop (𝓝 x))
    {G : M × E → E'} (hG : Continuous G) :
    J1Tendsto (fun n t => G (y n, u n t)) fun t => G (x, f t) := by
  obtain ⟨c, hc, hu⟩ := h
  refine ⟨c, hc, fun T => Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_⟩
  have hK : IsCompact (({x} : Set M) ×ˢ closure (f '' Iic T)) := by
    refine isCompact_singleton.prod ?_
    have hT : Iic T = Icc 0 T := by
      ext t
      simp
    rw [hT]
    exact (totallyBounded_image_of_isCadlag hf isCompact_Icc).closure.isCompact_of_isClosed
      isClosed_closure
  obtain ⟨δ, hδ, H⟩ := Metric.mem_uniformity_dist.1 (hK.uniformContinuousAt_of_continuousAt G
    (fun _ _ => hG.continuousAt) (Metric.dist_mem_uniformity hε))
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hu T) δ hδ, Metric.tendsto_nhds.1 hy δ hδ]
    with n h₁ h₂ t ht
  refine H (a := (x, f t)) (b := (y n, u n (c n t))) ?_ ?_
  · exact max_lt (by rwa [dist_comm] at h₂) (h₁ t ht)
  · exact ⟨rfl, subset_closure (mem_image_of_mem _ ht)⟩

/-- `J₁` convergence is preserved by continuous maps of the values. -/
theorem J1Tendsto.comp_continuous {E E' : Type*} [PseudoMetricSpace E] [CompleteSpace E]
    [PseudoMetricSpace E'] {u : ℕ → ℝ≥0 → E} {f : ℝ≥0 → E} (h : J1Tendsto u f) (hf : IsCadlag f)
    {g : E → E'} (hg : Continuous g) : J1Tendsto (fun n t => g (u n t)) fun t => g (f t) :=
  h.comp_continuous₂ (M := Unit) (y := fun _ => ()) hf tendsto_const_nhds
    (G := fun p => g p.2) (hg.comp continuous_snd)

section Postcomp

variable {E M ι : Type*} [MetricSpace E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace M] [PolishSpace M] [MeasurableSpace M]
  [BorelSpace M] {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω' : Type*} [MeasurableSpace Ω']
  {l : Filter ι} [l.IsCountablyGenerated] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {ν : Measure Ω'} [IsProbabilityMeasure ν]
  {Y : ∀ n, Ω n → ℝ≥0 → E} {S : ∀ n, Ω n → M} {Z : Ω' → ℝ≥0 → E} {R : Ω' → M}
  {E' M' : Type*} [PseudoMetricSpace E'] [MeasurableSpace E'] [BorelSpace E']
  [TopologicalSpace M'] [MeasurableSpace M'] [BorelSpace M']

/-- **Continuous maps of the values and of the marks**: `G` may depend on the mark, and the mark is
mapped by `k`. -/
theorem TendstoInLawJoint.postcomp_mark (h : TendstoInLawJoint l μ Y S ν Z R) {G : M × E → E'}
    (hG : Continuous G) {k : M → M'} (hk : Continuous k) :
    TendstoInLawJoint l μ (fun n ω t => G (S n ω, Y n ω t)) (fun n ω => k (S n ω)) ν
      (fun ω t => G (R ω, Z ω t)) fun ω => k (R ω) := by
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable M
  refine h.map (Ψ := fun z => (fun t => G (z.2, z.1 t), k z.2)) ?_ (fun f x hf => ?_) ?_
  · refine (measurable_pi_iff.2 fun t => hG.measurable.comp (measurable_snd.prodMk
      ((CadlagPath.measurable_eval t).comp measurable_fst))).prodMk
        (hk.measurable.comp measurable_snd)
  · exact hf.continuous_comp (g := fun e => G (x, e)) (by fun_prop)
  · filter_upwards [h.aePath_limit.2] with ω hω u y _ huf hy
    exact ⟨huf.comp_continuous₂ hω hy hG, (hk.tendsto _).comp hy⟩

/-- **Postcomposition** of the paths with a continuous map. -/
theorem TendstoInLawJoint.postcomp (h : TendstoInLawJoint l μ Y S ν Z R) {g : E → E'}
    (hg : Continuous g) :
    TendstoInLawJoint l μ (fun n ω t => g (Y n ω t)) S ν (fun ω t => g (Z ω t)) R :=
  h.postcomp_mark (G := fun p => g p.2) (hg.comp continuous_snd) continuous_id

omit [TopologicalSpace M] [PolishSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- **Postcomposition** with a continuous map, without marks. -/
theorem TendstoInLaw.postcomp (h : TendstoInLaw l μ Y ν Z) {g : E → E'} (hg : Continuous g) :
    TendstoInLaw l μ (fun n ω t => g (Y n ω t)) ν fun ω t => g (Z ω t) :=
  TendstoInLawJoint.postcomp h hg

end Postcomp

/-! ## Maps of the marks -/

section Marks

variable {E M ι : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [TopologicalSpace M]
  [MeasurableSpace M] {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω' : Type*}
  [MeasurableSpace Ω'] {l : Filter ι} {μ : ∀ n, Measure (Ω n)} {ν : Measure Ω'}
  {Y : ∀ n, Ω n → ℝ≥0 → E} {S : ∀ n, Ω n → M} {Z : Ω' → ℝ≥0 → E} {R : Ω' → M}

/-- A continuous measurable map of the marks. -/
theorem TendstoInLawJoint.map_mark {M' : Type*} [TopologicalSpace M'] [MeasurableSpace M']
    (h : TendstoInLawJoint l μ Y S ν Z R) {k : M → M'} (hk : Continuous k) (hkm : Measurable k) :
    TendstoInLawJoint l μ Y (fun n ω => k (S n ω)) ν Z fun ω => k (R ω) := by
  refine ⟨fun n => ⟨(h.1 n).1, hkm.comp_aemeasurable (h.1 n).2⟩,
    ⟨h.2.1.1, hkm.comp_aemeasurable h.2.1.2⟩, h.2.2.1, h.2.2.2.1, ?_⟩
  rintro Φ hΦ ⟨C, hC⟩ hc
  exact h.2.2.2.2 (fun z => Φ (z.1, k z.2))
    (hΦ.comp (measurable_fst.prodMk (hkm.comp measurable_snd))) ⟨C, fun z => hC _⟩
    fun f g x y hf hg hfg hxy => hc f g _ _ hf hg hfg ((hk.tendsto y).comp hxy)

/-- Joint convergence implies the convergence of the paths. -/
theorem TendstoInLawJoint.tendstoInLaw (h : TendstoInLawJoint l μ Y S ν Z R) :
    TendstoInLaw l μ Y ν Z := h.map_mark (k := fun _ => ()) continuous_const measurable_const

/-- Joint convergence implies the convergence in law of the marks. -/
theorem TendstoInLawJoint.tendsto_integral_mark [OpensMeasurableSpace M]
    (h : TendstoInLawJoint l μ Y S ν Z R) (g : M →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, g (S n ω) ∂μ n) l (𝓝 (∫ ω, g (R ω) ∂ν)) :=
  h.2.2.2.2 (fun z => g z.2) (g.continuous.measurable.comp measurable_snd)
    ⟨‖g‖, fun _ => g.norm_coe_le_norm _⟩ fun _ _ _ y _ _ _ hxy => (g.continuous.tendsto y).comp hxy

variable {J : Type*} {Y : ∀ n, Ω n → J → ℝ≥0 → ℝ} {S : ∀ n, Ω n → J → M} {Z : Ω' → J → ℝ≥0 → ℝ}
  {R : Ω' → J → M}

/-- **From families to marks**: the marks of a finite set of indices converge jointly in law. -/
theorem TendstoInLawFamily.tendsto_integral_marks [SecondCountableTopology M] [BorelSpace M]
    (h : TendstoInLawFamily l μ Y S ν Z R) (F : Finset J) (g : (F → M) →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, g (fun j => S n ω j) ∂μ n) l (𝓝 (∫ ω, g (fun j => R ω j) ∂ν)) :=
  (h F).tendsto_integral_mark g

/-- Each path of a family converges jointly with its mark. -/
theorem TendstoInLawFamily.coord [PolishSpace M] [BorelSpace M] [l.IsCountablyGenerated]
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (h : TendstoInLawFamily l μ Y S ν Z R) (j : J) :
    TendstoInLawJoint l μ (fun n ω => Y n ω j) (fun n ω => S n ω j) ν (fun ω => Z ω j)
      fun ω => R ω j :=
  (h {j}).postcomp_mark (G := fun p => p.2 ⟨j, Finset.mem_singleton_self j⟩)
    (k := fun x => x ⟨j, Finset.mem_singleton_self j⟩)
    ((continuous_apply _).comp continuous_snd) (continuous_apply _)

end Marks

/-! ## Multiplication by constants -/

section Constants

variable {E M ι : Type*} [MetricSpace E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace M] [PolishSpace M] [MeasurableSpace M]
  [BorelSpace M] {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω' : Type*} [MeasurableSpace Ω']
  {l : Filter ι} [l.IsCountablyGenerated] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {ν : Measure Ω'} [IsProbabilityMeasure ν]
  {Y : ∀ n, Ω n → ℝ≥0 → E} {S : ∀ n, Ω n → M} {Z : Ω' → ℝ≥0 → E} {R : Ω' → M}

/-- **Slutsky's lemma for a constant**: an additional mark that converges in probability to a
constant converges jointly with the paths and the marks. -/
theorem TendstoInLawJoint.prodMk_const {W : Type*} [MetricSpace W] [CompleteSpace W]
    [TopologicalSpace.SeparableSpace W] [MeasurableSpace W] [BorelSpace W]
    (h : TendstoInLawJoint l μ Y S ν Z R) {a : ∀ n, Ω n → W} {b : W}
    (ha : ∀ n, AEMeasurable (a n) (μ n))
    (hab : ∀ η : ℝ, 0 < η → Tendsto (fun n => μ n {ω | η < dist (a n ω) b}) l (𝓝 0)) :
    TendstoInLawJoint l μ Y (fun n ω => (S n ω, a n ω)) ν Z fun ω => (R ω, b) := by
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable M
  have h' := h.map_mark (k := fun x => (x, b)) (by fun_prop) (by fun_prop)
  refine h'.slutsky_j1Near h.aePath (fun n => (h.aemeasurable_mark n).prodMk (ha n))
    (fun T η hη => ?_) fun η hη => ?_
  · simp only [J1Near.refl _ hη.le, not_true_eq_false, ofPred_false, measure_empty]
    exact tendsto_const_nhds
  · refine (hab η hη).congr fun n => congrArg _ (Set.ext fun ω => ?_)
    simp only [mem_ofPred_eq, dist_prod_same_left, dist_comm b]

/-- **Evaluation at a time of continuity.** If the limit is almost surely continuous at `t`, then
`(Y n (t), S n)` converges in law to `(Z (t), R)`. -/
theorem TendstoInLawJoint.tendsto_integral_eval (h : TendstoInLawJoint l μ Y S ν Z R) {t : ℝ≥0}
    (hZ : ∀ᵐ ω ∂ν, ContinuousAt (Z ω) t) (g : E × M →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, g (Y n ω t, S n ω) ∂μ n) l (𝓝 (∫ ω, g (Z ω t, R ω) ∂ν)) := by
  refine h.tendsto_integral_comp (Φ := fun z => (z.1 t, z.2))
    (((CadlagPath.measurable_eval t).comp measurable_fst).prodMk measurable_snd) ?_ g
  filter_upwards [hZ] with ω hω u y _ huf hy
  refine Tendsto.prodMk_nhds (Metric.tendsto_nhds.2 fun ε hε => ?_) hy
  obtain ⟨δ, hδ, H⟩ := Metric.continuousAt_iff.1 hω (ε / 2) (half_pos hε)
  filter_upwards [j1Tendsto_iff_j1Near.1 huf (t + 1) (min (min (δ / 2) (ε / 4)) 1)
    (by positivity)] with n ⟨c, hc, hu⟩
  have hs := hc (c.symm t)
  rw [c.apply_symm_apply, dist_comm] at hs
  have hst : c.symm t ≤ t + 1 := by
    have h₁ := (abs_le.1 ((NNReal.dist_eq _ _).symm.trans_le (hs.trans (min_le_right _ _)))).2
    have : ((c.symm t : ℝ≥0) : ℝ) ≤ ((t + 1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_add, NNReal.coe_one]
      linarith
    exact_mod_cast this
  have h₁ := hu _ hst
  rw [c.apply_symm_apply] at h₁
  have h₂ : dist (Z ω (c.symm t)) (Z ω t) < ε / 2 :=
    H ((hs.trans ((min_le_left _ _).trans (min_le_left _ _))).trans_lt (half_lt_self hδ))
  have h₃ := h₁.trans ((min_le_left _ _).trans (min_le_right _ _))
  calc dist (u n t) (Z ω t) ≤ dist (u n t) (Z ω (c.symm t)) + dist (Z ω (c.symm t)) (Z ω t) :=
        dist_triangle _ _ _
    _ < ε := by linarith

end Constants

section Smul

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace M]
  [PolishSpace M] [MeasurableSpace M] [BorelSpace M] {Ω : ι → Type*}
  [∀ n, MeasurableSpace (Ω n)] {Ω' : Type*} [MeasurableSpace Ω'] {l : Filter ι}
  [l.IsCountablyGenerated] {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
  {ν : Measure Ω'} [IsProbabilityMeasure ν] {Y : ∀ n, Ω n → ℝ≥0 → E} {S : ∀ n, Ω n → M}
  {Z : Ω' → ℝ≥0 → E} {R : Ω' → M}

/-- **Multiplication by random factors** that converge in probability to a constant. -/
theorem TendstoInLawJoint.smul_of_tendsto_prob (h : TendstoInLawJoint l μ Y S ν Z R)
    {a : ∀ n, Ω n → ℝ} {b : ℝ} (ha : ∀ n, AEMeasurable (a n) (μ n))
    (hab : ∀ η : ℝ, 0 < η → Tendsto (fun n => μ n {ω | η < dist (a n ω) b}) l (𝓝 0)) :
    TendstoInLawJoint l μ (fun n ω t => a n ω • Y n ω t) S ν (fun ω t => b • Z ω t) R :=
  (h.prodMk_const ha hab).postcomp_mark (G := fun p => p.1.2 • p.2) (k := Prod.fst)
    (by fun_prop) continuous_fst

/-- **Multiplication by constants** `a n → b`, jointly with the marks. -/
theorem TendstoInLawJoint.const_smul (h : TendstoInLawJoint l μ Y S ν Z R) {a : ι → ℝ} {b : ℝ}
    (hab : Tendsto a l (𝓝 b)) :
    TendstoInLawJoint l μ (fun n ω t => a n • Y n ω t) S ν (fun ω t => b • Z ω t) R := by
  refine h.smul_of_tendsto_prob (a := fun n _ => a n) (fun _ => aemeasurable_const) fun η hη => ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Metric.tendsto_nhds.1 hab η hη] with n hn
  simp only [not_lt.2 hn.le, ofPred_false, measure_empty]

omit [TopologicalSpace M] [PolishSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- **Multiplication by constants** `a n → b`. -/
theorem TendstoInLaw.const_smul (h : TendstoInLaw l μ Y ν Z) {a : ι → ℝ} {b : ℝ}
    (hab : Tendsto a l (𝓝 b)) :
    TendstoInLaw l μ (fun n ω t => a n • Y n ω t) ν fun ω t => b • Z ω t :=
  TendstoInLawJoint.const_smul h hab

end Smul

end PlanarMapsGrowthFragmentations
