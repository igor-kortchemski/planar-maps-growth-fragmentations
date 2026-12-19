/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.LawMapping
public import BGW.Probability.SkorokhodRepresentation
public import Mathlib.Topology.MetricSpace.Completion

/-!
# Skorokhod representation for `TendstoInLawJoint`, and converses

* `exists_tendsto_ae_of_standardBorel`: Skorokhod's representation theorem for a separable
  metrizable space whose Borel sets are standard. No complete metric is needed: the space is
  embedded in its completion, where it is a Borel set.
* `TendstoInLawJoint.exists_representation`: if `(Y n, S n) ⇒ (Z, R)`, there are versions on
  `[0, 1]` with the same laws on `CadlagPath E × M` that converge almost surely. By
  `AEPath.map_prodMk_eq`, `AEPath.integral_eq_of_map_eq` and `AEPath.ae_iff_of_map_eq` the
  push-forward laws on `(ℝ≥0 → E) × M`, the expectations of functionals that are measurable on
  càdlàg paths, and the almost sure properties are then the same.
* `tendstoInLawJoint_of_ae_tendsto`, `tendstoInLawJoint_of_tendsto_prob`,
  `tendstoInLawJoint_of_subseq_ae`: almost sure convergence, convergence in probability, and
  almost sure convergence along subsequences imply `TendstoInLawJoint`.
* `tendstoInLawJoint_of_subseq`: the subsequence criterion.
* `TendstoInLawJoint.comp_tendsto`, `tendstoInLawJoint_of_nat_add`: changes of index.
-/

@[expose] public section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal BoundedContinuousFunction

namespace PlanarMapsGrowthFragmentations

/-! ## The representation theorem in a standard Borel space -/

/-- **Skorokhod's representation theorem** for a separable metrizable space whose Borel `σ`-algebra
is standard. -/
theorem exists_tendsto_ae_of_standardBorel {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] [StandardBorelSpace X] {P : ℕ → ProbabilityMeasure X} {Q : ProbabilityMeasure X}
    (h : Tendsto P atTop (𝓝 Q)) :
    ∃ (U : ℕ → unitInterval → X) (V : unitInterval → X), (∀ n, Measurable (U n)) ∧ Measurable V ∧
      (∀ n, (volume : Measure unitInterval).map (U n) = (P n : Measure X)) ∧
      (volume : Measure unitInterval).map V = (Q : Measure X) ∧
      ∀ᵐ u ∂(volume : Measure unitInterval), Tendsto (fun n => U n u) atTop (𝓝 (V u)) := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have : Nonempty X := Q.nonempty
  let _ : MeasurableSpace (UniformSpace.Completion X) := borel _
  have : BorelSpace (UniformSpace.Completion X) := ⟨rfl⟩
  have : PolishSpace (UniformSpace.Completion X) := inferInstance
  let i : X → UniformSpace.Completion X := fun x => x
  have hcont : Continuous i := UniformSpace.Completion.continuous_coe X
  have hi : MeasurableEmbedding i :=
    hcont.measurable.measurableEmbedding UniformSpace.Completion.coe_isometry.injective
  obtain ⟨U, V, hU, hV, hUlaw, hVlaw, hconv⟩ := BGW.Probability.exists_tendsto_ae_of_tendsto
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P Q h hcont)
  have hlaw (ρ : ProbabilityMeasure X) {W : unitInterval → UniformSpace.Completion X}
      (hW : Measurable W)
      (hWlaw : (volume : Measure unitInterval).map W = (ρ.map i : Measure _)) :
      (volume : Measure unitInterval).map (hi.invFun ∘ W) = (ρ : Measure X) := by
    rw [← Measure.map_map hi.measurable_invFun hW, hWlaw, ProbabilityMeasure.toMeasure_map,
      Measure.map_map hi.measurable_invFun hi.measurable, hi.leftInverse_invFun.id, Measure.map_id]
  have hrange (ρ : ProbabilityMeasure X) {W : unitInterval → UniformSpace.Completion X}
      (hW : Measurable W)
      (hWlaw : (volume : Measure unitInterval).map W = (ρ.map i : Measure _)) :
      ∀ᵐ u ∂(volume : Measure unitInterval), i (hi.invFun (W u)) = W u := by
    have h₁ : ∀ᵐ u ∂(volume : Measure unitInterval), W u ∈ range i := by
      apply ae_of_ae_map hW.aemeasurable
      rw [hWlaw]
      exact ae_map_mem_range hi.measurableSet_range hi.measurable.aemeasurable
    filter_upwards [h₁] with u ⟨x, hx⟩
    rw [← hx, hi.leftInverse_invFun x]
  refine ⟨fun n => hi.invFun ∘ U n, hi.invFun ∘ V, fun n => hi.measurable_invFun.comp (hU n),
    hi.measurable_invFun.comp hV, fun n => hlaw (P n) (hU n) (hUlaw n), hlaw Q hV hVlaw, ?_⟩
  filter_upwards [hconv, ae_all_iff.2 fun n => hrange (P n) (hU n) (hUlaw n), hrange Q hV hVlaw]
    with u hu h₁ h₂
  refine (UniformSpace.Completion.coe_isometry (α := X)).isEmbedding.tendsto_nhds_iff.2 ?_
  change Tendsto (fun n => i (hi.invFun (U n u))) atTop (𝓝 (i (hi.invFun (V u))))
  rw [h₂]
  simpa only [h₁] using hu

/-! ## Equality of laws -/

section Transfer

variable {E M Ω Ω₁ : Type*} [MetricSpace E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [MeasurableSpace Ω] [MeasurableSpace Ω₁]
  {P : Measure Ω} {A : Ω → ℝ≥0 → E} {a : Ω → M} {P₁ : Measure Ω₁} {X : Ω₁ → CadlagPath E}
  {x : Ω₁ → M}

omit [CompleteSpace E] [TopologicalSpace.SeparableSpace E] in
private theorem measurable_coe_prod :
    Measurable fun p : CadlagPath E × M => ((⇑p.1, p.2) : (ℝ≥0 → E) × M) :=
  (CadlagPath.measurable_coe.comp measurable_fst).prodMk measurable_snd

/-- Equality of the laws on `CadlagPath E × M` implies the equality of the push-forward laws on the
product `σ`-algebra of `(ℝ≥0 → E) × M`. -/
theorem AEPath.map_prodMk_eq (hA : AEPath P A) (ha : AEMeasurable a P) (hX : AEMeasurable X P₁)
    (hx : AEMeasurable x P₁) (h : P₁.map (fun u => (X u, x u)) = P.map (pairPath A a)) :
    P₁.map (fun u => ((⇑(X u), x u) : (ℝ≥0 → E) × M)) = P.map fun ω => (A ω, a ω) := by
  have h₁ : P.map (fun ω => (A ω, a ω)) =
      (P.map (pairPath A a)).map
        fun p : CadlagPath E × M => ((⇑p.1, p.2) : (ℝ≥0 → E) × M) := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_coe_prod.aemeasurable
      (hA.aemeasurable_pairPath ha)]
    refine Measure.map_congr ?_
    filter_upwards [hA.ofFun_ae_eq] with ω hω
    exact congrArg (fun f => (f, a ω)) hω.symm
  rw [h₁, ← h, AEMeasurable.map_map_of_aemeasurable measurable_coe_prod.aemeasurable (hX.prodMk hx)]
  rfl

/-- Equality of the laws on `CadlagPath E × M` implies the equality of the expectations of all
functionals that are measurable on càdlàg paths. -/
theorem AEPath.integral_eq_of_map_eq (hA : AEPath P A) (ha : AEMeasurable a P)
    (hX : AEMeasurable X P₁) (hx : AEMeasurable x P₁)
    (h : P₁.map (fun u => (X u, x u)) = P.map (pairPath A a)) {Φ : (ℝ≥0 → E) × M → ℝ}
    (hm : Measurable fun p : CadlagPath E × M => Φ (⇑p.1, p.2)) :
    ∫ u, Φ (⇑(X u), x u) ∂P₁ = ∫ ω, Φ (A ω, a ω) ∂P := by
  rw [← hA.integral_map_pairPath ha hm, ← h, integral_map (hX.prodMk hx) hm.aestronglyMeasurable]

/-- Equality of the laws on `CadlagPath E × M` transfers almost sure properties. -/
theorem AEPath.ae_iff_of_map_eq (hA : AEPath P A) (ha : AEMeasurable a P)
    (hX : AEMeasurable X P₁) (hx : AEMeasurable x P₁)
    (h : P₁.map (fun u => (X u, x u)) = P.map (pairPath A a)) {p : (ℝ≥0 → E) × M → Prop}
    (hp : MeasurableSet {q : CadlagPath E × M | p (⇑q.1, q.2)}) :
    (∀ᵐ u ∂P₁, p (⇑(X u), x u)) ↔ ∀ᵐ ω ∂P, p (A ω, a ω) := by
  have h₁ := ae_map_iff (hX.prodMk hx) hp
  have h₂ := ae_map_iff (hA.aemeasurable_pairPath ha) hp
  rw [← h₁, h, h₂]
  refine eventually_congr ?_
  filter_upwards [hA.ofFun_ae_eq] with ω hω
  change p (⇑(CadlagPath.ofFun (A ω)), a ω) ↔ _
  rw [hω]

end Transfer

/-! ## Representation -/

section Representation

variable {E M : Type*} [MetricSpace E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace M] [PolishSpace M] [MeasurableSpace M]
  [BorelSpace M] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω' : Type*} [MeasurableSpace Ω']
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {ν : Measure Ω'}
  [IsProbabilityMeasure ν] {Y : ∀ n, Ω n → ℝ≥0 → E} {S : ∀ n, Ω n → M} {Z : Ω' → ℝ≥0 → E}
  {R : Ω' → M}

/-- **Skorokhod's representation theorem for `TendstoInLawJoint`.** On `[0, 1]` with the Lebesgue
measure there are random càdlàg paths and marks with the same joint laws, that converge almost
surely, for `J1Tendsto` and in `M`. -/
theorem TendstoInLawJoint.exists_representation (h : TendstoInLawJoint atTop μ Y S ν Z R) :
    ∃ (Y' : ℕ → unitInterval → CadlagPath E) (S' : ℕ → unitInterval → M)
      (Z' : unitInterval → CadlagPath E) (R' : unitInterval → M),
      (∀ n, Measurable (Y' n)) ∧ (∀ n, Measurable (S' n)) ∧ Measurable Z' ∧ Measurable R' ∧
      (∀ n, (volume : Measure unitInterval).map (fun u => (Y' n u, S' n u)) =
        (μ n).map (pairPath (Y n) (S n))) ∧
      (volume : Measure unitInterval).map (fun u => (Z' u, R' u)) = ν.map (pairPath Z R) ∧
      ∀ᵐ u ∂(volume : Measure unitInterval), J1Tendsto (fun n => ⇑(Y' n u)) (Z' u) ∧
        Tendsto (fun n => S' n u) atTop (𝓝 (R' u)) := by
  obtain ⟨U, V, hU, hV, hUlaw, hVlaw, hconv⟩ :=
    exists_tendsto_ae_of_standardBorel h.tendsto_jointLaw
  refine ⟨fun n u => (U n u).1, fun n u => (U n u).2, fun u => (V u).1, fun u => (V u).2,
    fun n => measurable_fst.comp (hU n), fun n => measurable_snd.comp (hU n),
    measurable_fst.comp hV, measurable_snd.comp hV, hUlaw, hVlaw, ?_⟩
  filter_upwards [hconv] with u hu
  exact ⟨CadlagPath.tendsto_nhds_iff_j1Tendsto.1 ((continuous_fst.tendsto _).comp hu),
    (continuous_snd.tendsto _).comp hu⟩

end Representation

/-! ## Converses -/

section Converse

variable {E M : Type*} [MetricSpace E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]

/-- **Almost sure convergence implies convergence in law.** -/
theorem tendstoInLawJoint_of_ae_tendsto [TopologicalSpace M] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Y : ℕ → Ω → ℝ≥0 → E} {S : ℕ → Ω → M} {Z : Ω → ℝ≥0 → E}
    {R : Ω → M} (hY : ∀ n, AEPath P (Y n)) (hS : ∀ n, AEMeasurable (S n) P) (hZ : AEPath P Z)
    (hR : AEMeasurable R P)
    (h : ∀ᵐ ω ∂P, J1Tendsto (fun n => Y n ω) (Z ω) ∧ Tendsto (fun n => S n ω) atTop (𝓝 (R ω))) :
    TendstoInLawJoint atTop (fun _ => P) Y S P Z R := by
  refine ⟨fun n => ⟨(hY n).1, hS n⟩, ⟨hZ.1, hR⟩, fun n => (hY n).2, hZ.2, ?_⟩
  rintro Φ hΦ ⟨C, hC⟩ hc
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (hΦ.comp_aemeasurable ((hY n).aemeasurable.prodMk (hS n))).aestronglyMeasurable)
    (integrable_const C) (fun n => Eventually.of_forall fun ω => hC _) ?_
  filter_upwards [h, hZ.2, ae_all_iff.2 fun n => (hY n).2] with ω hω h₁ h₂
  exact hc _ _ _ _ h₂ h₁ hω.1 hω.2

omit [CompleteSpace E] [TopologicalSpace.SeparableSpace E] [BorelSpace E] in
/-- A sequence of random paths and marks with constant law converges to this law. -/
theorem tendstoInLawJoint_const [TopologicalSpace M] {ι Ω : Type*} [MeasurableSpace Ω]
    {l : Filter ι} {P : Measure Ω} {Z : Ω → ℝ≥0 → E} {R : Ω → M} (hZ : AEPath P Z)
    (hR : AEMeasurable R P) : TendstoInLawJoint l (fun _ => P) (fun _ => Z) (fun _ => R) P Z R :=
  ⟨fun _ => ⟨hZ.1, hR⟩, ⟨hZ.1, hR⟩, fun _ => hZ.2, hZ.2, fun _ _ _ _ => tendsto_const_nhds⟩

/-- **Convergence in probability implies convergence in law.** -/
theorem tendstoInLawJoint_of_tendsto_prob [MetricSpace M] [CompleteSpace M]
    [TopologicalSpace.SeparableSpace M] [BorelSpace M] {ι Ω : Type*} [MeasurableSpace Ω]
    {l : Filter ι} [l.IsCountablyGenerated] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ι → Ω → ℝ≥0 → E} {S : ι → Ω → M} {Z : Ω → ℝ≥0 → E} {R : Ω → M}
    (hY : ∀ n, AEPath P (Y n)) (hS : ∀ n, AEMeasurable (S n) P) (hZ : AEPath P Z)
    (hR : AEMeasurable R P)
    (h₁ : ∀ (T : ℝ≥0) (η : ℝ), 0 < η →
      Tendsto (fun n => P {ω | ¬ J1Near T η (Y n ω) (Z ω)}) l (𝓝 0))
    (h₂ : ∀ η : ℝ, 0 < η → Tendsto (fun n => P {ω | η < dist (S n ω) (R ω)}) l (𝓝 0)) :
    TendstoInLawJoint l (fun _ => P) Y S P Z R := by
  refine (tendstoInLawJoint_const hZ hR).slutsky_j1Near hY hS (fun T η hη => ?_) fun η hη => ?_
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h₁ (T + 1) (min η 1) (lt_min hη one_pos)) (fun _ => zero_le) fun n =>
        measure_mono fun ω hω hnear => hω ?_
    exact (J1Near.symm (by simp) hnear).mono le_rfl (min_le_left _ _)
  · simpa only [dist_comm (R _)] using h₂ η hη

variable {ι : Type*} {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω' : Type*} [MeasurableSpace Ω']
  {l : Filter ι} {μ : ∀ n, Measure (Ω n)} {ν : Measure Ω'} {Y : ∀ n, Ω n → ℝ≥0 → E}
  {S : ∀ n, Ω n → M} {Z : Ω' → ℝ≥0 → E} {R : Ω' → M}

omit [CompleteSpace E] [TopologicalSpace.SeparableSpace E] [BorelSpace E] in
/-- **The subsequence criterion**, along a countably generated filter. -/
theorem tendstoInLawJoint_of_subseq' [TopologicalSpace M] [l.IsCountablyGenerated]
    (hY : ∀ n, AEPath (μ n) (Y n)) (hS : ∀ n, AEMeasurable (S n) (μ n)) (hZ : AEPath ν Z)
    (hR : AEMeasurable R ν)
    (h : ∀ ns : ℕ → ι, Tendsto ns atTop l → ∃ ms : ℕ → ℕ, TendstoInLawJoint atTop
      (fun k => μ (ns (ms k))) (fun k => Y (ns (ms k))) (fun k => S (ns (ms k))) ν Z R) :
    TendstoInLawJoint l μ Y S ν Z R := by
  refine ⟨fun n => ⟨(hY n).1, hS n⟩, ⟨hZ.1, hR⟩, fun n => (hY n).2, hZ.2, fun Φ hΦ hb hc => ?_⟩
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms, hms⟩ := h ns hns
  exact ⟨ms, hms.2.2.2.2 Φ hΦ hb hc⟩

omit [CompleteSpace E] [TopologicalSpace.SeparableSpace E] [BorelSpace E] in
/-- **The subsequence criterion**: if every subsequence has a further subsequence that converges in
law to `(Z, R)`, then the sequence converges in law to `(Z, R)`. -/
theorem tendstoInLawJoint_of_subseq [TopologicalSpace M] {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)} {Y : ∀ n, Ω n → ℝ≥0 → E}
    {S : ∀ n, Ω n → M} (hY : ∀ n, AEPath (μ n) (Y n)) (hS : ∀ n, AEMeasurable (S n) (μ n))
    (hZ : AEPath ν Z) (hR : AEMeasurable R ν)
    (h : ∀ ns : ℕ → ℕ, StrictMono ns → ∃ ms : ℕ → ℕ, StrictMono ms ∧ TendstoInLawJoint atTop
      (fun k => μ (ns (ms k))) (fun k => Y (ns (ms k))) (fun k => S (ns (ms k))) ν Z R) :
    TendstoInLawJoint atTop μ Y S ν Z R := by
  refine tendstoInLawJoint_of_subseq' hY hS hZ hR fun ns hns => ?_
  obtain ⟨φ, -, hφ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨ms, -, hms⟩ := h _ hφ
  exact ⟨fun k => φ (ms k), hms⟩

omit [CompleteSpace E] [TopologicalSpace.SeparableSpace E] [BorelSpace E] in
/-- Joint convergence in law is preserved by a change of index that tends to `l`. -/
theorem TendstoInLawJoint.comp_tendsto [TopologicalSpace M] {ι' : Type*} {l' : Filter ι'}
    (h : TendstoInLawJoint l μ Y S ν Z R) {u : ι' → ι} (hu : Tendsto u l' l) :
    TendstoInLawJoint l' (fun k => μ (u k)) (fun k => Y (u k)) (fun k => S (u k)) ν Z R :=
  ⟨fun k => h.1 (u k), h.2.1, fun k => h.2.2.1 (u k), h.2.2.2.1,
    fun Φ hΦ hb hc => (h.2.2.2.2 Φ hΦ hb hc).comp hu⟩

omit [CompleteSpace E] [TopologicalSpace.SeparableSpace E] [BorelSpace E] in
/-- The first terms do not matter, except for the side conditions. This gives access to the results
of this development when `μ n` is a probability measure only for `n ≥ k`. -/
theorem tendstoInLawJoint_of_nat_add [TopologicalSpace M] {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)} {Y : ∀ n, Ω n → ℝ≥0 → E}
    {S : ∀ n, Ω n → M} (hY : ∀ n, AEPath (μ n) (Y n)) (hS : ∀ n, AEMeasurable (S n) (μ n)) (k : ℕ)
    (h : TendstoInLawJoint atTop (fun n => μ (n + k)) (fun n => Y (n + k)) (fun n => S (n + k))
      ν Z R) : TendstoInLawJoint atTop μ Y S ν Z R :=
  ⟨fun n => ⟨(hY n).1, hS n⟩, h.2.1, fun n => (hY n).2, h.2.2.2.1, fun Φ hΦ hb hc =>
    (tendsto_add_atTop_iff_nat (f := fun n => ∫ ω, Φ (Y n ω, S n ω) ∂μ n) k).1
      (h.2.2.2.2 Φ hΦ hb hc)⟩

/-- **Almost sure convergence along subsequences implies convergence in law.** -/
theorem tendstoInLawJoint_of_subseq_ae [TopologicalSpace M] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Y : ℕ → Ω → ℝ≥0 → E} {S : ℕ → Ω → M} {Z : Ω → ℝ≥0 → E}
    {R : Ω → M} (hY : ∀ n, AEPath P (Y n)) (hS : ∀ n, AEMeasurable (S n) P) (hZ : AEPath P Z)
    (hR : AEMeasurable R P)
    (h : ∀ ns : ℕ → ℕ, StrictMono ns → ∃ ms : ℕ → ℕ, StrictMono ms ∧
      ∀ᵐ ω ∂P, J1Tendsto (fun k => Y (ns (ms k)) ω) (Z ω) ∧
        Tendsto (fun k => S (ns (ms k)) ω) atTop (𝓝 (R ω))) :
    TendstoInLawJoint atTop (fun _ => P) Y S P Z R := by
  refine tendstoInLawJoint_of_subseq hY hS hZ hR fun ns hns => ?_
  obtain ⟨ms, hms, hae⟩ := h ns hns
  exact ⟨ms, hms, tendstoInLawJoint_of_ae_tendsto (fun _ => hY _) (fun _ => hS _) hZ hR hae⟩

end Converse

end PlanarMapsGrowthFragmentations
