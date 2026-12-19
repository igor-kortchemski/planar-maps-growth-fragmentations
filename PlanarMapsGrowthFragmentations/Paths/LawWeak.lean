/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.LawBorel
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# `TendstoInLawJoint` is weak convergence on the space of paths

Let `E` be a complete separable metric space and `M` a Polish space.

* `AEPath μ Y`: the random function `Y` is almost surely càdlàg, with a.e. measurable evaluations.
  Then `ω ↦ CadlagPath.ofFun (Y ω)` is an a.e. measurable version of `Y` with values in
  `CadlagPath E`, `AEPath.aemeasurable_ofFun`.
* `tendstoInLawJoint_iff_integral`: `TendstoInLawJoint` is the convergence of the expectations of
  the bounded continuous functions on `CadlagPath E × M`.
* `tendstoInLawJoint_iff_tendsto`: it is the weak convergence of the laws on `CadlagPath E × M`.
-/

@[expose] public section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal BoundedContinuousFunction

namespace PlanarMapsGrowthFragmentations

/-- `Y` is a random path: almost surely càdlàg, with a.e. measurable evaluations. -/
def AEPath {E Ω : Type*} [TopologicalSpace E] [MeasurableSpace E] [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : Ω → ℝ≥0 → E) : Prop :=
  (∀ t, AEMeasurable (fun ω => Y ω t) μ) ∧ ∀ᵐ ω ∂μ, IsCadlag (Y ω)

section AEPath

variable {E Ω : Type*} [MetricSpace E] [MeasurableSpace E] [MeasurableSpace Ω] {μ : Measure Ω}
  {Y Y' : Ω → ℝ≥0 → E}

theorem AEPath.ofFun_ae_eq (h : AEPath μ Y) : ∀ᵐ ω ∂μ, ⇑(CadlagPath.ofFun (Y ω)) = Y ω :=
  h.2.mono fun _ hω => CadlagPath.coe_ofFun hω

theorem AEPath.congr (h : AEPath μ Y) (hY : ∀ᵐ ω ∂μ, Y ω = Y' ω) : AEPath μ Y' :=
  ⟨fun t => (h.1 t).congr (hY.mono fun _ hω => congrFun hω t), by
    filter_upwards [h.2, hY] with ω h₁ h₂
    exact h₂ ▸ h₁⟩

variable [BorelSpace E]

/-- A random element of `CadlagPath E` is a random path. -/
theorem aePath_coe {X : Ω → CadlagPath E} (hX : AEMeasurable X μ) : AEPath μ fun ω => ⇑(X ω) :=
  ⟨fun t => (CadlagPath.measurable_eval t).comp_aemeasurable hX,
    Eventually.of_forall fun ω => (X ω).isCadlag⟩

variable [CompleteSpace E] [TopologicalSpace.SeparableSpace E]

/-- **A random path has an a.e. measurable version with values in `CadlagPath E`.** -/
theorem AEPath.aemeasurable_ofFun (h : AEPath μ Y) :
    AEMeasurable (fun ω => CadlagPath.ofFun (Y ω)) μ := by
  refine (CadlagPath.measurableEmbedding_evalRat (E := E)).aemeasurable_comp_iff.1 ?_
  refine aemeasurable_pi_iff.2 fun q => (h.1 (Real.toNNReal q)).congr ?_
  filter_upwards [h.ofFun_ae_eq] with ω hω
  exact (congrFun hω _).symm

/-- A random path is a.e. measurable for the product `σ`-algebra of `ℝ≥0 → E`. -/
theorem AEPath.aemeasurable (h : AEPath μ Y) : AEMeasurable Y μ :=
  (CadlagPath.measurable_coe.comp_aemeasurable h.aemeasurable_ofFun).congr h.ofFun_ae_eq

theorem aePath_iff : AEPath μ Y ↔ ∃ X : Ω → CadlagPath E, AEMeasurable X μ ∧ ∀ᵐ ω ∂μ, X ω = Y ω :=
  ⟨fun h => ⟨_, h.aemeasurable_ofFun, h.ofFun_ae_eq⟩, fun ⟨_, hX, h⟩ => (aePath_coe hX).congr h⟩

end AEPath

/-! ## Continuous functionals -/

section Functionals

variable {E M : Type*} [MetricSpace E] [TopologicalSpace M]

/-- A functional that is continuous for `J1Tendsto` is continuous on `CadlagPath E × M`. -/
theorem J1Continuous.continuous [FirstCountableTopology M] {Φ : (ℝ≥0 → E) × M → ℝ}
    (h : J1Continuous Φ) : Continuous fun p : CadlagPath E × M => Φ (⇑p.1, p.2) := by
  refine continuous_iff_seqContinuous.2 fun u p hu => ?_
  exact h _ _ _ _ (fun n => (u n).1.isCadlag) p.1.isCadlag
    (CadlagPath.tendsto_nhds_iff_j1Tendsto.1 ((continuous_fst.tendsto p).comp hu))
    ((continuous_snd.tendsto p).comp hu)

/-- `J₁` convergence of càdlàg paths is convergence in `CadlagPath E`. -/
theorem tendsto_ofFun {u : ℕ → ℝ≥0 → E} {f : ℝ≥0 → E} (hu : ∀ n, IsCadlag (u n))
    (hf : IsCadlag f) (h : J1Tendsto u f) :
    Tendsto (fun n => CadlagPath.ofFun (u n)) atTop (𝓝 (CadlagPath.ofFun f)) := by
  rw [CadlagPath.tendsto_nhds_iff_j1Tendsto, CadlagPath.coe_ofFun hf]
  simpa only [CadlagPath.coe_ofFun (hu _)] using h

end Functionals

/-! ## The main equivalence -/

section Main

variable {E M ι : Type*} [MetricSpace E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace M] [PolishSpace M] [MeasurableSpace M]
  [BorelSpace M]

/-- Every bounded continuous function on `CadlagPath E × M` is given by a functional that is
admissible in `TendstoInLawJoint`. -/
theorem exists_j1Continuous_eq (φ : CadlagPath E × M →ᵇ ℝ) :
    ∃ Φ : (ℝ≥0 → E) × M → ℝ, Measurable Φ ∧ (∃ C, ∀ z, |Φ z| ≤ C) ∧ J1Continuous Φ ∧
      ∀ f m, IsCadlag f → Φ (f, m) = φ (CadlagPath.ofFun f, m) := by
  have : PolishSpace E := inferInstance
  have : StandardBorelSpace ((ℚ → E) × M) := inferInstance
  let g : CadlagPath E × M → (ℚ → E) × M := fun p => (CadlagPath.evalRat p.1, p.2)
  have hg : MeasurableEmbedding g := by
    refine Measurable.measurableEmbedding ?_ fun p q h => ?_
    · exact (CadlagPath.measurableEmbedding_evalRat.measurable.comp measurable_fst).prodMk
        measurable_snd
    · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      exact Prod.ext (CadlagPath.evalRat_injective h₁) h₂
  obtain ⟨ψ, hψ, hψg⟩ := hg.exists_measurable_extend φ.continuous.measurable fun _ => ⟨0⟩
  have hφ (p : CadlagPath E × M) : |φ p| ≤ ‖φ‖ := φ.norm_coe_le_norm p
  let Φ : (ℝ≥0 → E) × M → ℝ := fun z => max (-‖φ‖) (min ‖φ‖ (ψ (CadlagPath.evalRat z.1, z.2)))
  have hΦ (f : ℝ≥0 → E) (m : M) (hf : IsCadlag f) : Φ (f, m) = φ (CadlagPath.ofFun f, m) := by
    have h : ψ (CadlagPath.evalRat f, m) = φ (CadlagPath.ofFun f, m) := by
      rw [← hψg]
      simp only [Function.comp_apply, g, CadlagPath.coe_ofFun hf]
    simp only [Φ, h]
    rw [min_eq_right (abs_le.1 (hφ _)).2, max_eq_right (abs_le.1 (hφ _)).1]
  refine ⟨Φ, ?_, ⟨‖φ‖, fun z => abs_le.2 ⟨le_max_left _ _, max_le ?_ (min_le_left _ _)⟩⟩, ?_, hΦ⟩
  · exact measurable_const.max (measurable_const.min (hψ.comp
      ((CadlagPath.measurable_evalRat.comp measurable_fst).prodMk measurable_snd)))
  · linarith [norm_nonneg φ]
  · intro f h x y hf hh hfh hxy
    rw [hΦ h y hh]
    simp only [hΦ _ _ (hf _)]
    exact (φ.continuous.tendsto _).comp ((tendsto_ofFun hf hh hfh).prodMk_nhds hxy)

variable {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω' : Type*} [MeasurableSpace Ω']
  {l : Filter ι} {μ : ∀ n, Measure (Ω n)} {Y : ∀ n, Ω n → ℝ≥0 → E} {S : ∀ n, Ω n → M}
  {ν : Measure Ω'} {Z : Ω' → ℝ≥0 → E} {R : Ω' → M}

omit [CompleteSpace E] [TopologicalSpace.SeparableSpace E] [BorelSpace E] [PolishSpace M]
  [BorelSpace M] in
theorem TendstoInLawJoint.aePath (h : TendstoInLawJoint l μ Y S ν Z R) (n : ι) :
    AEPath (μ n) (Y n) := ⟨(h.1 n).1, h.2.2.1 n⟩

omit [CompleteSpace E] [TopologicalSpace.SeparableSpace E] [BorelSpace E] [PolishSpace M]
  [BorelSpace M] in
theorem TendstoInLawJoint.aePath_limit (h : TendstoInLawJoint l μ Y S ν Z R) : AEPath ν Z :=
  ⟨h.2.1.1, h.2.2.2.1⟩

omit [CompleteSpace E] [TopologicalSpace.SeparableSpace E] [BorelSpace E] [PolishSpace M]
  [BorelSpace M] in
theorem TendstoInLawJoint.aemeasurable_mark (h : TendstoInLawJoint l μ Y S ν Z R) (n : ι) :
    AEMeasurable (S n) (μ n) := (h.1 n).2

omit [CompleteSpace E] [TopologicalSpace.SeparableSpace E] [BorelSpace E] [PolishSpace M]
  [BorelSpace M] in
theorem TendstoInLawJoint.aemeasurable_mark_limit (h : TendstoInLawJoint l μ Y S ν Z R) :
    AEMeasurable R ν := h.2.1.2

/-- **`TendstoInLawJoint` is the convergence of the expectations of all bounded continuous
functions on `CadlagPath E × M`.** -/
theorem tendstoInLawJoint_iff_integral (hY : ∀ n, AEPath (μ n) (Y n))
    (hS : ∀ n, AEMeasurable (S n) (μ n)) (hZ : AEPath ν Z) (hR : AEMeasurable R ν) :
    TendstoInLawJoint l μ Y S ν Z R ↔ ∀ φ : CadlagPath E × M →ᵇ ℝ,
      Tendsto (fun n => ∫ ω, φ (CadlagPath.ofFun (Y n ω), S n ω) ∂μ n) l
        (𝓝 (∫ ω, φ (CadlagPath.ofFun (Z ω), R ω) ∂ν)) := by
  constructor
  · rintro h φ
    obtain ⟨Φ, hm, hb, hc, hΦ⟩ := exists_j1Continuous_eq φ
    have := h.2.2.2.2 Φ hm hb hc
    rw [integral_congr_ae (hZ.2.mono fun ω hω => hΦ _ (R ω) hω)] at this
    refine this.congr fun n => integral_congr_ae ((hY n).2.mono fun ω hω => hΦ _ _ hω)
  · intro h
    refine ⟨fun n => ⟨(hY n).1, hS n⟩, ⟨hZ.1, hR⟩, fun n => (hY n).2, hZ.2, ?_⟩
    rintro Φ - ⟨C, hC⟩ hc
    let φ : CadlagPath E × M →ᵇ ℝ :=
      .ofNormedAddCommGroup (fun p => Φ (⇑p.1, p.2)) hc.continuous C fun p => hC _
    have hlim : ∫ ω, φ (CadlagPath.ofFun (Z ω), R ω) ∂ν = ∫ ω, Φ (Z ω, R ω) ∂ν :=
      integral_congr_ae (hZ.ofFun_ae_eq.mono fun ω hω => congrArg (fun f => Φ (f, R ω)) hω)
    rw [← hlim]
    exact (h φ).congr fun n => integral_congr_ae
      ((hY n).ofFun_ae_eq.mono fun ω hω => congrArg (fun f => Φ (f, S n ω)) hω)

/-- The random element of `CadlagPath E × M` given by a random path and a mark. -/
noncomputable def pairPath {Ω : Type*} (Y : Ω → ℝ≥0 → E) (S : Ω → M) (ω : Ω) : CadlagPath E × M :=
  (CadlagPath.ofFun (Y ω), S ω)

omit [PolishSpace M] [BorelSpace M] [TopologicalSpace M] in
theorem AEPath.aemeasurable_pairPath {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℝ≥0 → E} {S : Ω → M} (hY : AEPath μ Y) (hS : AEMeasurable S μ) :
    AEMeasurable (pairPath Y S) μ := hY.aemeasurable_ofFun.prodMk hS

/-- The law of a random path and a mark, on `CadlagPath E × M`. -/
noncomputable def jointLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ≥0 → E) (S : Ω → M) : ProbabilityMeasure (CadlagPath E × M) :=
  ProbabilityMeasure.map ⟨μ, inferInstance⟩ (pairPath Y S)

omit [PolishSpace M] [BorelSpace M] [TopologicalSpace M] [CompleteSpace E]
  [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E] in
theorem toMeasure_jointLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ≥0 → E) (S : Ω → M) :
    (jointLaw μ Y S : Measure (CadlagPath E × M)) = μ.map (pairPath Y S) := rfl

/-- **`TendstoInLawJoint` is the weak convergence of the laws on `CadlagPath E × M`.** -/
theorem tendstoInLawJoint_iff_tendsto [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (hY : ∀ n, AEPath (μ n) (Y n)) (hS : ∀ n, AEMeasurable (S n) (μ n)) (hZ : AEPath ν Z)
    (hR : AEMeasurable R ν) :
    TendstoInLawJoint l μ Y S ν Z R ↔
      Tendsto (fun n => jointLaw (μ n) (Y n) (S n)) l (𝓝 (jointLaw ν Z R)) := by
  rw [tendstoInLawJoint_iff_integral hY hS hZ hR,
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  refine forall_congr' fun φ => ?_
  simp only [toMeasure_jointLaw]
  rw [integral_map (hZ.aemeasurable_pairPath hR) φ.continuous.aestronglyMeasurable]
  simp only [integral_map ((hY _).aemeasurable_pairPath (hS _)) φ.continuous.aestronglyMeasurable]
  rfl

/-- Weak convergence of the laws, from `TendstoInLawJoint`. -/
theorem TendstoInLawJoint.tendsto_jointLaw [∀ n, IsProbabilityMeasure (μ n)]
    [IsProbabilityMeasure ν] (h : TendstoInLawJoint l μ Y S ν Z R) :
    Tendsto (fun n => jointLaw (μ n) (Y n) (S n)) l (𝓝 (jointLaw ν Z R)) :=
  (tendstoInLawJoint_iff_tendsto h.aePath h.aemeasurable_mark h.aePath_limit
    h.aemeasurable_mark_limit).1 h

end Main

end PlanarMapsGrowthFragmentations
