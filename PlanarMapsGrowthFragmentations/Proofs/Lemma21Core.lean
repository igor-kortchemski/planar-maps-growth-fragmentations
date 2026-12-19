/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma21Exits
public import PlanarMapsGrowthFragmentations.Proofs.Lemma21Inputs
public import PlanarMapsGrowthFragmentations.Paths.LawRepresentation
public import PlanarMapsGrowthFragmentations.Limit.GenerationsSummability
public import PlanarMapsGrowthFragmentations.Results.BoltzmannProbability

/-!
# Good twigs in a finite block
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma21Proof

private def stay (k : ℕ) (ε : ℝ) : Set (block (k + 1) → ℝ) :=
  {x | ∀ u : block (k + 1), u.1 ∉ ulamBlock k →
    ∃ v : block (k + 1), v.1 ≠ [] ∧ v.1 <:+ u.1 ∧ x v ≤ ε}

private theorem stay_closed (k : ℕ) (ε : ℝ) : IsClosed (stay k ε) := by
  classical
  have he : stay k ε = ⋂ u : {u : block (k + 1) // u.1 ∉ ulamBlock k},
      ⋃ v : {v : block (k + 1) // v.1 ≠ [] ∧ v.1 <:+ u.1.1},
        {x | x v.1 ≤ ε} := by
    ext x
    simp [stay, Subtype.exists, Subtype.forall, and_assoc]
  rw [he]
  exact isClosed_iInter fun _ => isClosed_iUnion_of_finite fun _ =>
    isClosed_le (continuous_apply _) continuous_const

private theorem frontier_stay_subset (k : ℕ) (ε : ℝ) :
    frontier (stay k ε) ⊆ ⋃ v : {v : block (k + 1) // v.1 ≠ []}, {x | x v.1 = ε} := by
  classical
  intro x hx
  by_contra hn
  have hne (v : block (k + 1)) (hv : v.1 ≠ []) : x v ≠ ε :=
    fun h => hn (mem_iUnion.2 ⟨⟨v, hv⟩, h⟩)
  have hevent : ∀ᶠ y in 𝓝 x, ∀ v : block (k + 1), v.1 ≠ [] → (y v ≤ ε ↔ x v ≤ ε) := by
    rw [Filter.eventually_all]
    intro v
    by_cases hv : v.1 = []
    · simp [hv]
    rcases lt_or_gt_of_ne (hne v hv) with hl | hg
    · filter_upwards [(continuous_apply v).continuousAt.eventually (gt_mem_nhds hl)] with y hy
      exact fun _ => iff_of_true hy.le hl.le
    · filter_upwards [(continuous_apply v).continuousAt.eventually (lt_mem_nhds hg)] with y hy
      exact fun _ => iff_of_false hy.not_ge hg.not_ge
  have hstay : x ∈ stay k ε := (stay_closed k ε).closure_eq ▸ hx.1
  apply hx.2
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hevent] with y hy
  intro u hu
  obtain ⟨v, hv, hs, hle⟩ := hstay u hu
  exact ⟨v, hv, hs, (hy v hv).2 hle⟩

private theorem continuous_eval_zero {E : Type*} [MetricSpace E] :
    Continuous (fun f : CadlagPath E => f 0) := by
  apply SeqContinuous.continuous
  intro f g h
  obtain ⟨c, _, hc⟩ := CadlagPath.tendsto_nhds_iff_j1Tendsto.1 h
  have hc0 (n : ℕ) : c n 0 = 0 := (c n).map_bot
  change Tendsto (fun n => f n 0) atTop (𝓝 (g 0))
  simpa only [hc0] using
    (hc 0).tendsto_at (show (0 : ℝ≥0) ∈ Iic 0 from le_rfl)

private theorem cycle_stay {A : PeelingAlgorithm} {k p : ℕ} (hp : 0 < p) {ε : ℝ}
    (hε : ε < 1) {T : Triangulation} (hT : T.perimeter = p) :
    (fun v : block (k + 1) => ((A.cycle T v 0).length : ℝ) / p) ∈ stay k ε ↔
      good A ε p T ⊆ ulamBlock k := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hr : ε * p < ((A.cycle T [] 0).length : ℝ) := by
    rw [root_birth, hT]
    simpa using mul_lt_mul_of_pos_right hε hp'
  constructor
  · intro hs u hu
    by_contra hb
    obtain ⟨v, hv, hvout, hvg⟩ := exists_good_exit hu hb
    obtain ⟨w, _, hw, hle⟩ := hs ⟨v, hv⟩ hvout
    exact (hvg w.1 hw).not_ge ((div_le_iff₀ hp').1 hle)
  · intro hs v hv
    have hg : v.1 ∉ good A ε p T := fun h => hv (hs h)
    change ¬ ∀ w, w <:+ v.1 → ε * p < ((A.cycle T w 0).length : ℝ) at hg
    push Not at hg
    obtain ⟨w, hw, hle⟩ := hg
    have hw0 : w ≠ [] := fun he => hr.not_ge (he ▸ hle)
    exact ⟨⟨w, suffix_mem_block hw v.2⟩, hw0, hw, (div_le_iff₀ hp').2 hle⟩

private theorem tendsto_stay {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (h : Lemma21Inputs Ω μ ξ)
    {A : PeelingAlgorithm} (hA : A.IsLayers) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) (k : ℕ) :
    Tendsto (fun p => boltzmann p {T | good A ε p T ⊆ ulamBlock k}) atTop
      (𝓝 (μ {ω | (fun v : block (k + 1) =>
        cell (1 / 2) (2 * tTri / aTri) (ξ ω) v 0) ∈ stay k ε})) := by
  let F := block (k + 1)
  let Y (n : ℕ) (T : Triangulation) (t : ℝ≥0) (v : F) :=
    (A.relativeSize T v ⌊√((n + 1 : ℕ) : ℝ) * t⌋₊ : ℝ) / (n + 1 : ℕ)
  let Z (ω : Ω) (t : ℝ≥0) (v : F) := cell (1 / 2) (2 * tTri / aTri) (ξ ω) v t
  let S (n : ℕ) (T : Triangulation) (v : F) :=
    (A.birthHeight T v : ℝ≥0∞) / ENNReal.ofReal √((n + 1 : ℕ) : ℝ)
  let R (ω : Ω) (v : F) := birthAge (1 / 2) (2 * tTri / aTri) (ξ ω) v
  let (n : ℕ) : IsProbabilityMeasure (boltzmann (n + 1)) :=
    boltzmannProbability (n + 1) (by omega)
  have hw : TendstoInLawJoint atTop (fun n => boltzmann (n + 1)) Y S μ Z R :=
    (h.corollary18 A hA Ω μ ξ h.driving F).comp_tendsto
      ((tendsto_add_atTop_iff_nat 1).2 tendsto_id)
  let e : CadlagPath (F → ℝ) × (F → ℝ≥0∞) → (F → ℝ) := fun z => z.1 0
  have he : Continuous e := continuous_eval_zero.comp continuous_fst
  let L := (jointLaw μ Z R).map e
  have hmap (E : Set (F → ℝ)) (hE : MeasurableSet E) :
      (L : Measure (F → ℝ)) E = μ {ω | Z ω 0 ∈ E} := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply he.measurable hE, toMeasure_jointLaw,
      Measure.map_apply_of_aemeasurable
        (hw.aePath_limit.aemeasurable_pairPath hw.aemeasurable_mark_limit) (he.measurable hE)]
    apply measure_congr
    filter_upwards [hw.aePath_limit.2] with ω hω
    simp [e, pairPath, CadlagPath.coe_ofFun hω]
  have hnull : (L : Measure (F → ℝ)) (frontier (stay k ε)) = 0 := by
    apply measure_mono_null (frontier_stay_subset k ε)
    apply measure_iUnion_null
    intro v
    rw [hmap _ (measurableSet_eq_fun (measurable_pi_apply v.1) measurable_const)]
    exact h.birth_atomless v.1.1 v.2 ε hε
  have hlim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hw.tendsto_jointLaw he) hnull
  rw [hmap _ (stay_closed k ε).measurableSet] at hlim
  apply (tendsto_add_atTop_iff_nat 1).1
  refine hlim.congr fun n => ?_
  have hs := (stay_closed k ε).measurableSet
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply he.measurable hs, toMeasure_jointLaw,
    Measure.map_apply_of_aemeasurable ((hw.aePath n).aemeasurable_pairPath (hw.aemeasurable_mark n))
      (he.measurable hs)]
  apply measure_congr
  filter_upwards [(hw.aePath n).2, BoltzmannProbability.ae_finite_perimeter (n + 1)] with T hT hp
  apply propext
  change (CadlagPath.ofFun (Y n T)) 0 ∈ stay k ε ↔ _
  rw [CadlagPath.coe_ofFun hT]
  simpa [Y, relativeSize_zero] using
    cycle_stay (A := A) (k := k) (p := n + 1) (by omega) hε' hp.2

private theorem tendsto_limit_stay {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (h : Lemma21Inputs Ω μ ξ)
    {A : PeelingAlgorithm} (hA : A.IsLayers) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => μ {ω | (fun v : block (k + 1) =>
      cell (1 / 2) (2 * tTri / aTri) (ξ ω) v 0) ∈ stay k ε}) atTop (𝓝 1) := by
  let b (ω : Ω) (v : Ulam) := cell (1 / 2) (2 * tTri / aTri) (ξ ω) v 0
  let E (k : ℕ) := {ω | (fun v : block (k + 1) => b ω v) ∈ stay k ε}
  have hm (k : ℕ) : NullMeasurableSet (E k) μ := by
    exact ((h.corollary18 A hA Ω μ ξ h.driving (block (k + 1))).2.1.1 0).nullMeasurable
      (stay_closed k ε).measurableSet
  have hev : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, ω ∈ E k := by
    filter_upwards [h.birth_summable] with ω hω
    have ht := Generations.tendsto_ulamBlock_compl_tsum hω
    filter_upwards [ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (pow_pos hε 3)))] with k hk
    intro v hv
    refine ⟨v, ?_, List.suffix_rfl, ?_⟩
    · intro he
      exact hv (by simp [he, ulamBlock])
    · by_contra! hgt
      have hh := ENNReal.le_tsum (f := fun w : ↥(ulamBlock k)ᶜ =>
        ENNReal.ofReal (b ω w ^ 3)) ⟨v.1, hv⟩
      exact (not_lt_of_ge ((ENNReal.ofReal_le_ofReal (by gcongr)).trans hh)) hk
  change Tendsto (fun k => μ (E k)) atTop (𝓝 1)
  rw [← measure_univ (μ := μ), ← lintegral_indicator_one MeasurableSet.univ]
  simp_rw [← lintegral_indicator_one₀ (hm _)]
  refine tendsto_lintegral_of_dominated_convergence' (fun _ => 1)
    (fun k => aemeasurable_const.indicator₀ (hm k))
    (fun k => Eventually.of_forall fun ω => indicator_le_self _ _ ω) (by simp) ?_
  filter_upwards [hev] with ω hω
  exact tendsto_const_nhds.congr' (hω.mono fun k hk => by simp [hk])

/-- The good-twig inclusion event is measurable up to null sets under Corollary 18. -/
theorem nullMeasurable_stay_event {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (h : Lemma21Inputs Ω μ ξ)
    {A : PeelingAlgorithm} (hA : A.IsLayers) {ε : ℝ} (hε : ε < 1)
    {p : ℕ} (hp : 0 < p) (k : ℕ) :
    NullMeasurableSet {T | good A ε p T ⊆ ulamBlock k} (boltzmann p) := by
  have hm := (h.corollary18 A hA Ω μ ξ h.driving (block (k + 1))).1 p |>.1 0
  have hs : NullMeasurableSet
      {T | (fun v : block (k + 1) => ((A.cycle T v 0).length : ℝ) / p) ∈ stay k ε}
        (boltzmann p) := by
    apply AEMeasurable.nullMeasurable _ (stay_closed k ε).measurableSet
    simpa [relativeSize_zero] using hm
  refine hs.congr ?_
  filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T hT
  exact propext (cycle_stay hp hε hT.2)

end Lemma21Proof

/-- Lemma 21 from finite-family convergence and the limiting birth-perimeter estimates. -/
theorem lemma21_of_inputs {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (h : Lemma21Inputs Ω μ ξ) :
    Lemma21 := by
  intro A hA ε hε
  by_cases hε' : ε < 1
  · exact ⟨_, fun k _ => Lemma21Proof.tendsto_stay h hA hε hε' k,
      Lemma21Proof.tendsto_limit_stay h hA hε⟩
  · refine ⟨fun _ => 1, fun k _ => tendsto_const_nhds.congr' ?_, tendsto_const_nhds⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with p hp
    let := boltzmannProbability p hp
    rw [← measure_univ (μ := boltzmann p)]
    apply measure_congr
    filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T hT
    apply propext
    refine ⟨fun _ u hu => ?_, fun _ => mem_univ _⟩
    have hr := hu [] List.nil_suffix
    rw [Lemma21Proof.root_birth, hT.2] at hr
    exact False.elim (hr.not_ge (by
      simpa using mul_le_mul_of_nonneg_right (le_of_not_gt hε') (Nat.cast_nonneg p)))

end PlanarMapsGrowthFragmentations
