/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.TwigLimitSingle
public import PlanarMapsGrowthFragmentations.Paths.LawRepresentation
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# A one-twig representation retaining the marked career and gaps
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

private theorem exists_small_embedding (Ω : Type*) [MeasurableSpace Ω] [StandardBorelSpace Ω] :
    ∃ a : ℕ → Ω → ℝ, (∀ n, MeasurableEmbedding (a n)) ∧
      ∀ n z, |a n z| ≤ 1 / ((n : ℝ) + 1) := by
  let f := unitInterval.sigmoid ∘ MeasureTheory.embeddingReal Ω
  have hf : MeasurableEmbedding f := measurableEmbedding_sigmoid_comp_embeddingReal Ω
  have hc : MeasurableEmbedding (fun z : unitInterval => (z : ℝ)) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  let a (n : ℕ) (z : Ω) : ℝ := (f z : ℝ) / ((n : ℝ) + 1)
  refine ⟨a, fun n => ?_, fun n z => ?_⟩
  · have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hh := (Homeomorph.mulRight₀ (((n : ℝ) + 1)⁻¹) (inv_ne_zero hne)).measurableEmbedding
    have hcomp := hh.comp (hc.comp hf)
    change MeasurableEmbedding (fun z : Ω => (f z : ℝ) * ((n : ℝ) + 1)⁻¹) at hcomp
    simpa only [a, div_eq_mul_inv] using hcomp
  · change |(f z : ℝ) / ((n : ℝ) + 1)| ≤ _
    rw [abs_of_nonneg (div_nonneg (f z).2.1 (by positivity))]
    exact div_le_div_of_nonneg_right (f z).2.2 (by positivity)

/-- A Skorokhod representation retaining the complete original input of each path.
The input is recorded by a bounded real mark scaled to zero. -/
theorem exists_input_representation {Ω Ω' : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] [MeasurableSpace Ω'] {μ : ℕ → Measure Ω}
    [∀ n, IsProbabilityMeasure (μ n)] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {Y : ℕ → Ω → ℝ≥0 → ℝ} {Z : Ω' → ℝ≥0 → ℝ}
    (h : TendstoInLaw atTop μ Y ν Z) :
    ∃ (W : ℕ → unitInterval → Ω) (V : unitInterval → CadlagPath ℝ),
      (∀ n, MeasurePreserving (W n) volume (μ n)) ∧ Measurable V ∧
      (volume : Measure unitInterval).map (fun ω => (V ω : ℝ≥0 → ℝ)) = ν.map Z ∧
      ∀ᵐ ω ∂(volume : Measure unitInterval), J1Tendsto (fun n => Y n (W n ω)) (V ω) := by
  obtain ⟨a, ha, hab⟩ := exists_small_embedding Ω
  have hc := h.map_mark (k := fun _ => (0 : ℝ)) continuous_const measurable_const
  have ht : TendstoInLawJoint atTop μ Y a ν Z (fun _ => (0 : ℝ)) := by
    refine hc.slutsky_j1Near h.aePath (fun n => (ha n).measurable.aemeasurable) ?_ ?_
    · intro T ε hε
      simp only [J1Near.refl _ hε.le, not_true_eq_false, ofPred_false, measure_empty]
      exact tendsto_const_nhds
    · intro ε hε
      have hh : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      apply tendsto_const_nhds.congr'
      filter_upwards [hh.eventually_lt_const hε] with n hn
      have hz : {ω | ε < dist (0 : ℝ) (a n ω)} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, notMem_empty, iff_false, dist_zero_left, Real.norm_eq_abs]
        exact not_lt_of_ge ((hab n ω).trans hn.le)
      rw [hz, measure_empty]
  obtain ⟨U, X, V, B, hU, hX, hV, hB, hUlaw, hVlaw, hconv⟩ := ht.exists_representation
  let W (n : ℕ) := (ha n).invFun ∘ X n
  have hw (n : ℕ) : Measurable (W n) := (ha n).measurable_invFun.comp (hX n)
  have he (n : ℕ) :
      (volume : Measure unitInterval).map (fun ω => (U n ω, W n ω)) =
        (μ n).map (pairPath (Y n) id) := by
    let d (z : CadlagPath ℝ × ℝ) := (z.1, (ha n).invFun z.2)
    have hd : Measurable d := measurable_fst.prodMk ((ha n).measurable_invFun.comp measurable_snd)
    change (volume : Measure unitInterval).map (d ∘ fun ω => (U n ω, X n ω)) = _
    rw [← Measure.map_map hd ((hU n).prodMk (hX n)), hUlaw n,
      AEMeasurable.map_map_of_aemeasurable hd.aemeasurable
        ((ht.aePath n).aemeasurable_pairPath (ht.aemeasurable_mark n))]
    exact Measure.map_congr (ae_of_all _ fun ω => Prod.ext rfl ((ha n).leftInverse_invFun ω))
  have hW (n : ℕ) : MeasurePreserving (W n) volume (μ n) := by
    refine ⟨hw n, ?_⟩
    change (volume : Measure unitInterval).map (Prod.snd ∘ fun ω => (U n ω, W n ω)) = _
    rw [← Measure.map_map measurable_snd ((hU n).prodMk (hw n)), he n,
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
        ((h.aePath n).aemeasurable_pairPath aemeasurable_id)]
    exact Measure.map_id
  have hVl : (volume : Measure unitInterval).map (fun ω => (V ω : ℝ≥0 → ℝ)) = ν.map Z := by
    have hvl := ht.aePath_limit.map_prodMk_eq ht.aemeasurable_mark_limit
      hV.aemeasurable hB.aemeasurable hVlaw
    let v (ω : unitInterval) := ((V ω : ℝ≥0 → ℝ), B ω)
    let z (ω : Ω') := (Z ω, (0 : ℝ))
    have hm : Measurable v := (CadlagPath.measurable_coe.comp hV).prodMk hB
    have hz : AEMeasurable z ν := h.aePath_limit.aemeasurable.prodMk aemeasurable_const
    change (volume : Measure unitInterval).map (Prod.fst ∘ v) = ν.map (Prod.fst ∘ z)
    rw [← Measure.map_map measurable_fst hm,
      ← AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hz]
    exact congrArg (Measure.map Prod.fst) hvl
  have hUeq (n : ℕ) : ∀ᵐ ω ∂(volume : Measure unitInterval),
      (U n ω : ℝ≥0 → ℝ) = Y n (W n ω) := by
    let g (z : Ω) := CadlagPath.ofFun (Y n z)
    have hg : AEMeasurable g (μ n) := (h.aePath n).aemeasurable_ofFun
    let g' := hg.mk g
    have hm : MeasurableSet {z : CadlagPath ℝ × Ω | z.1 = g' z.2} :=
      measurableSet_eq_fun measurable_fst (hg.measurable_mk.comp measurable_snd)
    have hgz : ∀ᵐ z ∂(μ n).map (pairPath (Y n) id), z.1 = g' z.2 :=
      (ae_map_iff ((h.aePath n).aemeasurable_pairPath aemeasurable_id) hm).2 hg.ae_eq_mk
    rw [← he n] at hgz
    have hu := (ae_map_iff ((hU n).prodMk (hw n)).aemeasurable hm).1 hgz
    filter_upwards [hu, (hW n).quasiMeasurePreserving.ae hg.ae_eq_mk,
      (hW n).quasiMeasurePreserving.ae (h.aePath n).ofFun_ae_eq] with ω h₁ h₂ h₃
    exact (congrArg (fun z : CadlagPath ℝ => (z : ℝ≥0 → ℝ)) (h₁.trans h₂.symm)).trans h₃
  refine ⟨W, V, hW, hV, hVl, ?_⟩
  filter_upwards [hconv, ae_all_iff.2 hUeq] with ω hω heq
  simpa only [heq] using hω.1

/-- All starting perimeters can be coupled while keeping their complete Poissonized
career laws. In particular a random subsequence of starting perimeters may be used. -/
theorem exists_poissonCareer_representation (A : PeelingAlgorithm) (hA : A.IsLayers)
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ ν) :
    ∃ (W : ℕ → unitInterval → (ℕ → ℕ × ℕ) × (ℕ → ℝ))
      (V : unitInterval → CadlagPath ℝ),
      (∀ n, MeasurePreserving (W n) volume (poissonCareerLaw A n)) ∧ Measurable V ∧
        (volume : Measure unitInterval).map (fun ω => (V ω : ℝ≥0 → ℝ)) =
          ν.map (fun ω t => cellXTilde (ξ ω) (2 * tTri * t)) ∧
        ∀ᵐ ω ∂(volume : Measure unitInterval),
          J1Tendsto (fun n => poissonCareer n (W n ω)) (V ω) :=
  exists_input_representation (tendstoInLaw_poissonCareer A hA hξ)

end Lemma17Node
end PlanarMapsGrowthFragmentations
