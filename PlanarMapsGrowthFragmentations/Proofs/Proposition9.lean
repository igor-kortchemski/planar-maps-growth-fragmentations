/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.ChainLimitError
public import PlanarMapsGrowthFragmentations.Limit.ChainLimitLaw
public import PlanarMapsGrowthFragmentations.Limit.ChainLimitTransfer
public import PlanarMapsGrowthFragmentations.Paths.LawApprox
public import PlanarMapsGrowthFragmentations.Results.ExistsCellSystem
public import SelfSimilarMarkovChains.Results.Theorem2

/-!
# Proof of Proposition 9
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal
open SelfSimilarMarkovChains (Setting rescaled isCadlag_floor_mul)

universe u v

namespace PlanarMapsGrowthFragmentations.D61

private theorem aePath_perimeterPath (p : ℕ) : AEPath (trajectory p) (perimeterPath p) :=
  ⟨fun t => (((measurable_of_countable fun n : ℕ => (n : ℝ) / p)).comp
      (measurable_pi_apply ⌊scale p * t⌋₊)).aemeasurable,
    ae_of_all _ fun w => isCadlag_floor_mul (scale p) fun k => (w k : ℝ) / p⟩

private theorem tendsto_canonical {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ) :
    TendstoInLaw atTop trajectory perimeterPath μ (fun ω t => cellXTilde (ξ ω) (speed * t)) := by
  obtain ⟨Z, hZeq, hZ, hdecay⟩ := exists_accelerated_driver hξ
  have hset : Setting positiveKernel scale jumpMeasure drift 0 (3 / 2)
      (fun n : ℕ+ => trajectory n) (fun _ k w => modified w k) μ Z :=
    ⟨isScale, isLevyMeasure, a1, a2, fun _ => inferInstance, modified_isChain, inferInstance, hZ⟩
  have h := SelfSimilarMarkovChains.theorem2 hset a3 hdecay 2 accessible
  have hstop : SelfSimilarMarkovChains.stoppedChain (fun k w => modified w k) 2 =
      (fun k w => modified w k) := funext fun k => funext fun w => stopped_modified w k
  change SelfSimilarMarkovChains.TendstoInLaw atTop (fun n : ℕ+ => trajectory n)
    (fun n => rescaled scale n (SelfSimilarMarkovChains.stoppedChain (fun k w => modified w k) 2))
    μ (fun ω => SelfSimilarMarkovChains.lamperti (3 / 2) fun t => Z t ω) at h
  rw [hstop] at h
  have h' := (tendstoInLaw_iff.mpr h).slutsky (fun n => aePath_perimeterPath n)
    (fun T _ hη => tendsto_discrepancy T hη)
  have he : ∀ᵐ ω ∂μ, (fun t => SelfSimilarMarkovChains.lamperti (3 / 2) (fun s => Z s ω) t) =
      fun t => cellXTilde (ξ ω) (speed * t) := by
    filter_upwards [hZeq, hξ.cadlag] with ω hw hc
    funext t
    rw [show (fun s => Z s ω) = (fun s => ξ ω (speed * s)) from funext hw]
    exact lamperti_accelerate speed_pos hc _ _
  have hlimit := aePath_acceleratedLamperti hξ
  refine ⟨fun n => ⟨(aePath_perimeterPath n).1, aemeasurable_const⟩,
    ⟨hlimit.1, aemeasurable_const⟩, fun n => (aePath_perimeterPath n).2, hlimit.2, ?_⟩
  intro Φ hm hb hc
  have hΦ := h'.2.2.2.2 Φ hm hb hc
  rw [integral_congr_ae (he.mono fun ω hω => congrArg (fun f => Φ (f, ())) hω)] at hΦ
  exact PNat.tendsto_comp_val_iff.mp hΦ

private theorem integral_of_law {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace E] {μ : Measure Ω} {ν : Measure Ω'} {X : Ω → E} {Y : Ω' → E}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y ν) (h : μ.map X = ν.map Y)
    {f : E → ℝ} (hf : Measurable f) :
    (∫ ω, f (X ω) ∂μ) = ∫ ω, f (Y ω) ∂ν := by
  rw [← integral_map hX hf.aestronglyMeasurable, h, integral_map hY hf.aestronglyMeasurable]

/-- Proposition 9 follows by comparing the stopped and original trajectory laws. -/
theorem proposition9_proof : Proposition9.{u, v} := by
  intro Ω _ P _ L hL Ω' _ ν _ ξ hξ
  obtain ⟨S, mS, μ, D, hprob, hD⟩ := existsCellSystem
  let _ : MeasurableSpace S := mS
  let _ : IsProbabilityMeasure μ := hprob
  let ξ₀ := fun ω => D ω []
  have hξ₀ : IsXi ξ₀ μ := hD.isXi []
  have hconv := tendsto_canonical hξ₀
  let Y := fun (n : ℕ) (ω : Ω n) => perimeterPath n (L n ω)
  have hY (n : ℕ) : AEPath (P n) (Y n) := by
    refine ⟨fun t => ?_, ae_of_all _ fun ω =>
      isCadlag_floor_mul (scale n) fun k => (L n ω k : ℝ) / n⟩
    exact (((measurable_of_countable fun q : ℕ => (q : ℝ) / n)).comp
      ((hL n).1 ⌊scale n * t⌋₊)).aemeasurable
  have hlimit := aePath_acceleratedLamperti hξ
  change TendstoInLaw atTop P Y ν (fun ω t => cellXTilde (ξ ω) (speed * t))
  refine ⟨fun n => ⟨(hY n).1, aemeasurable_const⟩, ⟨hlimit.1, aemeasurable_const⟩,
    fun n => (hY n).2, hlimit.2, ?_⟩
  intro Φ hm hb hc
  let F (f : ℝ≥0 → ℝ) := Φ (f, ())
  have hF : Measurable F := hm.comp (measurable_id.prodMk measurable_const)
  have hZ := aePath_acceleratedLamperti hξ₀
  have he := integral_of_law hZ.aemeasurable hlimit.aemeasurable
    (acceleratedLamperti_law_eq hξ₀ hξ) hF
  have ht := hconv.2.2.2.2 Φ hm hb hc
  change Tendsto _ _ (𝓝 (∫ ω, F (fun t => cellXTilde (ξ₀ ω) (speed * t)) ∂μ)) at ht
  rw [he] at ht
  apply ht.congr
  intro n
  have hp : Measurable (perimeterPath n) := Measurable.of_eval fun t =>
    (measurable_of_countable fun q : ℕ => (q : ℝ) / n).comp
      (measurable_pi_apply ⌊scale n * t⌋₊)
  have heq : (P n).map (L n) = (trajectory n).map id := by
    rw [Measure.map_id, map_eq_trajectory (hL n)]
  exact (integral_of_law (Measurable.of_eval (hL n).1).aemeasurable aemeasurable_id
    heq (hF.comp hp)).symm

end PlanarMapsGrowthFragmentations.D61
