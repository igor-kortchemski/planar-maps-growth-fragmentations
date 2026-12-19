/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.ChainLimitDriver
public import PlanarMapsGrowthFragmentations.Limit.XiPathLaw
public import PlanarMapsGrowthFragmentations.Limit.CellMeasurable
public import PlanarMapsGrowthFragmentations.Paths.LawWeak

/-!
# Transport of the Lamperti limit across probability spaces
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.D61

private noncomputable def acceleratedLamperti (f : CadlagPath ℝ) (t : ℝ≥0) : ℝ :=
  cellXTilde f (speed * t)

private theorem measurable_acceleratedLamperti : Measurable acceleratedLamperti := by
  apply Measurable.of_eval
  intro t
  exact (CellMeasurable.measurable_lamperti CadlagPath.isCadlag CadlagPath.measurable_eval
    (3 / 2)).comp (measurable_id.prodMk measurable_const)

/-- The accelerated Lamperti transform of any realization of the driver is a random càdlàg path. -/
theorem aePath_acceleratedLamperti {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → ℝ≥0 → ℝ} (h : IsXi ξ μ) :
    AEPath μ (fun ω t => cellXTilde (ξ ω) (speed * t)) := by
  have ha : AEPath μ ξ := ⟨fun t => (h.measurable t).aemeasurable, h.cadlag⟩
  refine ⟨fun t => ?_, ?_⟩
  · have hm := (measurable_pi_apply t).comp measurable_acceleratedLamperti
    exact (hm.comp_aemeasurable ha.aemeasurable_ofFun).congr
      (ha.ofFun_ae_eq.mono fun ω hω => congrArg (fun y => cellXTilde y (speed * t)) hω)
  · filter_upwards [h.cadlag, Xi.ae_tendsto_atBot h] with ω hw hd
    exact isCadlag_comp_monotone (LampertiPath.isCadlag_lamperti hw hd) (by fun_prop)
      (fun _ _ hle => mul_le_mul_right hle _)

private theorem map_driverLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ≥0 → ℝ} (hX : AEPath μ X) :
    (μ.map (fun ω => CadlagPath.ofFun (X ω))).map (fun f : CadlagPath ℝ => CadlagPath.evalRat f) =
      (μ.map X).map CadlagPath.evalRat := by
  rw [AEMeasurable.map_map_of_aemeasurable
    CadlagPath.measurableEmbedding_evalRat.measurable.aemeasurable hX.aemeasurable_ofFun,
    AEMeasurable.map_map_of_aemeasurable
      CadlagPath.measurable_evalRat.aemeasurable hX.aemeasurable]
  apply Measure.map_congr
  exact hX.ofFun_ae_eq.mono fun ω hω => congrArg CadlagPath.evalRat hω

private theorem driverLaw_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ξ : Ω → ℝ≥0 → ℝ} {ξ' : Ω' → ℝ≥0 → ℝ} (h : IsXi ξ μ) (h' : IsXi ξ' ν) :
    μ.map (fun ω => CadlagPath.ofFun (ξ ω)) =
      ν.map (fun ω => CadlagPath.ofFun (ξ' ω)) := by
  apply CadlagPath.measurableEmbedding_evalRat.map_injective
  have hX : AEPath μ ξ := ⟨fun t => (h.measurable t).aemeasurable, h.cadlag⟩
  have hX' : AEPath ν ξ' := ⟨fun t => (h'.measurable t).aemeasurable, h'.cadlag⟩
  rw [map_driverLaw hX, map_driverLaw hX', Xi.pathLaw_eq h h']

private theorem map_acceleratedLamperti {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ≥0 → ℝ} (hX : AEPath μ X) :
    (μ.map (fun ω => CadlagPath.ofFun (X ω))).map acceleratedLamperti =
      μ.map (fun ω t => cellXTilde (X ω) (speed * t)) := by
  rw [AEMeasurable.map_map_of_aemeasurable measurable_acceleratedLamperti.aemeasurable
    hX.aemeasurable_ofFun]
  apply Measure.map_congr
  exact hX.ofFun_ae_eq.mono fun ω hω =>
    congrArg (fun y t => cellXTilde y (speed * t)) hω

/-- The accelerated Lamperti path has the same law for all realizations of the driver. -/
theorem acceleratedLamperti_law_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ξ : Ω → ℝ≥0 → ℝ} {ξ' : Ω' → ℝ≥0 → ℝ} (h : IsXi ξ μ) (h' : IsXi ξ' ν) :
    μ.map (fun ω t => cellXTilde (ξ ω) (speed * t)) =
      ν.map (fun ω t => cellXTilde (ξ' ω) (speed * t)) := by
  have hX : AEPath μ ξ := ⟨fun t => (h.measurable t).aemeasurable, h.cadlag⟩
  have hX' : AEPath ν ξ' := ⟨fun t => (h'.measurable t).aemeasurable, h'.cadlag⟩
  rw [← map_acceleratedLamperti hX, ← map_acceleratedLamperti hX', driverLaw_eq h h']

end PlanarMapsGrowthFragmentations.D61
