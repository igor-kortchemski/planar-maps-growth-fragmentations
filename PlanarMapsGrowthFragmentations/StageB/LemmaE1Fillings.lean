/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.FillingsLocalDeviation
public import PlanarMapsGrowthFragmentations.StageB.EnumerationProbability
public import PlanarMapsGrowthFragmentations.Results.Proposition5
public import PlanarMapsGrowthFragmentations.Proofs.MartingaleVolume

/-!
# Local deviation of the unexplored volume

For a finite list of hole perimeters, the conditional unexplored volume has the law of a sum
of independent Boltzmann inner volumes. This file applies the local deviation estimate to it.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace StageB
namespace LemmaE1

/-- The inner volume under the Boltzmann law, as a law on the natural numbers. -/
noncomputable def innerVolumeLaw (p : ℕ) : Measure ℕ :=
  (boltzmann p).map (fun T => T.innerVertices)

private lemma innerVertices_aemeasurable (p : ℕ) :
    AEMeasurable (fun T : Triangulation => T.innerVertices) (boltzmann p) := by
  apply aemeasurable_to_countable'
  intro k
  apply Proposition3Finite.nullMeasurableSet_of_iso
  intro T U h hT
  obtain ⟨e⟩ := Counting.iso_mapIso h
  exact e.innerVertices.symm.trans hT

theorem innerVolumeLaw_apply_singleton (p k : ℕ) (hp : 1 ≤ p) :
    innerVolumeLaw p {k} = ENNReal.ofReal (volumeProbability k p) := by
  rw [innerVolumeLaw, Measure.map_apply_of_aemeasurable (innerVertices_aemeasurable p)
    (measurableSet_singleton k), ← boltzmann_volume_eq k p hp]
  apply measure_congr
  filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T hT
  simp [hT.1, hT.2]

instance (p : ℕ) [hp : Fact (1 ≤ p)] : IsProbabilityMeasure (innerVolumeLaw p) := by
  let : IsProbabilityMeasure (boltzmann p) := boltzmannProbability p hp.out
  unfold innerVolumeLaw
  infer_instance

private lemma integral_innerVolumeLaw (p : ℕ) (hp : 1 ≤ p) :
    (∫ k : ℕ, (k : ℝ) ∂innerVolumeLaw p) = volumeWeight p := by
  rw [innerVolumeLaw, integral_map (innerVertices_aemeasurable p)
    (measurable_of_countable (fun k : ℕ => (k : ℝ))).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => Nat.cast_nonneg _)
      ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp_aemeasurable
        (innerVertices_aemeasurable p)).aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast, proposition5 p hp,
    ENNReal.toReal_ofReal (K1Weights.volumeWeight_pos hp).le]

private lemma integrable_innerVolumeLaw (p : ℕ) (hp : 1 ≤ p) :
    Integrable (fun k : ℕ => (k : ℝ)) (innerVolumeLaw p) :=
  (integrable_map_measure (measurable_of_countable (fun k : ℕ => (k : ℝ))).aestronglyMeasurable
    (innerVertices_aemeasurable p)).mpr (MartingaleNode.integrable_innerVertices proposition5 p hp)

/-- B3 for the product of the inner-volume laws of the holes. -/
theorem localDeviation_innerVolumeLaw :
    ∃ B₁ B₂ : ℝ, 0 < B₁ ∧ 0 < B₂ ∧
      ∀ {ι : Type*} [DecidableEq ι] [Fintype ι] (p : ι → ℕ) (_hp : ∀ i, 1 ≤ p i)
        (k : ℕ), 1 ≤ k → B₁ * (∑ i, volumeWeight (p i)) ≤ k →
        (Measure.pi (fun i => innerVolumeLaw (p i))) {y | ∑ i, y i = k} ≤
          ENNReal.ofReal (B₂ * (∑ i, cycleWeight (p i)) * (k : ℝ) ^ (-(5 / 2 : ℝ))) := by
  obtain ⟨K, hK, hupper⟩ := volumeProbability_le
  obtain ⟨B₁, B₂, hB₁, hB₂, hB⟩ := FillingsLocalDeviation.local_largeDeviations hK
  refine ⟨B₁, B₂, hB₁, hB₂, ?_⟩
  intro ι _ _ p hp k hk hmean
  let ν (i : ι) := innerVolumeLaw (p i)
  let : ∀ i, Fact (1 ≤ p i) := fun i => ⟨hp i⟩
  let : ∀ i, IsProbabilityMeasure (ν i) := fun _ => inferInstance
  have he (i : ι) : MeasurePreserving (fun y : ι → ℕ => y i) (Measure.pi ν) (ν i) :=
    measurePreserving_eval ν i
  have hmass (i : ι) (n : ℕ) (hn : 1 ≤ n) :
      (Measure.pi ν).real ((fun y : ι → ℕ => y i) ⁻¹' {n}) ≤
        K * cycleWeight (p i) * (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
    rw [measureReal_def, ← Measure.map_apply (he i).measurable (measurableSet_singleton n),
      (he i).map_eq, innerVolumeLaw_apply_singleton _ _ (hp i)]
    have hnonneg : 0 ≤ volumeProbability n (p i) := by
      unfold volumeProbability
      exact div_nonneg (by unfold criticalWeight; positivity)
        (K1Weights.Z_pos partitionFunction (hp i)).le
    rw [ENNReal.toReal_ofReal hnonneg]
    exact hupper n (p i) hn (hp i)
  have hm (i : ι) : (∫ y : ι → ℕ, ((y i : ℕ) : ℝ) ∂Measure.pi ν) = volumeWeight (p i) := by
    rw [← integral_innerVolumeLaw _ (hp i)]
    change _ = ∫ k : ℕ, (k : ℝ) ∂ν i
    rw [← (he i).map_eq,
      integral_map (he i).measurable.aemeasurable
        (measurable_of_countable (fun k : ℕ => (k : ℝ))).aestronglyMeasurable]
  have hmean' : B₁ * (∑ i, ∫ y : ι → ℕ, ((y i : ℕ) : ℝ) ∂Measure.pi ν) ≤ k := by
    simpa only [hm] using hmean
  have h := hB (μ := Measure.pi ν) (fun i y => y i) (fun i => (he i).measurable)
    (iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id))
    (fun i => (he i).integrable_comp_of_integrable (integrable_innerVolumeLaw _ (hp i)))
    (fun i => cycleWeight (p i)) (fun i => by
      have h := (K1Weights.cycleWeight_comparison partitionFunction (hp i)).1
      exact le_trans (by positivity) h)
    hmass hmean' hk
  apply (ENNReal.ofReal_le_ofReal h).trans' (le_of_eq ?_)
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

end LemmaE1
end StageB
end PlanarMapsGrowthFragmentations
