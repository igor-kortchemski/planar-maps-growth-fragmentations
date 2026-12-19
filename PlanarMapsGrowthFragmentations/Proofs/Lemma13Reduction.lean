/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma13Approximation
public import PlanarMapsGrowthFragmentations.Proofs.Lemma13RootBlocks
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Reduction of Lemma 13 to expected boundary occupation and strict passage
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

universe u

namespace PlanarMapsGrowthFragmentations
namespace Lemma13Geometry

/-- The expected boundary count divided by the number of steps on the peeling time scale
tends to zero. -/
def BoundaryOccupation : Prop :=
  ∀ (A : PeelingAlgorithm), A.IsLayers → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
    ∀ (L : ℝ≥0) (K : ℕ),
      Tendsto (fun p : ℕ => ∫⁻ T, (boundaryVisits A (ε * p)
        ⌊(p : ℝ) ^ (3 / 2 : ℝ) * L⌋₊ K T : ℝ≥0∞) /
        ENNReal.ofReal ((p : ℝ) ^ (3 / 2 : ℝ)) ∂boltzmann p) atTop (𝓝 0)

/-- Markov's inequality turns the expected occupation estimate into the probability bound
used by the stopped height approximation. -/
theorem rootStoppedHeightApproximation_of_expected_boundary (hocc : BoundaryOccupation) :
    RootStoppedHeightApproximation := by
  apply rootStoppedHeightApproximation_of_boundary
  intro A hA ε hε he L K r hr
  let D (p : ℕ) (T : Triangulation) : ℝ≥0∞ :=
    (boundaryVisits A (ε * p) ⌊(p : ℝ) ^ (3 / 2 : ℝ) * L⌋₊ K T : ℝ≥0∞) /
      ENNReal.ofReal ((p : ℝ) ^ (3 / 2 : ℝ))
  have hm (p : ℕ) : Measurable (D p) :=
    (measurable_boundaryVisits hA _ _ _).div_const _
  have hr' : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hl := ENNReal.Tendsto.div_const (hocc A hA hε he L K) (Or.inr hr')
  rw [ENNReal.zero_div] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with p hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hscale : 0 < (p : ℝ) ^ (3 / 2 : ℝ) := by positivity
  have hne := (ENNReal.ofReal_pos.mpr hscale).ne'
  have hsub : {T | r * (p : ℝ) ^ (3 / 2 : ℝ) ≤
      boundaryVisits A (ε * p) ⌊(p : ℝ) ^ (3 / 2 : ℝ) * L⌋₊ K T} ⊆
      {T | ENNReal.ofReal r ≤ D p T} := by
    intro T ht
    apply (ENNReal.le_div_iff_mul_le (Or.inl hne) (Or.inl ENNReal.ofReal_ne_top)).mpr
    rw [← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal ht
  apply (measure_mono hsub).trans
  apply (ENNReal.le_div_iff_mul_le (Or.inl hr') (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [mul_comm]
  exact mul_meas_ge_le_lintegral (hm p) (ENNReal.ofReal r)

/-- Expected boundary occupation and strict passage imply the joint convergence of Lemma 13
with exactly its frozen normalization and stopping coordinates. -/
theorem lemma13_of_boundary_occupation (hpass : LimitStrictPassage.{u})
    (hocc : BoundaryOccupation) : Lemma13.{u} :=
  lemma13_of_stopped_height_approximation hpass
    (rootStoppedHeightApproximation_of_expected_boundary hocc)

end Lemma13Geometry
end PlanarMapsGrowthFragmentations
