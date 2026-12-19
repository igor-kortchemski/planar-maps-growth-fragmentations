/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.EnumerationBasic
public import PlanarMapsGrowthFragmentations.Proofs.BoltzmannProbability
public import PlanarMapsGrowthFragmentations.Proofs.Proposition3FiniteTransport

/-!
# Boltzmann mass of exact-volume events

The real-valued estimates of `EnumerationBasic` are connected to the frozen Boltzmann measures.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace PlanarMapsGrowthFragmentations
namespace StageB

/-- The event consisting of finite triangulations with prescribed perimeter and internal volume is
measurable. -/
theorem measurableSet_finite_perimeter_innerVertices (n p : ℕ) :
    MeasurableSet {T : Triangulation | Finite T.Dart ∧ T.perimeter = p ∧ T.innerVertices = n} := by
  apply Proposition3Finite.measurable_finite_event p {T : Triangulation | T.innerVertices = n}
  intro V W h hV
  obtain ⟨e⟩ := Counting.iso_mapIso h
  exact e.innerVertices.symm.trans hV

private lemma countingLaw_volume_eq (n p : ℕ) :
    countingLaw n p {T : Triangulation | Finite T.Dart ∧ T.perimeter = p ∧ T.innerVertices = n} =
      ((triangulations n p).ncard : ℝ≥0∞) := by
  classical
  let := (Enumeration.finite_triangulations n p).fintype
  rw [countingLaw, Measure.sum_apply _ (measurableSet_finite_perimeter_innerVertices n p)]
  simp only [Measure.dirac_apply' _ (measurableSet_finite_perimeter_innerVertices n p),
    Set.indicator_apply, Pi.one_apply]
  have hmem (q : triangulations n p) :
      Quotient.out q.val ∈ {T : Triangulation |
        Finite T.Dart ∧ T.perimeter = p ∧ T.innerVertices = n} := Counting.out_spec q
  simp only [hmem, ↓reduceIte, tsum_fintype]
  simp [Set.ncard]

private lemma countingLaw_volume_eq_zero {n k p : ℕ} (hkn : k ≠ n) :
    countingLaw k p {T : Triangulation | Finite T.Dart ∧ T.perimeter = p ∧ T.innerVertices = n} =
      0 := by
  classical
  rw [countingLaw, Measure.sum_apply _ (measurableSet_finite_perimeter_innerVertices n p)]
  simp only [Measure.dirac_apply' _ (measurableSet_finite_perimeter_innerVertices n p),
    Set.indicator_apply, Pi.one_apply]
  have hmem (q : triangulations k p) :
      Quotient.out q.val ∉ {T : Triangulation |
        Finite T.Dart ∧ T.perimeter = p ∧ T.innerVertices = n} := by
    intro h
    exact hkn ((Counting.out_spec q).2.2.symm.trans h.2.2)
  simp [hmem]

/-- The mass formula for the exact number of internal vertices under the Boltzmann law. -/
theorem boltzmann_volume_eq (n p : ℕ) (hp : 1 ≤ p) :
    boltzmann p {T : Triangulation | Finite T.Dart ∧ T.perimeter = p ∧ T.innerVertices = n} =
      ENNReal.ofReal (volumeProbability n p) := by
  classical
  rw [boltzmann, Measure.sum_apply _ (measurableSet_finite_perimeter_innerVertices n p)]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [tsum_eq_single n]
  · rw [countingLaw_volume_eq]
    unfold volumeProbability
    have hw : 0 < criticalWeight := by unfold criticalWeight; positivity
    calc
      ENNReal.ofReal (criticalWeight ^ n / Z p) *
          ((triangulations n p).ncard : ℝ≥0∞) =
          ENNReal.ofReal (criticalWeight ^ n * ((triangulations n p).ncard : ℝ)) /
            ENNReal.ofReal (Z p) := by
        rw [ENNReal.ofReal_div_of_pos (K1Weights.Z_pos partitionFunction hp),
          ENNReal.ofReal_mul (pow_nonneg hw.le n),
          ENNReal.ofReal_pow hw.le, ENNReal.ofReal_natCast]
        simp only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
      _ = ENNReal.ofReal (criticalWeight ^ n * ((triangulations n p).ncard : ℝ) / Z p) :=
        (ENNReal.ofReal_div_of_pos (K1Weights.Z_pos partitionFunction hp)).symm
  · intro k hk
    rw [countingLaw_volume_eq_zero hk, mul_zero]

end StageB
end PlanarMapsGrowthFragmentations
