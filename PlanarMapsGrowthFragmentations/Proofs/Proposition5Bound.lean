/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition5Root

/-!
# The truncated one-step upper recurrence
-/

@[expose] public section

open MeasureTheory Set Function
open scoped Classical ENNReal BigOperators

namespace PlanarMapsGrowthFragmentations
namespace Proposition5Bound

open PeelingD2 RootStep BoltzmannProbability Triangulation
open Proposition5OneStep Proposition5Root

private lemma grow_bound (q N : ℕ) (hq : 1 ≤ q) :
    (∫⁻ U in growEvent q 0 Set.univ, (truncatedInner q N U : ℝ≥0∞) ∂boltzmann q) ≤
      ENNReal.ofReal (bNew q) *
        (1 + ∫⁻ U, (truncatedInner (q + 1) N U : ℝ≥0∞) ∂boltzmann (q + 1)) := by
  rw [integral_grow q N hq]
  gcongr
  let := boltzmannProbability (q + 1) (by omega)
  calc
    _ ≤ ∫⁻ U, ((truncatedInner (q + 1) N U : ℝ≥0∞) + 1) ∂boltzmann (q + 1) := by
      apply lintegral_mono
      intro U
      change ((min (canonicalInner (q + 1) U + 1) N : ℕ) : ℝ≥0∞) ≤
        ((min (canonicalInner (q + 1) U) N : ℕ) : ℝ≥0∞) + 1
      exact_mod_cast show min (canonicalInner (q + 1) U + 1) N ≤
        min (canonicalInner (q + 1) U) N + 1 by omega
    _ = _ := by
      have hG : Measurable (fun U : Triangulation =>
          (truncatedInner (q + 1) N U : ℝ≥0∞)) :=
        measurable_from_nat.comp (measurable_truncatedInner (q + 1) N)
      rw [lintegral_add_left hG]
      simp [add_comm]

private lemma split_bound (q j N : ℕ) (hj : j < q) :
    (∫⁻ U in splitEvent q 0 j Set.univ Set.univ,
        (truncatedInner q N U : ℝ≥0∞) ∂boltzmann q) ≤
      ENNReal.ofReal (bSplit q j) *
        ((∫⁻ U, (truncatedInner (j + 1) N U : ℝ≥0∞) ∂boltzmann (j + 1)) +
          ∫⁻ U, (truncatedInner (q - j) N U : ℝ≥0∞) ∂boltzmann (q - j)) := by
  rw [integral_split q j N hj]
  gcongr
  let := boltzmannProbability (j + 1) (by omega)
  let := boltzmannProbability (q - j) (by omega)
  have hA : Measurable (fun z : Triangulation × Triangulation =>
      (truncatedInner (j + 1) N z.1 : ℝ≥0∞)) :=
    measurable_from_nat.comp ((measurable_truncatedInner (j + 1) N).comp measurable_fst)
  have hB : Measurable (fun z : Triangulation × Triangulation =>
      (truncatedInner (q - j) N z.2 : ℝ≥0∞)) :=
    measurable_from_nat.comp ((measurable_truncatedInner (q - j) N).comp measurable_snd)
  calc
    _ ≤ ∫⁻ z, ((truncatedInner (j + 1) N z.1 : ℝ≥0∞) +
        (truncatedInner (q - j) N z.2 : ℝ≥0∞)) ∂
          (boltzmann (j + 1)).prod (boltzmann (q - j)) := by
      apply lintegral_mono
      intro z
      change ((min (canonicalInner (j + 1) z.1 + canonicalInner (q - j) z.2) N : ℕ) : ℝ≥0∞) ≤
        ((min (canonicalInner (j + 1) z.1) N : ℕ) : ℝ≥0∞) +
          ((min (canonicalInner (q - j) z.2) N : ℕ) : ℝ≥0∞)
      rw [← Nat.cast_add]
      exact_mod_cast show min (canonicalInner (j + 1) z.1 + canonicalInner (q - j) z.2) N ≤
        min (canonicalInner (j + 1) z.1) N + min (canonicalInner (q - j) z.2) N by omega
    _ = _ := by
      rw [lintegral_add_left hA, lintegral_prod _ hA.aemeasurable,
        lintegral_prod _ hB.aemeasurable]
      simp only [lintegral_const, measure_univ, mul_one]

/-- The truncated mean is bounded above by one application of the branching operator. -/
theorem integral_truncated_recurrence_le (q N : ℕ) (hq : 1 ≤ q) :
    (∫⁻ U, (truncatedInner q N U : ℝ≥0∞) ∂boltzmann q) ≤
      ENNReal.ofReal (bNew q) *
          (1 + ∫⁻ U, (truncatedInner (q + 1) N U : ℝ≥0∞) ∂boltzmann (q + 1)) +
        ∑ j ∈ Finset.range q, ENNReal.ofReal (bSplit q j) *
          ((∫⁻ U, (truncatedInner (j + 1) N U : ℝ≥0∞) ∂boltzmann (j + 1)) +
            ∫⁻ U, (truncatedInner (q - j) N U : ℝ≥0∞) ∂boltzmann (q - j)) := by
  rw [integral_root_partition q N hq]
  apply add_le_add (grow_bound q N hq)
  refine (Finset.sum_le_sum fun (j : Fin q) _ => split_bound q j N j.isLt).trans ?_
  rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_le_sum
  intro i hi
  simp [Finset.mem_range.mp hi]

end Proposition5Bound
end PlanarMapsGrowthFragmentations
