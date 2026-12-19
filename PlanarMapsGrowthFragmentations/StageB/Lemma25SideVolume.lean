/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.EnumerationProbability

/-!
# Volume in the finite side hole for Lemma 25

The enumeration bound gives a uniform positive probability that a disk contains at least
the square of its perimeter in internal vertices.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators Real

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

/-- Uniform lower bound on the chance that the side hole has at least the target
volume, when the target perimeter is at most that of the side hole. -/
theorem boltzmann_side_volume_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ p b : ℕ, 1 ≤ b → p ≤ b →
      ENNReal.ofReal c ≤ boltzmann b {T | Finite T.Dart ∧ T.perimeter = b ∧
        p ^ 2 ≤ T.innerVertices} := by
  obtain ⟨a, ha, hlower⟩ := StageB.volumeProbability_lower
  let k := √6 / (18 * √Real.pi)
  let c := a * k * (2 : ℝ) ^ (-(5 / 2) : ℝ)
  have hc : 0 < c := by dsimp [c, k]; positivity
  refine ⟨c, hc, fun p b hb hp => ?_⟩
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  let S := Finset.Ico (b ^ 2) (2 * b ^ 2)
  let E (n : ℕ) : Set Triangulation :=
    {T | Finite T.Dart ∧ T.perimeter = b ∧ T.innerVertices = n}
  have hdis : PairwiseDisjoint (↑S : Set ℕ) E := by
    intro n _ m _ hnm
    exact Set.disjoint_left.mpr fun _ hn hm => hnm (hn.2.2.symm.trans hm.2.2)
  have hsub : (⋃ n ∈ S, E n) ⊆ {T : Triangulation |
      Finite T.Dart ∧ T.perimeter = b ∧ p ^ 2 ≤ T.innerVertices} := by
    intro T hT
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hT
    obtain ⟨hnS, ⟨hfin, hper, hnVol⟩⟩ := Set.mem_iUnion.mp hn
    have h := (Finset.mem_Ico.mp hnS).1
    exact ⟨hfin, hper, hnVol ▸ (Nat.pow_le_pow_left hp 2).trans h⟩
  refine le_trans ?_ (measure_mono hsub)
  rw [measure_biUnion_finset hdis
    (fun n _ => StageB.measurableSet_finite_perimeter_innerVertices n b)]
  have hfixed (n : ℕ) (hn : n ∈ S) : c / (b : ℝ) ^ 2 ≤ StageB.volumeProbability n b := by
    have hn' := Finset.mem_Ico.mp hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (pow_pos hb 2 |>.trans_le hn'.1)
    have hn2 : (n : ℝ) ≤ 2 * (b : ℝ) ^ 2 := by exact_mod_cast hn'.2.le
    have hr := Real.rpow_le_rpow_of_nonpos hn0 hn2 (by norm_num : -(5 / 2 : ℝ) ≤ 0)
    have hf := (K1Weights.cycleWeight_comparison partitionFunction hb).1
    have he : (2 * (b : ℝ) ^ 2) ^ (-(5 / 2) : ℝ) =
        (2 : ℝ) ^ (-(5 / 2) : ℝ) / (b : ℝ) ^ 5 := by
      rw [Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_natCast (b : ℝ) 2, ← Real.rpow_mul hb'.le]
      norm_num
      exact (div_eq_mul_inv _ _).symm
    calc
      _ = a * (k * (b : ℝ) ^ 3) * ((2 * (b : ℝ) ^ 2) ^ (-(5 / 2) : ℝ)) := by
        rw [he]
        dsimp [c]
        field_simp
      _ ≤ a * cycleWeight b * (n : ℝ) ^ (-(5 / 2) : ℝ) := by
        have hcf : 0 ≤ k * (b : ℝ) ^ 3 := by dsimp [k]; positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left hf ha.le) hr
          (by positivity) (mul_nonneg ha.le (hcf.trans hf))
      _ ≤ _ := hlower n b hb hn'.1
  calc
    ENNReal.ofReal c = ∑ n ∈ S, ENNReal.ofReal (c / (b : ℝ) ^ 2) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.sum_const,
        nsmul_eq_mul]
      have hcard : S.card = b ^ 2 := by
        dsimp [S]
        rw [Nat.card_Ico]
        omega
      rw [hcard, Nat.cast_pow]
      congr 1
      field_simp
    _ ≤ _ := Finset.sum_le_sum fun n hn => by
      rw [show boltzmann b (E n) = ENNReal.ofReal (StageB.volumeProbability n b) from
        StageB.boltzmann_volume_eq n b hb]
      exact ENNReal.ofReal_le_ofReal (hfixed n hn)

end Lemma25Node
end PlanarMapsGrowthFragmentations
