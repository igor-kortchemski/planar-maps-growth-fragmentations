/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaH1Recursion

/-!
# Annular completion weights for explored histories

A history before contact has one annular completion and ordinary disk
completions in every other hole. Summing over the choice of the annular
hole produces the same perimeter factor as the UIPT weight.
-/

@[expose] public section

open scoped BigOperators Classical

namespace PlanarMapsGrowthFragmentations
namespace StageB.Corollary26.Annulus

open K1Weights

/-- Weight of completions when exactly one hole contains the outer boundary.
Hole indices retain their multiplicity when some perimeters agree. -/
noncomputable def completionWeight {ι : Type*} [Fintype ι] (p : ℕ) (perim : ι → ℕ) : ℝ :=
  ∑ j, partition (perim j) p * ∏ i ∈ Finset.univ.erase j, Z (perim i)

/-- The cylinder bound dominates the annular completion weight by the disk
completion weight multiplied by the UIPT marking factor. -/
theorem completionWeight_le :
    ∃ K : ℝ, 0 < K ∧ ∀ {ι : Type} [Fintype ι] (p : ℕ) (perim : ι → ℕ),
      1 ≤ p → (∀ i, 1 ≤ perim i) →
      completionWeight p perim ≤
        K * (p : ℝ) ^ 2 * Z p * (∏ i, Z (perim i)) * ∑ j, cycleWeight (perim j) := by
  obtain ⟨K, hK, hpart⟩ := partition_le
  refine ⟨K, hK, fun {_} _ p perim hp hper => ?_⟩
  unfold completionWeight
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hz : 0 < Z (perim j) := Z_pos partitionFunction (hper j)
  have he (i : _) (_ : i ∈ Finset.univ.erase j) : 0 ≤ Z (perim i) :=
    (Z_pos partitionFunction (hper i)).le
  calc
    _ ≤ (K * C (perim j) * (p : ℝ) ^ 2 * Z p) *
        ∏ i ∈ Finset.univ.erase j, Z (perim i) :=
      mul_le_mul_of_nonneg_right (hpart (perim j) p (hper j) hp) (Finset.prod_nonneg he)
    _ = _ := by
      rw [← Finset.prod_erase_mul _ _ hj, cycleWeight]
      field_simp

/-- After multiplying by the weight of the revealed map and dividing by the disk
partition function, the completion bound is a constant times the UIPT weight. -/
theorem normalized_completionWeight_le :
    ∃ K : ℝ, 0 < K ∧ ∀ {T : RootedMap} (H : WithHoles T) (p : ℕ), 1 ≤ p →
      (∀ i : Fin H.holes.length, 1 ≤ H.holes[i].length) →
      (criticalWeight ^ H.innerVertices / Z p) *
        completionWeight p (fun i : Fin H.holes.length => H.holes[i].length) ≤
          K * (p : ℝ) ^ 2 * uiptWeight 1 H := by
  obtain ⟨K, hK, hcomp⟩ := completionWeight_le
  have hc : 0 < C 1 := C_pos (by decide)
  refine ⟨K * C 1, mul_pos hK hc, fun H p hp hper => ?_⟩
  let ℓ := fun i : Fin H.holes.length => H.holes[i].length
  have hz : 0 < Z p := Z_pos partitionFunction hp
  have hw : 0 < criticalWeight := by unfold criticalWeight; positivity
  calc
    _ ≤ (criticalWeight ^ H.innerVertices / Z p) *
        (K * (p : ℝ) ^ 2 * Z p * (∏ i, Z (ℓ i)) * ∑ j, cycleWeight (ℓ j)) :=
      mul_le_mul_of_nonneg_left (hcomp p ℓ hp hper) (by positivity)
    _ = _ := by
      unfold ℓ
      have hprod : (∏ i : Fin H.holes.length, Z H.holes[i].length) =
          (H.holes.map fun c => Z c.length).prod :=
        Fin.prod_univ_fun_getElem H.holes (fun c => Z c.length)
      have hsum : (∑ i : Fin H.holes.length, cycleWeight H.holes[i].length) =
          (H.holes.map fun c => cycleWeight c.length).sum :=
        Fin.sum_univ_fun_getElem H.holes (fun c => cycleWeight c.length)
      rw [hprod, hsum]
      unfold uiptWeight cycleWeight
      field_simp

end StageB.Corollary26.Annulus
end PlanarMapsGrowthFragmentations
