/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaH3Completion
public import PlanarMapsGrowthFragmentations.StageB.Amplification
public import PlanarMapsGrowthFragmentations.Results.Corollary4

/-!
# The UIPT bound for sums over stopped histories

The annular completion weights for disjoint stopped histories are dominated
by the UIPT measure of their union. If the histories force a small UIPT root
ball, the root-volume lower tail bounds that sum.
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace StageB.Corollary26

universe u

open Amplification

/-- The UIPT event used to control histories that stop without contact. -/
def rootSmallBall (r s : ℕ) : Set Triangulation :=
  {T | (vertexBall T.graph (T.origin T.root) r).ncard ≤ s ^ 4}

/-- The root-volume lower tail for the UIPT of perimeter one. -/
def RootVolumeLowerTail (μ : Measure Triangulation) : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ D : ℝ, 0 < D → ∃ K : ℝ, 0 < K ∧
    ∀ r s : ℕ, 1 ≤ s → C₀ * (s : ℝ) ≤ r →
      μ (rootSmallBall r s) ≤ ENNReal.ofReal (K * ((s : ℝ) / r) ^ D)

/-- The normalized mass from counting completions of a fixed observed history
with the outer boundary in one outstanding hole. -/
noncomputable def annularHistoryWeight {T : RootedMap} (p : ℕ) (H : WithHoles T) : ℝ :=
  (criticalWeight ^ H.innerVertices / Z p) *
    Annulus.completionWeight p (fun i : Fin H.holes.length => H.holes[i].length)

/-- Domination of the annular completion-weight sum by the UIPT at a stopping time.
The positivity condition is that used in the stopped history law. -/
theorem sum_annularHistoryWeight_le :
    ∃ K : ℝ, 0 < K ∧ ∀ {ι : Type u} [Countable ι]
      (μ : Measure Triangulation) (A : PeelingAlgorithm) (τ : Triangulation → WithTop ℕ)
      (T₀ : ι → Triangulation) (n : ι → ℕ) (p : ℕ),
      IsUIPT 1 μ → IsStoppingTime A.filtration τ → 1 ≤ p →
      (∀ i, (T₀ i).perimeter = 1) →
      (∀ i, ∀ j : Fin (A.explore (T₀ i) (n i)).holes.length,
        1 ≤ (A.explore (T₀ i) (n i)).holes[j].length) →
      let S : ι → Set Triangulation := fun i =>
        {T | τ T ≠ ⊤ ∧ (A.explore (T₀ i) (n i)).Same (A.exploreAt T (τ T))}
      (∀ i, 0 < μ (S i)) → (∀ i, MeasurableSet (S i)) →
      Pairwise (fun i j => Disjoint (S i) (S j)) →
      (∑' i, ENNReal.ofReal (annularHistoryWeight p (A.explore (T₀ i) (n i)))) ≤
        ENNReal.ofReal (K * (p : ℝ) ^ 2) * μ (⋃ i, S i) := by
  obtain ⟨K, hK, hh⟩ := Annulus.normalized_completionWeight_le
  refine ⟨K, hK, fun {_} _ μ A τ T₀ n p hu hs hp hT hper => ?_⟩
  dsimp only
  intro hpos hm hdisj
  rw [MeasureTheory.measure_iUnion hdisj hm, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  have he := (corollary4 A 1 (by decide) τ hs (T₀ i) (n i)).2 μ hu (hpos i)
  rw [he, ← ENNReal.ofReal_mul (by positivity : 0 ≤ K * (p : ℝ) ^ 2)]
  exact ENNReal.ofReal_le_ofReal (hh (A.explore (T₀ i) (n i)) p hp (hper i))

/-- If the stopped histories are contained in an event with the UIPT root-volume
lower tail, their normalized completion-weight sum has the same power decay. -/
theorem sum_noContactWeight_le (μ : Measure Triangulation) (h₂ : RootVolumeLowerTail μ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ D : ℝ, 0 < D → ∃ K : ℝ, 0 < K ∧
      ∀ {ι : Type u} [Countable ι] (A : PeelingAlgorithm)
        (τ : Triangulation → WithTop ℕ) (T₀ : ι → Triangulation)
        (n : ι → ℕ) (p r s : ℕ),
        IsUIPT 1 μ → IsStoppingTime A.filtration τ → 1 ≤ p → 1 ≤ s → C₀ * (s : ℝ) ≤ r →
        (∀ i, (T₀ i).perimeter = 1) →
        (∀ i, ∀ j : Fin (A.explore (T₀ i) (n i)).holes.length,
          1 ≤ (A.explore (T₀ i) (n i)).holes[j].length) →
        let S : ι → Set Triangulation := fun i =>
          {T | τ T ≠ ⊤ ∧ (A.explore (T₀ i) (n i)).Same (A.exploreAt T (τ T))}
        (∀ i, 0 < μ (S i)) → (∀ i, MeasurableSet (S i)) →
        Pairwise (fun i j => Disjoint (S i) (S j)) →
        (⋃ i, S i) ⊆ rootSmallBall r s →
        (∑' i, ENNReal.ofReal (annularHistoryWeight p (A.explore (T₀ i) (n i)))) ≤
          ENNReal.ofReal (K * (p : ℝ) ^ 2 * ((s : ℝ) / r) ^ D) := by
  obtain ⟨C₀, hC₀, hroot⟩ := h₂
  obtain ⟨C, hC, hhist⟩ := sum_annularHistoryWeight_le
  refine ⟨C₀, hC₀, fun D hD => ?_⟩
  obtain ⟨E, hE, htail⟩ := hroot D hD
  refine ⟨C * E, mul_pos hC hE,
    fun {_} _ A τ T₀ n p r s hu hτ hp hs hscale hT hper => ?_⟩
  dsimp only
  intro hpos hm hdisj hb
  have hhist' := hhist μ A τ T₀ n p hu hτ hp hT hper hpos hm hdisj
  refine hhist'.trans ?_
  have hprob := (measure_mono hb).trans (htail r s hs hscale)
  refine (mul_right_mono hprob).trans_eq ?_
  change ENNReal.ofReal (C * (p : ℝ) ^ 2) * ENNReal.ofReal (E * ((s : ℝ) / r) ^ D) = _
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ C * (p : ℝ) ^ 2)]
  congr 1
  ring

end StageB.Corollary26
end PlanarMapsGrowthFragmentations
