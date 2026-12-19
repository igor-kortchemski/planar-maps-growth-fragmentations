/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.MartingaleStopping

/-!
# The Boltzmann filling law at a stopping time
-/

@[expose] public section

open Set MeasureTheory
open scoped BigOperators ENNReal

namespace PlanarMapsGrowthFragmentations
namespace MartingaleNode

open PeelingD2 Proposition3Finite

/-- A positive-mass stopped class admits a deterministic-time representative of the law's
perimeter. -/
theorem exists_stopped_representative (A : PeelingAlgorithm) {p : ℕ} {μ : Measure Triangulation}
    (hp : ∀ᵐ T ∂μ, T.perimeter = p) {τ : Triangulation → WithTop ℕ}
    (hτ : IsStoppingTime A.filtration τ) (T₀ : Triangulation) (k : ℕ)
    (hpos : 0 < μ {U | τ U ≠ ⊤ ∧ (A.explore T₀ k).Same (A.exploreAt U (τ U))}) :
    ∃ (T : Triangulation) (n : ℕ), T.perimeter = p ∧ (A.explore T₀ k).Same (A.explore T n) ∧
      {U | τ U ≠ ⊤ ∧ (A.explore T₀ k).Same (A.exploreAt U (τ U))} =
        {U | (A.explore T n).Same (A.explore U n)} ∧
      ∀ U, (A.explore T n).Same (A.explore U n) → τ U = n := by
  let S := {U | τ U ≠ ⊤ ∧ (A.explore T₀ k).Same (A.exploreAt U (τ U))}
  have h : ∃ T ∈ S, T.perimeter = p := by
    by_contra! h
    have hz : ∀ᵐ T ∂μ, T ∉ S := hp.mono fun T hT hS => h T hS hT
    exact hpos.ne' (by simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hz)
  obtain ⟨T, ⟨ht, hs⟩, hT⟩ := h
  lift τ T to ℕ using ht with n hn
  change (A.explore T₀ k).Same (A.explore T n) at hs
  exact ⟨T, n, hT, hs, stopped_history_eq A hτ hn.symm hs⟩

/-- Proposition 3 gives the joint law of ordered Boltzmann fillings at any stopping time. -/
theorem fillingsAtStoppingTime_proof : FillingsAtStoppingTime := by
  intro A p _ τ hτ T₀ k
  dsimp only
  intro hpos B hB
  have hp := (BoltzmannProbability.ae_finite_perimeter p).mono fun _ hT => hT.2
  obtain ⟨T, n, hT, hh, hS, hτn⟩ := exists_stopped_representative A hp hτ T₀ k hpos
  have he : {U ∈ {U | τ U ≠ ⊤ ∧ (A.explore T₀ k).Same (A.exploreAt U (τ U))} |
        ∀ i c, (A.exploreAt U (τ U)).holes[i]? = some c → ∃ t ∈ B i, U.IsFilling c t} =
      fillingEvent A n (A.explore T n) B := by
    rw [hS]
    ext U
    change ((A.explore T n).Same (A.explore U n) ∧ _) ↔
      ((A.explore T n).Same (A.explore U n) ∧ _)
    apply and_congr_right
    intro hU
    rw [hτn U hU]
    rfl
  rw [he, hS, ← hT]
  rw [((proposition3_finite reachableRegions A T n).2 B hB)]
  obtain ⟨f, hf⟩ := hh
  congr 1
  let a := WithHoles.across f
  have heq (L : List (List T₀.Dart)) :
      (∏ i : Fin (L.map (List.map a)).length,
        boltzmann (L.map (List.map a))[i].length (B i)) =
        ∏ i : Fin L.length, boltzmann L[i].length (B i) := by
    rw [← Fin.prod_congr' (fun i : Fin (L.map (List.map a)).length =>
      boltzmann (L.map (List.map a))[i].length (B i)) (List.length_map _).symm]
    apply Finset.prod_congr rfl
    intro i _
    simp
  let product (L : List (List T.Dart)) : ℝ≥0∞ :=
    ∏ i : Fin L.length, boltzmann L[i].length (B i)
  change product (A.explore T n).holes = _
  rw [hf.holes]
  exact heq _

end MartingaleNode
end PlanarMapsGrowthFragmentations
