/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.MartingaleInputs
public import PlanarMapsGrowthFragmentations.Proofs.FillingsAtStoppingTime

/-!
# The exploration law at a stopping time
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace MartingaleNode

open PeelingD2 Proposition3Finite WithHoles

private theorem partition_product_eq {A : PeelingAlgorithm} {T U : Triangulation} {k n : ℕ}
    (h : (A.explore T k).Same (A.explore U n)) :
    ((A.explore T k).holes.map fun c => Z c.length).prod =
      ((A.explore U n).holes.map fun c => Z c.length).prod := by
  simpa only [List.map_map, Function.comp_def] using
    congrArg (fun l : List ℕ => (l.map Z).prod) (same_perimeters h)

/-- The Boltzmann part of Corollary 4 follows from the mass formula for a deterministic history. -/
theorem corollary4_boltzmann (A : PeelingAlgorithm) (p : ℕ)
    (τ : Triangulation → WithTop ℕ) (hτ : IsStoppingTime A.filtration τ)
    (T₀ : Triangulation) (k : ℕ) :
    let S := {T | τ T ≠ ⊤ ∧ (A.explore T₀ k).Same (A.exploreAt T (τ T))}
    0 < boltzmann p S →
      boltzmann p S = ENNReal.ofReal (boltzmannWeight p (A.explore T₀ k)) := by
  dsimp only
  intro hpos
  have hp := (BoltzmannProbability.ae_finite_perimeter p).mono fun _ hT => hT.2
  obtain ⟨T, n, hT, hh, hs, _⟩ := exists_stopped_representative A hp hτ T₀ k hpos
  rw [hs, ← hT, (proposition3_finite reachableRegions A T n).1, hT]
  unfold boltzmannWeight
  rw [same_innerVertices reachableRegions (explore_reachable A T₀ k)
    (explore_reachable A T n) hh, partition_product_eq hh]

/-- The UIPT mass of the initial state implies support on its claimed perimeter. -/
theorem ae_uipt_perimeter
    (hmeas : ∀ (A : PeelingAlgorithm) (T₀ : Triangulation) (n : ℕ),
      MeasurableSet {T : Triangulation | (A.explore T₀ n).Same (A.explore T n)})
    (huipt : ∀ (A : PeelingAlgorithm) (μ : Measure Triangulation) (T : Triangulation)
        (n : ℕ), IsUIPT T.perimeter μ →
      μ {U | (A.explore T n).Same (A.explore U n)} =
        ENNReal.ofReal (uiptWeight T.perimeter (A.explore T n)))
    (A : PeelingAlgorithm) (p : ℕ) (hp : 1 ≤ p) (μ : Measure Triangulation) (hμ : IsUIPT p μ) :
    ∀ᵐ T ∂μ, T.perimeter = p := by
  let := boltzmannProbability p hp
  let := hμ.1
  obtain ⟨T, _, hT⟩ := (BoltzmannProbability.ae_finite_perimeter p).exists
  have he := huipt A μ T 0 (hT.symm ▸ hμ)
  have hc : C p ≠ 0 := by unfold C; positivity
  have hz : Z p ≠ 0 := (Z_pos hp).ne'
  have hw : uiptWeight T.perimeter (A.explore T 0) = 1 := by
    unfold uiptWeight
    rw [PeelingAlgorithm.explore, innerVertices_start]
    simp [start, length_boundary, hT]
    field_simp
  rw [hw, ENNReal.ofReal_one] at he
  have hs := (ae_mem_iff_measure_eq (hmeas A T 0).nullMeasurableSet).mpr
    (he.trans measure_univ.symm)
  exact hs.mono fun U hU => (perimeter_eq_of_history A hU).symm.trans hT

/-- Corollary 4 given the UIPT mass formula at deterministic times. -/
theorem corollary4_of_uipt_history
    (hmeas : ∀ (A : PeelingAlgorithm) (T₀ : Triangulation) (n : ℕ),
      MeasurableSet {T : Triangulation | (A.explore T₀ n).Same (A.explore T n)})
    (huipt : ∀ (A : PeelingAlgorithm) (μ : Measure Triangulation) (T : Triangulation)
        (n : ℕ), IsUIPT T.perimeter μ →
      μ {U | (A.explore T n).Same (A.explore U n)} =
        ENNReal.ofReal (uiptWeight T.perimeter (A.explore T n))) :
    Corollary4 := by
  intro A p hp τ hτ T₀ k
  dsimp only
  refine ⟨corollary4_boltzmann A p τ hτ T₀ k, ?_⟩
  intro μ hμ hpos
  obtain ⟨T, n, hT, hh, hs, _⟩ :=
    exists_stopped_representative A (ae_uipt_perimeter hmeas huipt A p hp μ hμ) hτ T₀ k hpos
  rw [hs, huipt A μ T n (hT.symm ▸ hμ), hT]
  unfold uiptWeight
  rw [same_innerVertices reachableRegions (explore_reachable A T₀ k)
    (explore_reachable A T n) hh, partition_product_eq hh]
  have hw := congrArg (fun l : List ℕ => (l.map cycleWeight).sum) (same_perimeters hh)
  simpa only [cycleWeight, List.map_map, Function.comp_def] using
    congrArg (fun w : ℝ => ENNReal.ofReal
      (criticalWeight ^ (A.explore T n).innerVertices / C p *
        ((A.explore T n).holes.map fun c => Z c.length).prod * w)) hw.symm

end MartingaleNode
end PlanarMapsGrowthFragmentations
