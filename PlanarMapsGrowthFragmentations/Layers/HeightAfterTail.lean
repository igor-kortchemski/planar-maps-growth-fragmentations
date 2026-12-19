/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.HeightAfterFillings
public import PlanarMapsGrowthFragmentations.Layers.HeightAfterGeometry
public import PlanarMapsGrowthFragmentations.Layers.HeightAfterStop
public import PlanarMapsGrowthFragmentations.Layers.HeightTailPeeling

/-!
# Height beyond a layer whose holes have small perimeters
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Corollary27Proof

/-- On the event of small perimeters at a given layer, the remaining height has a uniform tail. -/
theorem measure_height_after_layer_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : PeelingAlgorithm}, A.IsLayers → ∀ p : ℕ, 1 ≤ p →
      ∀ (r : ℕ) (ε δ : ℝ), 0 ≤ ε → 0 < δ →
      boltzmann p {T | (r : ℝ) + δ * √(p : ℝ) ≤ ((⨆ x, T.height x : ℕ) : ℝ) ∧
        ∀ c ∈ (A.exploreAt T (A.theta r T)).holes, (c.length : ℝ) ≤ ε * p} ≤
        ENNReal.ofReal (C * √ε / δ ^ 5) := by
  obtain ⟨K, hK, htail⟩ := HeightTail.T2b.boltzmann_height_tail
  refine ⟨18 * K, by positivity, ?_⟩
  intro A hA p hp r ε δ hε hδ
  let h : ℝ := δ * √(p : ℝ)
  let b : ℝ := ε * p
  let D : ℝ := K * √b / h ^ 5
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp
  have hh : 0 < h := mul_pos hδ (Real.sqrt_pos.mpr hp0)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have H := measure_small_final_hole_event_le (stopAtLayer A r) (b := b) p hp
    {T | (r : ℝ) + h ≤ ((⨆ x, T.height x : ℕ) : ℝ) ∧
      ∀ c ∈ (A.exploreAt T (A.theta r T)).holes, (c.length : ℝ) ≤ b}
    {T | ∃ x : T.Vertex, h ≤ (T.height x : ℝ)}
    (ENNReal.ofReal D) ENNReal.ofReal_ne_top
    (fun {_ _} hi ht => T2b.height_event_iso h hi ht)
    (fun T hT he => by
      let := hT
      obtain ⟨c, hc, t, ht, hv⟩ := tall_filling_at_layer hA r hh he.1
      exact ⟨c, final_stopAtLayer hA T r ▸ hc, he.2 c hc, t, hv, ht⟩)
    (fun q hq hqb => by
      refine (le_trans ?_ (htail q hq h hh)).trans ?_
      · apply measure_mono_ae
        filter_upwards [BoltzmannProbability.ae_finite_perimeter q] with T ht
        rintro ⟨x, hx⟩
        let := ht.1
        let : Finite T.Vertex := inferInstanceAs (Finite (Quotient _))
        exact hx.trans (by exact_mod_cast Finite.le_ciSup_of_le x le_rfl)
      · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg q),
          ← ENNReal.ofReal_mul hD]
        apply ENNReal.ofReal_le_ofReal
        dsimp [D]
        calc
          _ ≤ K * (q : ℝ) ^ 2 * √b / h ^ 5 := by gcongr
          _ = _ := by ring)
  rw [← ENNReal.ofReal_mul hD] at H
  have hs : (√(p : ℝ)) ^ 5 = (p : ℝ) ^ 2 * √(p : ℝ) := by
    linear_combination ((√(p : ℝ)) ^ 2 + (p : ℝ)) * √(p : ℝ) * Real.sq_sqrt hp0.le
  have heq : D * (18 * (p : ℝ) ^ 2) = 18 * K * √ε / δ ^ 5 := by
    dsimp [D, b, h]
    rw [mul_pow, hs, Real.sqrt_mul hε]
    field_simp [hδ.ne', hp0.ne', (Real.sqrt_pos.mpr hp0).ne']
  rwa [heq] at H

end Corollary27Proof
end PlanarMapsGrowthFragmentations
