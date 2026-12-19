/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaH3Terminal
public import PlanarMapsGrowthFragmentations.StageB.LemmaH1Potential

/-!
# The cumulative bad-contact reward

The small-ball terminal kernel costs at most the ordinary contact reward
times the boundary lower-tail factor. The uniform perimeter-spine
potential bound then controls the sum over possible terminal steps.
-/

@[expose] public section

open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace StageB.Corollary26.Annulus

open Lemma25Node K1Weights

/-- The terminal contact weight restricted to disks with a small ball at the
contact copy, normalized at the current inner perimeter. -/
noncomputable def badContactReward (p r s j : ℕ) : ℝ :=
  (∑' n, ENNReal.ofReal (criticalWeight ^ n) * (badTerminal n j p r s).ncard).toReal / C j

/-- At admissible residual radii and scales, the cumulative bad-contact reward has
the same boundary power-law factor, uniformly over starting perimeters and horizons. -/
theorem spineReward_badContact_le (hF : LemmaF.BoundarySmallBallTail) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ D : ℝ, 0 < D → ∃ K : ℝ, 0 < K ∧
      ∀ p r s n z : ℕ, 1 ≤ p → 1 ≤ r → 1 ≤ s → 1 ≤ z →
        C₀ * (s : ℝ) ≤ r → r * s ≤ p →
        spineReward (badContactReward p r s) n z ≤
          K * (p : ℝ) ^ 2 * Z p * ((s : ℝ) / r) ^ D := by
  obtain ⟨C₀, hC₀, hbd⟩ := badTerminal_mass_small hF
  obtain ⟨C, hC, hpot⟩ := spineReward_contact_le
  refine ⟨C₀, hC₀, fun D hD => ?_⟩
  obtain ⟨E, hE, hmass⟩ := hbd D hD
  refine ⟨C * E, mul_pos hC hE, fun p r s n z hp hr hs hz hscale hper => ?_⟩
  let η := E * ((s : ℝ) / r) ^ D
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hpoint (j : ℕ) (hj : 1 ≤ j) :
      badContactReward p r s j ≤ η * contactReward p j := by
    have hz' : 0 ≤ Z (j + p + 1) := (Z_pos partitionFunction (by omega)).le
    have hh := hmass j p r s hj hp hr hs hscale (by omega : r * s ≤ j + p + 1)
    change _ ≤ (p : ℝ≥0∞) * ENNReal.ofReal (Z (j + p + 1)) * ENNReal.ofReal η at hh
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg p),
      ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg p) hz')] at hh
    have hn := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (Nat.cast_nonneg p) hz') hη)] at hn
    unfold badContactReward contactReward
    exact (div_le_div_of_nonneg_right hn (C_pos hj).le).trans_eq (by ring)
  calc
    _ ≤ spineReward (fun j => η * contactReward p j) n z :=
      spineReward_mono hpoint n z hz
    _ ≤ η * (C * (p : ℝ) ^ 2 * Z p) := by
      rw [spineReward_mul]
      exact mul_le_mul_of_nonneg_left (hpot p n z hp hz) hη
    _ = _ := by dsimp [η]; ring

end StageB.Corollary26.Annulus
end PlanarMapsGrowthFragmentations
