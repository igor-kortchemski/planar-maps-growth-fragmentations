/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.Lemma25DaughterTrial
public import PlanarMapsGrowthFragmentations.StageB.Lemma25PolicyFreeze

/-!
# The mass of a successful staged exploration
-/

@[expose] public section

open MeasureTheory Set
open scoped Classical ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

open StatefulPeeling

/-- Under the Boltzmann monogon law the staged exploration succeeds with
probability at least a positive constant times the inverse cube of the target. -/
theorem boltzmann_staged_success_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, 16 ≤ p →
      ENNReal.ofReal (c / (p : ℝ) ^ 3) ≤ boltzmann 1 (stagedSuccessPiece p).event := by
  obtain ⟨a, ha, hentry⟩ := boltzmann_policy_enters_daughter_ge
  obtain ⟨b, hb, htrial⟩ := daughter_trial_history_success
  refine ⟨a * b, mul_pos ha hb, fun p hp => ?_⟩
  let P := largeHolePolicy p
  let good T n := ActualHistory p T n ∧ DaughterTrialAt p T n (32 * p)
  rw [mul_comm a b, mul_div_assoc, ENNReal.ofReal_mul hb.le, mul_comm]
  refine (mul_le_mul_left (hentry p (by omega)) _).trans ?_
  apply history_first_lower P (ENNReal.ofReal b) (stagedSuccessPiece p).measurable_event good
  · intro T hT _ _
    obtain ⟨n, i, hs, hi, hmem, hfind, hall⟩ := hT
    have hnone : (phasePerimeters p T n).findIdx? (fun z => decide (z < 32 * p)) = none := by
      apply List.findIdx?_eq_none_iff.mpr
      intro z hz
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hz
      simp [hall c hc]
    refine ⟨n, hs, i, hi, Or.inr ?_⟩
    change (phaseRun p T n).2 = .freeze at hmem
    change (phasePerimeters p T n).findIdx? (fun z => decide (z = 32 * p)) = some i at hfind
    simp [phaseAt, hmem, resolveLargeHoleStage, hnone, hfind]
  · intro T U n hf _ hm hg
    let : Finite T.Dart := hf
    obtain ⟨hmem, hq, _⟩ := phase_history_data hg.1 hm
    obtain ⟨i, hi, hs⟩ := hg.2
    have hstage : phaseAt p T n = phaseAt p U n := by
      simp only [phaseAt, hmem, hq]
    exact ⟨history_steps P hg.1 hm, i, hq ▸ hi, hs.imp (fun h => hmem ▸ h) (fun h => hstage ▸ h)⟩
  · exact fun T n hf ht hg => htrial p hp T n hf ht hg.1 hg.2

end Lemma25Node
end PlanarMapsGrowthFragmentations
