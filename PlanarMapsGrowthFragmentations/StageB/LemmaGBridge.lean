/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaGInputs
public import PlanarMapsGrowthFragmentations.StageB.LemmaE2

/-!
# The inputs E1 and E2 of Lemma G1

The statements `LemmaG.E1` and `LemmaG.E2`, which Lemma G1 takes as hypotheses, follow from
the proved Lemmas E1 and E2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace StageB.LemmaG

/-- Lemma E1 in the form used by Lemma G1. -/
theorem e1_proved : E1 := by
  obtain ⟨γ, K, hγ, hK, h⟩ := LemmaE1.cond_smallMeanLine_le
  exact ⟨γ, K, hγ, hK, fun A μ hμ τ hτ n hn S hS => h A μ hμ τ hτ n hn S hS⟩

/-- Lemma E2 in the form used by Lemma G1. -/
theorem e2_proved : E2 := by
  obtain ⟨c, C, hc, hC, h⟩ := LemmaE2.uipt_manySmallHoles
  refine ⟨c, max C 1, hc, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun A μ hμ m L hm _ => ?_⟩
  refine le_trans (measure_mono ?_) ((h A μ hμ m hm L).trans ?_)
  · rintro T ⟨k, hL, hk⟩
    exact ⟨k, hk, hL⟩
  · gcongr
    exact le_max_left _ _

end StageB.LemmaG
end PlanarMapsGrowthFragmentations
