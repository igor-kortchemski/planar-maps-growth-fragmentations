/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma20

/-!
# Lemma 20
-/

@[expose] public section

universe u

namespace PlanarMapsGrowthFragmentations

/-- **Lemma 20**: the statement is `Lemma20`. -/
theorem lemma20 : Lemma20.{u} := by
  intro Ω _ μ _ ξ hξ
  have hγ : (0 : ℝ) < 1 / 2 := by norm_num
  have ht : 0 < tTri := div_pos (NNReal.sqrt_pos.mpr (by norm_num))
    (mul_pos (by norm_num) (NNReal.sqrt_pos.mpr NNReal.pi_pos))
  have ha : 0 < aTri := by
    unfold aTri
    positivity
  have hc : 0 < 2 * tTri / aTri := div_pos (mul_pos (by norm_num) ht) ha
  exact Generations.lemma20_of_inputs hξ hγ hc (CellCanonical.cellGenerationLaw hξ hγ hc)
    Generations.kappaNegative

end PlanarMapsGrowthFragmentations
