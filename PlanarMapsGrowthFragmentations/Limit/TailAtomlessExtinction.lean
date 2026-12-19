/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.GenerationsLifetimesMoments
public import PlanarMapsGrowthFragmentations.Limit.ExponentsGammaSign

/-!
# The sign input for the extinction estimates used in Lemma B5.1
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.TailAtomless

/-- The exponent `κ` is strictly negative throughout the open interval `(2,3)`. -/
theorem kappaNegative : Generations.KappaNegative := by
  intro q hq
  have hqgt : 3 / 2 < q := by linarith [hq.1]
  rw [K2.kappa_eq_gamma hqgt]
  have hnum : 0 < Real.Gamma (q - 3 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hden : Real.Gamma (q - 3) < 0 :=
    K2.Gamma_q_sub_three_neg_of_between hq.1 hq.2
  have hval : 4 * √Real.pi / 3 * (Real.Gamma (q - 3 / 2) / Real.Gamma (q - 3)) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (div_neg_of_pos_of_neg hnum hden)
  exact EReal.coe_lt_coe_iff.mpr hval

end PlanarMapsGrowthFragmentations.TailAtomless
