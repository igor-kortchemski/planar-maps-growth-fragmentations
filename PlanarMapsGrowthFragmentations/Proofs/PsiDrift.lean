/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.ExponentsDrift

/-!
# Proof of `PsiDrift`: auxiliary results
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.K2

lemma hasDerivAt_Psi_zero : HasDerivAt Psi
    (-(8 / 3) + ∫ x, (1 - x + Real.log x) ∂nu) 0 := by
  unfold Psi
  have hlin : HasDerivAt (fun q : ℝ => -(8 / 3) * q) (-(8 / 3)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-(8 / 3 : ℝ))
  exact hlin.add hasDerivAt_integral_psi

lemma drift_negative : -(8 / 3 : ℝ) + 8 / 9 * (17 - 6 * Real.pi) < 0 := by
  nlinarith [Real.pi_gt_three]

lemma psiDrift_proof : PsiDrift := by
  exact ⟨hasDerivAt_Psi_zero, by rw [integral_drift_nu], drift_negative⟩

end PlanarMapsGrowthFragmentations.K2
