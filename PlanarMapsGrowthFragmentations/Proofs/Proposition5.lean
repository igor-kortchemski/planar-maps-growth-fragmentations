/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition5Compare

/-!
# Proof of Proposition 5: auxiliary results
-/


@[expose] public section

namespace PlanarMapsGrowthFragmentations

/-- The expected inner volume under the Boltzmann law is `volumeWeight`. -/
theorem proposition5_proof : Proposition5 := by
  intro p hp
  rw [← Proposition5Compare.meanTop_eq_volume (m := p) hp]
  unfold Proposition5Compare.meanTop
  apply MeasureTheory.lintegral_congr_ae
  filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T hT
  simp [Proposition5OneStep.canonicalInner, hT.1, hT.2]

end PlanarMapsGrowthFragmentations
