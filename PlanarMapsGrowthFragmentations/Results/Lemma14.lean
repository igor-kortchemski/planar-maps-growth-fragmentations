/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma14

/-!
# Lemma 14
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations

/-- **Lemma 14**: the statement is `Lemma14`. -/
theorem lemma14 : Lemma14 := by
  have hc (m : ℕ) (hm : 1 ≤ m) := K1Weights.cycleWeight_comparison partitionFunction hm
  have hv (m : ℕ) (hm : 1 ≤ m) := K1Weights.volumeWeight_comparison hm
  refine MartingaleNode.lemma14_of_weights MartingaleNode.measurableSet_history
    (fun _ => K1Weights.volumeWeight_pos) (fun _ => K1Weights.volumeWeight_mean partitionFunction)
    (a := 1 / 6) (b := max 3 (√6 / √Real.pi)) (by norm_num) (by positivity)
    (fun m hm => (hv m hm).1) (fun m hm => (hv m hm).2.trans ?_) fun m hm => (hc m hm).2.trans ?_
  · gcongr
    exact le_max_left _ _
  · gcongr
    exact le_max_right _ _

end PlanarMapsGrowthFragmentations
