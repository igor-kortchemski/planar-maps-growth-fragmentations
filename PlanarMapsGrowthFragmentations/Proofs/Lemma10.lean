/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma10Cubic
public import PlanarMapsGrowthFragmentations.Results.PartitionFunction

/-!
# Proof of Lemma 10
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations.Lemma10Proof

/-- Lemma 10 follows from quadratic-test convergence and the corrected logarithmic drift. -/
theorem main : Lemma10 := by
  constructor
  · intro F hc _ _ hO
    exact tendsto_log_test partitionFunction hc hO
  · exact tendsto_truncated_log partitionFunction

end PlanarMapsGrowthFragmentations.Lemma10Proof
