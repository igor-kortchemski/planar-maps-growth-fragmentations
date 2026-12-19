/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma17

/-!
# Lemma 17
-/

@[expose] public section

universe u

namespace PlanarMapsGrowthFragmentations

/-- **Lemma 17**: the statement is `Lemma17`. -/
theorem lemma17 : Lemma17.{u} := by
  exact lemma17_of_rankMatching Lemma17Node.markedRankMatching

end PlanarMapsGrowthFragmentations
