/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma13

/-!
# Lemma 13
-/

@[expose] public section

universe u

namespace PlanarMapsGrowthFragmentations

/-- **Lemma 13**: the statement is `Lemma13`. -/
theorem lemma13 : Lemma13.{u} := by
  exact Lemma13Geometry.lemma13_complete

end PlanarMapsGrowthFragmentations
