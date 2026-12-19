/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition23

/-!
# Proposition 23
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations

/-- **Proposition 23**. -/
theorem proposition23 : Proposition23 := by
  exact StageB.proposition23_of_lemmaF LemmaF.boundarySmallBallWithReservoir

end PlanarMapsGrowthFragmentations
