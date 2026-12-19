/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Statements.Scaling

/-!
# Input to the proof of Corollary 19
-/

@[expose] public section

universe u

namespace PlanarMapsGrowthFragmentations.Corollary19Node

/-- Relative-height convergence with the daughter birth heights of Corollary 18. -/
abbrev RelativeHeightInput : Prop := Corollary18.{u}

end PlanarMapsGrowthFragmentations.Corollary19Node
