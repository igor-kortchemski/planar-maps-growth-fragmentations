/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.Proposition23Assembly
public import PlanarMapsGrowthFragmentations.StageB.LemmaGEstimate
public import PlanarMapsGrowthFragmentations.StageB.LemmaGBridge
public import PlanarMapsGrowthFragmentations.StageB.LemmaG

/-!
# Proposition 23 from the boundary small-ball lemma

Proposition 23 follows from the boundary small-ball estimate with reservoir (Lemma F of the
proof plan): G1 with the proved Lemmas E1 and E2, then re-rooting, then multiscale
amplification.
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations
namespace StageB

/-- Proposition 23, from the boundary small-ball estimate with reservoir. -/
theorem proposition23_of_lemmaF (hF : LemmaF.BoundarySmallBallWithReservoir) :
    Proposition23 :=
  proposition23_of_firstMoment
    (LemmaG.firstMoment (LemmaG.rootBallEstimate LemmaG.e1_proved LemmaG.e2_proved hF))

end StageB
end PlanarMapsGrowthFragmentations
