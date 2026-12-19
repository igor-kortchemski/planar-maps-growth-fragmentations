/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaH2
public import PlanarMapsGrowthFragmentations.StageB.LemmaH3Scales
public import PlanarMapsGrowthFragmentations.StageB.LemmaFComplete

/-!
# The root-volume and boundary-volume inputs to the interior-center argument
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace StageB.Corollary26

/-- The uniform monogon estimate specializes to each choice of UIPT law. -/
theorem rootVolumeLowerTail_of_h2 (h : H2) (μ : Measure Triangulation) (hμ : IsUIPT 1 μ) :
    RootVolumeLowerTail μ := by
  obtain ⟨C₀, hC₀, ht⟩ := h
  refine ⟨C₀, hC₀, fun D hD => ?_⟩
  obtain ⟨K, hK, hk⟩ := ht D hD
  exact ⟨K, hK, hk μ hμ⟩

/-- The boundary estimate needed after a first-contact cut is available
without an additional hypothesis. -/
theorem earlyContact_spine_bound :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ D : ℝ, 0 < D → ∃ K : ℝ, 0 < K ∧
      ∀ p R s n z : ℕ, 1 ≤ p → 1 ≤ s → 1 ≤ z → R ^ 2 ≤ p → C₀ * (s : ℝ) ≤ R →
        Lemma25Node.spineReward (Annulus.badContactReward p (R / 2) (2 * s)) n z ≤
          K * (p : ℝ) ^ 2 * Z p * ((s : ℝ) / R) ^ D :=
  spineReward_earlyContact_le LemmaF.boundarySmallBallWithReservoir.tail

end StageB.Corollary26
end PlanarMapsGrowthFragmentations
