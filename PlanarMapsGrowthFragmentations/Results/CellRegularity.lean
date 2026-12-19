/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.CellRegularity

/-!
# `CellRegularity`
-/

@[expose] public section

universe u

namespace PlanarMapsGrowthFragmentations

/-- Companion result: the statement is `CellRegularity`. -/
theorem cellRegularity : CellRegularity.{u} := by
  intro γ c hγ hc Ω _ μ _ ξ hξ
  filter_upwards [CellMoments.ae_cellPathRegularity μ hξ hγ hc] with ω hω
  intro u
  exact ⟨(hω u).1, (hω u).2.1, (hω u).2.2.1, (hω u).2.2.2.1,
    (hω u).2.2.2.2.1⟩

end PlanarMapsGrowthFragmentations
