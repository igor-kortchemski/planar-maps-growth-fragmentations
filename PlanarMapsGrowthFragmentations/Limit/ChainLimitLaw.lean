/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Defs.Skorokhod
public import SelfSimilarMarkovChains.MainStatements

/-!
# Translation of convergence in law for real paths
-/

@[expose] public section

open Filter MeasureTheory
open scoped NNReal

namespace PlanarMapsGrowthFragmentations.D61

/-- The project and the chain limit package use the same path convergence tests. -/
theorem tendstoInLaw_iff {ι Ω' : Type*} {Ω : ι → Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {l : Filter ι} {μ : ∀ n, Measure (Ω n)} {ν : Measure Ω'}
    {Y : ∀ n, Ω n → ℝ≥0 → ℝ} {Z : Ω' → ℝ≥0 → ℝ} :
    TendstoInLaw l μ Y ν Z ↔ SelfSimilarMarkovChains.TendstoInLaw l μ Y ν Z :=
  Iff.rfl

end PlanarMapsGrowthFragmentations.D61
