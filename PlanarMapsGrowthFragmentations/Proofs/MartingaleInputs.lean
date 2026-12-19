/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Results.PartitionFunction
public import PlanarMapsGrowthFragmentations.Results.Proposition3
public import PlanarMapsGrowthFragmentations.Results.UIPTExists
public import PlanarMapsGrowthFragmentations.Weights.Comparisons
public import PlanarMapsGrowthFragmentations.Weights.Transitions

/-!
# Inputs of the martingale results

The events `ℋ_n = 𝐡` are measurable, their probability under the UIPT of the `p`-gon is given by
Proposition 3, and `f` and `g` satisfy the one-step identities and comparisons.
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations

open MeasureTheory

namespace MartingaleNode

/-- The event that the state after `n` steps is a given one is measurable. -/
theorem measurableSet_history (A : PeelingAlgorithm) (T₀ : Triangulation) (n : ℕ) :
    MeasurableSet {T : Triangulation | (A.explore T₀ n).Same (A.explore T n)} :=
  Proposition3Infinite.measurableSet_historyEvent PeelingD2.reachableRegions A T₀ n

/-- The law of the state after `n` steps under the UIPT. -/
theorem uipt_history (A : PeelingAlgorithm) (μ : Measure Triangulation) (T : Triangulation)
    (n : ℕ) (hμ : IsUIPT T.perimeter μ) :
    μ {U | (A.explore T n).Same (A.explore U n)} =
      ENNReal.ofReal (uiptWeight T.perimeter (A.explore T n)) := by
  classical
  let U : ℕ → Measure Triangulation := fun q =>
    if q = T.perimeter then μ else if h : 1 ≤ q then (uiptExists q h).choose else 0
  have hU : ∀ q, 1 ≤ q → IsUIPT q (U q) := by
    intro q hq
    by_cases h : q = T.perimeter
    · simpa [U, h] using hμ
    · simpa [U, h, hq] using (uiptExists q hq).choose_spec
  have h := ((proposition3 A T n).2 U hU).1
  simpa [U] using h

theorem cycleWeight_pos {m : ℕ} (hm : 1 ≤ m) : 0 < cycleWeight m := by
  refine lt_of_lt_of_le ?_ (K1Weights.cycleWeight_comparison partitionFunction hm).1
  have : (0 : ℝ) < m := by exact_mod_cast hm
  positivity

end MartingaleNode

end PlanarMapsGrowthFragmentations
