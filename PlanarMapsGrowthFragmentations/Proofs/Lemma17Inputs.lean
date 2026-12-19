/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.TwigLimitPoisson
public import PlanarMapsGrowthFragmentations.Limit.TwigLimitTail

/-!
# Ranked-mark matching input for Lemma 17
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

/-- Step `k` has the positive daughter mark of rank `j`, breaking ties by chronological
order. -/
def IsRankedMark (w : ℕ → ℕ × ℕ) (j k : ℕ) : Prop :=
  0 < (w k).2 ∧ {l | (w k).2 < (w l).2 ∨ ((w l).2 = (w k).2 ∧ l < k)}.encard = j

/-- The deterministic matching input for Lemma 17. On a common time scale, local
`J₁` convergence and uniform control of the tails give convergence of the sizes and
times of ranked marks, at every positive rank of the limiting path with distinct jumps.
The discrepancy allowance covers both the split correction and the unmarked final
closing jump. -/
def MarkedRankMatching : Prop :=
  ∀ (p : ℕ → ℕ) (w : ℕ → ℕ → ℕ × ℕ) (τ : ℕ → ℕ → ℝ≥0)
    (f : ℕ → ℝ≥0 → ℝ) (g : ℝ≥0 → ℝ),
    Tendsto p atTop atTop → (∀ n, StrictMono (τ n)) →
    (∀ n, IsCadlag (f n)) → IsCadlag g →
    (∀ n t, 0 < drop (f n) t → ∃ k, τ n k = t) →
    (∀ n k, |((w n k).2 : ℝ) / p n - max (drop (f n) (τ n k)) 0| ≤ 2 / p n) →
    (∀ s t, 0 < drop g s → drop g s = drop g t → s = t) →
    J1Tendsto f g →
    (∀ ε : ℝ, 0 < ε → ∃ T : ℝ≥0, ∀ᶠ n in atTop, ∀ t ≥ T, |f n t| ≤ ε) →
    (∀ ε : ℝ, 0 < ε → ∃ T : ℝ≥0, ∀ t ≥ T, |g t| ≤ ε) →
    ∀ j t, IsRankedJump g j t → ∃ k : ℕ → ℕ,
      (∀ᶠ n in atTop, IsRankedMark (w n) j (k n)) ∧
        Tendsto (fun n => ((w n (k n)).2 : ℝ) / p n) atTop (𝓝 (drop g t)) ∧
        Tendsto (fun n => τ n (k n)) atTop (𝓝 t)

end Lemma17Node
end PlanarMapsGrowthFragmentations
