/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Process.Stopping
public import PlanarMapsGrowthFragmentations.StageB.LemmaF

/-!
# Stopping-line inputs for the monogon lower-tail estimate
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace StageB.LemmaG

/-- The expected remaining volume read from the perimeters of the current holes. -/
noncomputable def remainingMean {T : RootedMap} (H : WithHoles T) : ℝ :=
  (H.holes.map (fun c => volumeWeight c.length)).sum

/-- The event of finite monogons with exactly `n` inner vertices. -/
def exactMonogonVolume (n : ℕ) : Set Triangulation :=
  {T | Finite T.Dart ∧ T.perimeter = 1 ∧ T.innerVertices = n}

/-- E1, absolute continuity at a stopping line with small discovered volume and remaining mean. -/
def E1 : Prop :=
  ∃ γ K : ℝ, 0 < γ ∧ 0 < K ∧
    ∀ (A : PeelingAlgorithm) (μ : Measure Triangulation), IsUIPT 1 μ →
      ∀ (τ : Triangulation → WithTop ℕ) (hτ : IsStoppingTime A.filtration τ)
        (n : ℕ), 1 ≤ n → ∀ S : Set Triangulation, MeasurableSet[hτ.measurableSpace] S →
        ProbabilityTheory.cond (boltzmann 1) (exactMonogonVolume n)
            (S ∩ {T | τ T ≠ ⊤ ∧ 2 * (A.exploreAt T (τ T)).innerVertices ≤ n ∧
              remainingMean (A.exploreAt T (τ T)) ≤ γ * n}) ≤ ENNReal.ofReal K * μ S

/-- E2, the remaining mean crosses its barrier while all hole perimeters stay below `m`. -/
def E2 : Prop :=
  ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
    ∀ (A : PeelingAlgorithm) (μ : Measure Triangulation), IsUIPT 1 μ →
      ∀ (m : ℕ) (L : ℝ), 1 ≤ m → K * (m : ℝ) ^ 2 ≤ L →
        μ {T | ∃ k : ℕ, L ≤ remainingMean (A.explore T k) ∧
          ∀ j ≤ k, ∀ C ∈ (A.explore T j).holes, C.length < m} ≤
            ENNReal.ofReal (K * Real.exp (-c * L / (m : ℝ) ^ 2))

/-- F, a boundary small-ball estimate with an unexposed reservoir on failure. -/
abbrev F : Prop := LemmaF.BoundarySmallBallWithReservoir

/-- The event that the ball around the boundary root of the capped sphere is small. -/
def rootSmallBall (r s : ℕ) : Set Triangulation :=
  {T | {y : T.Vertex | T.graph.dist (T.origin T.root) y ≤ r}.ncard ≤ s ^ 4}

/-- The root-ball estimate in the capped sphere representation. -/
def RootBallEstimate : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ D : ℝ, 0 < D → ∃ K : ℝ, 0 < K ∧
    ∀ (n r s : ℕ), 3 ≤ n → 1 ≤ s → C₀ * s ≤ r → r ^ 4 ≤ n →
      uniformLaw (n - 1) 1 (rootSmallBall r s) ≤
        ENNReal.ofReal (K * (1 + (n : ℝ) / (r : ℝ) ^ 4) ^ (5 / 2 : ℝ) * (s / r : ℝ) ^ D)

/-- The first-moment estimate for all centers in the capped sphere representation. -/
def FirstMomentEstimate : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ D : ℝ, 0 < D → ∃ K : ℝ, 0 < K ∧
    ∀ (n r s : ℕ), 1 ≤ n → 1 ≤ s → C₀ * s ≤ r → r ^ 4 ≤ n →
      (∫⁻ T, ({x : T.Vertex | {y : T.Vertex | T.graph.dist x y ≤ r}.ncard ≤ s ^ 4}.ncard :
          ℝ≥0∞) ∂uniformLaw (n - 1) 1) ≤
        ENNReal.ofReal (K * n * (1 + (n : ℝ) / (r : ℝ) ^ 4) ^ (5 / 2 : ℝ) * (s / r : ℝ) ^ D)

/-- At the degenerate sizes there are no admissible radii with scale separation at least two. -/
theorem small_sizes_no_scales {n r s : ℕ} (hn : n < 3) (hs : 1 ≤ s)
    (hrs : 2 * s ≤ r) (hrn : r ^ 4 ≤ n) : False := by
  have h : 2 ^ 4 ≤ r ^ 4 := Nat.pow_le_pow_left (by omega) _
  omega

/-- The small-ball first moment follows from the root estimate and the linear re-rooting bound. -/
theorem firstMoment_of_rootBall
    (hG2 : ∀ (n r s : ℕ), 3 ≤ n →
      (∫⁻ T, ({x : T.Vertex | {y : T.Vertex | T.graph.dist x y ≤ r}.ncard ≤ s ^ 4}.ncard :
          ℝ≥0∞) ∂uniformLaw (n - 1) 1) ≤
        (6 * (n : ℝ≥0∞)) * uniformLaw (n - 1) 1 (rootSmallBall r s))
    (hG1 : RootBallEstimate) : FirstMomentEstimate := by
  obtain ⟨C₀, hC₀, h⟩ := hG1
  refine ⟨max C₀ 2, hC₀.trans_le (le_max_left ..), fun D hD => ?_⟩
  obtain ⟨K, hK, h⟩ := h D hD
  refine ⟨6 * K, by positivity, fun n r s _ hs hrs hrn => ?_⟩
  have hs₀ : 0 ≤ (s : ℝ) := by positivity
  have hn : 3 ≤ n := by
    by_contra! hsmall
    have hr₂ : (2 : ℝ) * (s : ℝ) ≤ (r : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_right ..) hs₀).trans hrs
    exact small_sizes_no_scales hsmall hs (by exact_mod_cast hr₂) hrn
  have hrs' : C₀ * (s : ℝ) ≤ r :=
    (mul_le_mul_of_nonneg_right (le_max_left ..) hs₀).trans hrs
  refine (hG2 n r s hn).trans ?_
  calc
    _ ≤ (6 * (n : ℝ≥0∞)) *
        ENNReal.ofReal (K * (1 + (n : ℝ) / (r : ℝ) ^ 4) ^ (5 / 2 : ℝ) * (s / r : ℝ) ^ D) := by
      gcongr
      exact h n r s hn hs hrs' hrn
    _ = _ := by
      rw [show (6 * (n : ℝ≥0∞)) = ENNReal.ofReal (6 * (n : ℝ)) by simp, ← ENNReal.ofReal_mul]
      · congr 1
        ring
      · positivity

end StageB.LemmaG
end PlanarMapsGrowthFragmentations
