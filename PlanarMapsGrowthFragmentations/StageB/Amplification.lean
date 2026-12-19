/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Deterministic multiscale ball estimates

This file isolates the graph-theoretic part of Lemma A. If shrinking the radius and the volume
threshold changes a bad ball into a non-bad one, every vertex of the smaller ball is itself
a bad center at the next scale. These bad centers are numerous, which is what feeds Markov's
inequality in the first-moment amplification argument.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Real

namespace PlanarMapsGrowthFragmentations
namespace StageB
namespace Amplification

variable {V : Type*} [Fintype V]

private lemma finite_set {s : Set V} : s.Finite :=
  (@Set.finite_univ V (Finite.of_fintype V)).subset (Set.subset_univ _)

/-- Closed vertex ball in the graph metric. -/
def vertexBall (G : SimpleGraph V) (x : V) (r : ℕ) : Set V :=
  {y | G.dist x y ≤ r}

/-- Vertices whose graph ball of radius `r` contains at most `b` vertices. -/
def smallCenters (G : SimpleGraph V) (r b : ℕ) : Set V :=
  {x | (vertexBall G x r).ncard ≤ b}

/-- Existence of a graph ball with at most `b` vertices. -/
def SmallBallEvent (G : SimpleGraph V) (r b : ℕ) : Prop :=
  ∃ x : V, (vertexBall G x r).ncard ≤ b

private lemma ball_zero_lt_one (G : SimpleGraph V) (x : V) (r : ℕ) :
    0 < (vertexBall G x r).ncard := by
  classical
  apply (Set.ncard_pos finite_set).mpr
  exact ⟨x, by simp [vertexBall]⟩

/-- A nonempty graph ball rules out the zero volume threshold. -/
theorem not_smallBallEvent_zero (G : SimpleGraph V) (r : ℕ) : ¬ SmallBallEvent G r 0 := by
  rintro ⟨x, hx⟩
  have hpos := ball_zero_lt_one G x r
  have hz : (vertexBall G x r).ncard = 0 := Nat.eq_zero_of_le_zero hx
  omega

/-- Bad-ball events are decreasing in the radius, for any fixed smaller volume threshold. -/
theorem smallBallEvent_mono_radius {G : SimpleGraph V} {r R b : ℕ} (hr : r ≤ R) :
    SmallBallEvent G R b → SmallBallEvent G r b := by
  rintro ⟨x, hx⟩
  refine ⟨x, (Set.ncard_le_ncard (fun y hy => hy.trans hr) finite_set).trans hx⟩

omit [Fintype V] in private lemma vertexBall_mono (G : SimpleGraph V) (x : V) {r R : ℕ}
    (h : r ≤ R) : vertexBall G x r ⊆ vertexBall G x R := by
  intro y hy
  exact hy.trans h

omit [Fintype V] in private lemma vertexBall_subset_center
    (G : SimpleGraph V) (hconn : G.Connected) {x : V}
    {r R : ℕ} (hR : 2 * r ≤ R) :
    ∀ y ∈ vertexBall G x r, vertexBall G y r ⊆ vertexBall G x R := by
  intro y hy z hz
  calc
    G.dist x z ≤ G.dist x y + G.dist y z := hconn.dist_triangle
    _ ≤ r + r := Nat.add_le_add hy hz
    _ ≤ R := by omega

/-- The deterministic next-scale lower bound used by Lemma A. -/
theorem ncard_small_centers_lt {G : SimpleGraph V} (hconn : G.Connected)
    {x : V} {r R b B : ℕ} (hR : 2 * r ≤ R)
    (hx : (vertexBall G x R).ncard ≤ B) (hn : b < (vertexBall G x r).ncard) :
    b < (smallCenters G r B).ncard := by
  apply hn.trans_le
  apply Set.ncard_le_ncard _ finite_set
  intro y hy
  change (vertexBall G y r).ncard ≤ B
  exact (Set.ncard_le_ncard (vertexBall_subset_center G hconn hR y hy) finite_set).trans hx

/-- If an `R`-ball has at most `B` vertices but its `r`-subball has more than `b`,
there are more than `b` bad centers of radius `r` and threshold `B`. -/
theorem ncard_small_centers_lt_of_mem_notMem {G : SimpleGraph V} (hconn : G.Connected)
    {x : V} {r R b B : ℕ} (hR : 2 * r ≤ R)
    (hx : x ∈ smallCenters G R B) (hn : x ∉ smallCenters G r b) :
    b < (smallCenters G r B).ncard := by
  apply ncard_small_centers_lt hconn hR hx
  exact Nat.lt_of_not_ge hn

end Amplification
end StageB
end PlanarMapsGrowthFragmentations
