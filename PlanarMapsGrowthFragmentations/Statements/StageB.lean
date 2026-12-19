/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.ConditionalProbability
public import PlanarMapsGrowthFragmentations.Peeling.FillingRegion

/-!
# Uniform volume estimates and couplings for finite triangulations

The balls here are closed vertex balls centered at arbitrary vertices. The uniform sphere law is
read in its monogon representation. The other laws are Boltzmann laws, with conditioning on the
number of inner vertices where specified.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations

/-- Some vertex of the finite triangulation has at most `v` vertices within graph distance
`⌊r⌋₊`. The real radius is nonnegative in the statements below. -/
def smallBallEvent (r v : ℝ) : Set Triangulation :=
  {T | Finite T.Dart ∧ ∃ x : T.Vertex,
    (({y : T.Vertex | T.graph.dist x y ≤ ⌊r⌋₊}).ncard : ℝ) ≤ v}

/-- The Boltzmann law of the monogon conditioned on at least `n` inner vertices. -/
noncomputable def boltzmannMonogonAtLeast (n : ℕ) : Measure Triangulation :=
  ProbabilityTheory.cond (boltzmann 1)
    {T | Finite T.Dart ∧ T.perimeter = 1 ∧ n ≤ T.innerVertices}

/-- **Proposition 23.** For every ε > 0, the probability that a uniform rooted sphere triangulation
with n vertices has a ball of radius ε n^(1/4) containing at most δ n vertices tends to zero as
δ decreases to zero, uniformly in n ≥ 3. The law is represented by the uniform monogon law with
n − 1 inner vertices under the root transformation, which preserves vertex distances. -/
def Proposition23 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun δ : ℝ => ⨆ (n : ℕ) (_ : 3 ≤ n),
      uniformLaw (n - 1) 1 (smallBallEvent (ε * (n : ℝ) ^ (1 / 4 : ℝ)) (δ * n)))
      (𝓝[>] 0) (𝓝 0)

/-- **Lemma 24.** For every ε > 0, under the monogon Boltzmann law conditioned on having at least
n inner vertices, the probability of a ball of radius ε n^(1/4) containing at most δ n vertices
tends to zero as δ decreases to zero, uniformly in n ≥ 0. -/
def Lemma24 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun δ : ℝ => ⨆ n : ℕ,
      boltzmannMonogonAtLeast n (smallBallEvent (ε * (n : ℝ) ^ (1 / 4 : ℝ)) (δ * n)))
      (𝓝[>] 0) (𝓝 0)

/-- **Lemma 25.** There are measurable events E_p whose probabilities under the monogon Boltzmann
law conditioned on at least p² inner vertices have positive lower limit as p tends to infinity.
For every large p the event has positive probability and, after conditioning on E_p, the monogon can be
coupled with a Boltzmann triangulation of the p-gon so that the latter almost surely fills an
enclosing cycle of perimeter p in the monogon. -/
def Lemma25 : Prop :=
  ∃ E : ℕ → Set Triangulation,
    0 < liminf (fun p : ℕ => boltzmannMonogonAtLeast (p ^ 2) (E p)) atTop ∧
    ∀ᶠ p : ℕ in atTop,
      let μ := boltzmannMonogonAtLeast (p ^ 2)
      MeasurableSet (E p) ∧ 0 < μ (E p) ∧
        ∃ γ : Measure (Triangulation × Triangulation),
          IsProbabilityMeasure γ ∧
          γ.fst = ProbabilityTheory.cond μ (E p) ∧ γ.snd = boltzmann p ∧
          ∀ᵐ pair ∂γ, ∃ c : List pair.1.Dart,
            c.length = p ∧ PeelingD2.Encloses pair.1.toRootedMap c ∧ pair.1.IsFilling c pair.2

/-- **Corollary 26.** For every ε > 0, the probability that a Boltzmann triangulation of the p-gon
has a ball of intrinsic radius ε √p containing at most δ p² vertices tends to zero as δ decreases
to zero, uniformly in p ≥ 1. -/
def Corollary26 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun δ : ℝ => ⨆ (p : ℕ) (_ : 1 ≤ p),
      boltzmann p (smallBallEvent (ε * √(p : ℝ)) (δ * (p : ℝ) ^ 2)))
      (𝓝[>] 0) (𝓝 0)

end PlanarMapsGrowthFragmentations
