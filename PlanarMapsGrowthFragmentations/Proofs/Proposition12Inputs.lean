/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Statements.Scaling
public import PlanarMapsGrowthFragmentations.Paths.LawRepresentation
public import PlanarMapsGrowthFragmentations.Results.BoltzmannProbability

/-!
# Height-clock input for Proposition 12
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

universe u

namespace PlanarMapsGrowthFragmentations.Proposition12Node

/-- The joint height-clock convergence required for Proposition 12 is exactly Lemma 13. -/
abbrev HeightClockInput : Prop := Lemma13.{u}


/-- The first peeling index below the size threshold of Lemma 13. -/
noncomputable def cutoffIndex (A : PeelingAlgorithm) (ε : ℝ) (p : ℕ) (T : Triangulation) : ℝ≥0∞ :=
  entrance (ε * p) (fun n => ((A.cycle T [] n).length : ℝ)) fun n => n

/-- The perimeter and the stopped height, on the same peeling mesh as in Lemma 13. -/
noncomputable def cutoffPair (A : PeelingAlgorithm) (ε : ℝ) (p : ℕ) (T : Triangulation)
    (t : ℝ≥0) : ℝ × ℝ :=
  let n := ⌊(p : ℝ) ^ (3 / 2 : ℝ) * t⌋₊
  (((A.cycle T [] n).length : ℝ) / p,
    ((A.minHeight T ⌊(min (n : ℝ≥0∞) (cutoffIndex A ε p T)).toReal⌋₊).toNat : ℝ) /
      √(p : ℝ))

/-- The first entrance time of the limiting peeling path into the small-size interval. -/
noncomputable def cutoffTime (ε : ℝ) (y : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  entrance ε (fun t => cellXTilde y (2 * tTri * t)) fun t => t

/-- The limit pair from Lemma 13. -/
noncomputable def cutoffLimitPair (ε : ℝ) (y : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ × ℝ :=
  (cellXTilde y (2 * tTri * t), (aTri : ℝ) *
    ∫ s in (0 : ℝ)..(min (t : ℝ≥0∞) (cutoffTime ε y)).toReal,
      1 / cellXTilde y (2 * tTri * s.toNNReal))

/-- Lemma 13 on any diverging sequence of positive perimeters, in the weak-law form used
for Skorokhod representation. -/
theorem tendsto_cutoff_jointLaw (h13 : HeightClockInput.{u})
    {A : PeelingAlgorithm} (hA : A.IsLayers)
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ) {ε : ℝ} (hε : 0 < ε)
    {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) (hp1 : ∀ n, 1 ≤ p n) :
    letI : ∀ n, IsProbabilityMeasure (boltzmann (p n)) :=
      fun n => boltzmannProbability (p n) (hp1 n)
    Tendsto (fun n => jointLaw (boltzmann (p n)) (cutoffPair A ε (p n))
      (fun T => cutoffIndex A ε (p n) T / ENNReal.ofReal ((p n : ℝ) ^ (3 / 2 : ℝ))))
      atTop (𝓝 (jointLaw μ (fun ω => cutoffLimitPair ε (ξ ω)) (fun ω => cutoffTime ε (ξ ω)))) := by
  let : ∀ n, IsProbabilityMeasure (boltzmann (p n)) :=
    fun n => boltzmannProbability (p n) (hp1 n)
  have h := (h13 A hA Ω μ ξ hξ ε hε).comp_tendsto hp
  exact h.tendsto_jointLaw

end PlanarMapsGrowthFragmentations.Proposition12Node
