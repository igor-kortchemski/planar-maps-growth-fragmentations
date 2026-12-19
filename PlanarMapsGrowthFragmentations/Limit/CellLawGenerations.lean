/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.CellLawDriving

/-!
# Cell generations

Drivers up to one generation and drivers in the next generation form independent tuples.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.CellLaw.Generations

/-- Ulam words in generations at most `n`. -/
def pastWords (n : ℕ) : Set Ulam := {u | u.length ≤ n}

/-- Ulam words in generation `n`. -/
def generationWords (n : ℕ) : Set Ulam := {u | u.length = n}

/-- The process defined by all drivers of generations at most `n`. -/
def pastDrivers {Ω : Type*} (n : ℕ) (ξ : Ω → Ulam → ℝ≥0 → ℝ) :
    Ω → pastWords n → (ℝ≥0 → ℝ) := fun ω u => ξ ω u

/-- The process defined by all drivers of generation `n`. -/
def generationProcess {Ω : Type*} (n : ℕ) (ξ : Ω → Ulam → ℝ≥0 → ℝ) :
    Ω → generationWords n → (ℝ≥0 → ℝ) := fun ω u => ξ ω u

private theorem measurable_drivers {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} {μ : Measure Ω} (hξ : IsDriving ξ μ) (u : Ulam) :
    Measurable fun ω => ξ ω u :=
  measurable_pi_iff.2 (hξ.isXi u).measurable

/-- The next-generation drivers themselves are mutually independent. -/
theorem iIndepFun_generationProcess {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} {μ : Measure Ω} (hξ : IsDriving ξ μ) (n : ℕ) :
    iIndepFun (fun u ω => generationProcess n ξ ω u) μ :=
  hξ.indep.precomp Subtype.val_injective

/-- The past-generation tuple is independent of the next-generation tuple. -/
theorem indepFun_past_generation {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} {μ : Measure Ω} (hξ : IsDriving ξ μ) (n : ℕ) :
    IndepFun (pastDrivers n ξ) (generationProcess (n + 1) ξ) μ := by
  have hdisj : Disjoint (pastWords n) (generationWords (n + 1)) := by
    rw [Set.disjoint_left]
    intro u hu hv
    change u.length ≤ n at hu
    change u.length = n + 1 at hv
    omega
  exact hξ.indep.indepFun_set (pastWords n) (generationWords (n + 1)) hdisj
    (measurable_drivers hξ)

end PlanarMapsGrowthFragmentations.CellLaw.Generations
