/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.CellLawFirstGeneration
public import PlanarMapsGrowthFragmentations.Limit.CellLawDependence
public import PlanarMapsGrowthFragmentations.Limit.CellLawGenerations
public import PlanarMapsGrowthFragmentations.Limit.CellScaleMoments
public import PlanarMapsGrowthFragmentations.Limit.XiPathLaw

/-!
# Measurable cell systems on generation-tuple ranges

On the ranges of the past and next-generation maps of regular drivers, the raw split driving
system is regular everywhere. No null-cover modification is needed on these range subtypes, and
parent quantities and next-generation drivers depend on separate coordinates.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.CellLaw.Independence

open CellLaw.Driving CellLaw.Generations CellLaw.Measurable LampertiPath

/-- The range of the drivers up to generation `n`. -/
abbrev PastRange {Ω : Type*} (n : ℕ) (ξ : Ω → Ulam → ℝ≥0 → ℝ) :=
  Set.range (pastDrivers n ξ)

/-- The range of the drivers in generation `n + 1`. -/
abbrev GenerationRange {Ω : Type*} (n : ℕ) (ξ : Ω → Ulam → ℝ≥0 → ℝ) :=
  Set.range (generationProcess (n + 1) ξ)

/-- The product tuple of regular past and next-generation drivers sampled on these ranges. -/
def rangePair {Ω : Type*} (n : ℕ) (ξ : Ω → Ulam → ℝ≥0 → ℝ) :
    Ω → PastRange n ξ × GenerationRange n ξ := fun ω =>
  (rangeFactorization (pastDrivers n ξ) ω,
    rangeFactorization (generationProcess (n + 1) ξ) ω)

/-- The full system read from the two tuple coordinates, with a fallback on later generations. -/
noncomputable def splitSystem {Ω : Type*} {n : ℕ} (ξ : Ω → Ulam → ℝ≥0 → ℝ) (ω₀ : Ω)
    (X : PastRange n ξ × GenerationRange n ξ) : Ulam → ℝ≥0 → ℝ := fun u =>
  open Classical in
  if hu : u.length ≤ n then X.1.1 ⟨u, hu⟩
  else if hu' : u.length = n + 1 then X.2.1 ⟨u, hu'⟩ else ξ ω₀ u

theorem splitSystem_apply_of_le {Ω : Type*} {n : ℕ} {ξ : Ω → Ulam → ℝ≥0 → ℝ}
    {ω₀ : Ω} {P : PastRange n ξ} {G : GenerationRange n ξ} {u : Ulam}
    (hu : u.length ≤ n) : splitSystem ξ ω₀ (P, G) u = P.1 ⟨u, hu⟩ := by
  simp [splitSystem, hu]

theorem splitSystem_apply_of_eq {Ω : Type*} {n : ℕ} {ξ : Ω → Ulam → ℝ≥0 → ℝ}
    {ω₀ : Ω} {P : PastRange n ξ} {G : GenerationRange n ξ} {u : Ulam}
    (hu : u.length = n + 1) : splitSystem ξ ω₀ (P, G) u = G.1 ⟨u, hu⟩ := by
  simp [splitSystem, hu]

/-- Split systems depend measurably on their two range-tuple coordinates. -/
theorem measurable_splitSystem {Ω : Type*} {n : ℕ} (ξ : Ω → Ulam → ℝ≥0 → ℝ) (ω₀ : Ω)
    (u : Ulam) (t : ℝ≥0) :
    Measurable fun (X : PastRange n ξ × GenerationRange n ξ) => splitSystem ξ ω₀ X u t := by
  classical
  by_cases hu : u.length ≤ n
  · simp_rw [splitSystem_apply_of_le hu]
    exact (measurable_pi_apply t).comp
      ((measurable_pi_apply (⟨u, hu⟩ : pastWords n)).comp
        (measurable_subtype_coe.comp measurable_fst))
  by_cases hu' : u.length = n + 1
  · simp_rw [splitSystem_apply_of_eq hu']
    exact (measurable_pi_apply t).comp
      ((measurable_pi_apply (⟨u, hu'⟩ : generationWords (n + 1))).comp
        (measurable_subtype_coe.comp measurable_snd))
  · simp [splitSystem, hu, hu']

/-- The range pair is measurable whenever every fixed-time driver coordinate is measurable. -/
theorem measurable_rangePair {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hmeas : ∀ u t, Measurable fun ω => ξ ω u t) :
    Measurable (rangePair n ξ) := by
  apply Measurable.prodMk
  · exact Measurable.rangeFactorization (by
      rw [measurable_pi_iff]
      intro u
      rw [measurable_pi_iff]
      exact hmeas u)
  · exact Measurable.rangeFactorization (by
      rw [measurable_pi_iff]
      intro u
      rw [measurable_pi_iff]
      exact hmeas u)

/-- The raw split system is regular on the product of the two ranges. -/
theorem regularCellDrivers_splitSystem {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {γ : ℝ}
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hreg : ∀ ω, RegularCellDrivers γ (ξ ω))
    (ω₀ : Ω) (P : PastRange n ξ) (G : GenerationRange n ξ) :
    RegularCellDrivers γ (splitSystem ξ ω₀ (P, G)) := by
  rcases P with ⟨P, hP⟩
  obtain ⟨ωp, rfl⟩ := hP
  rcases G with ⟨G, hG⟩
  obtain ⟨ωg, rfl⟩ := hG
  have hcases (u : Ulam) : u.length ≤ n ∨ u.length = n + 1 ∨ n + 1 < u.length := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro u <;> rcases hcases u with hu | hu | hu
  all_goals
    first
    | rw [splitSystem_apply_of_le hu]
    | rw [splitSystem_apply_of_eq hu]
    | simp [splitSystem, show ¬u.length ≤ n by omega, show u.length ≠ n + 1 by omega]
  all_goals first
  | exact (hreg ωp).cadlag u
  | exact (hreg ωg).cadlag u
  | exact (hreg ω₀).cadlag u
  | exact (hreg ωp).zero u
  | exact (hreg ωg).zero u
  | exact (hreg ω₀).zero u
  | exact (hreg ωp).decay u
  | exact (hreg ωg).decay u
  | exact (hreg ω₀).decay u
  | exact (hreg ωp).lifetime u
  | exact (hreg ωg).lifetime u
  | exact (hreg ω₀).lifetime u
  | exact (hreg ωp).nonneg u
  | exact (hreg ωg).nonneg u
  | exact (hreg ω₀).nonneg u
  | exact (hreg ωp).infinite u
  | exact (hreg ωg).infinite u
  | exact (hreg ω₀).infinite u
  | exact (hreg ωp).ties u
  | exact (hreg ωg).ties u
  | exact (hreg ω₀).ties u

end PlanarMapsGrowthFragmentations.CellLaw.Independence
