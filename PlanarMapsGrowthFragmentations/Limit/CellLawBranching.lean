/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.CellLawMeasurable

/-!
# First-generation decompositions of the driving processes

Appending a daughter index gives an injective reindexing of the Ulam tree. The root process and
the subtree-valued processes for distinct daughters are independent.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.CellLaw.Branching

/-- The drivers of the subtree ending in the daughter index `j`. -/
def shiftDrivers {Ω : Type*} (j : ℕ) (ξ : Ω → Ulam → ℝ≥0 → ℝ) : Ω → Ulam → ℝ≥0 → ℝ :=
  fun ω u => ξ ω (u ++ [j])

private theorem append_singleton_injective (j : ℕ) : Injective (fun u : Ulam => u ++ [j]) := by
  intro u v h
  simpa using h

/-- Every shifted subtree again consists of independent `ξ`-drivers. -/
theorem isDriving_shiftDrivers {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} {μ : Measure Ω} (hξ : IsDriving ξ μ) (j : ℕ) :
    IsDriving (shiftDrivers j ξ) μ where
  isXi u := hξ.isXi (u ++ [j])
  indep := hξ.indep.precomp (append_singleton_injective j)

private theorem measurable_drivers {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} {μ : Measure Ω} (hξ : IsDriving ξ μ) (u : Ulam) :
    Measurable fun ω => ξ ω u :=
  measurable_pi_iff.2 (hξ.isXi u).measurable

private theorem disjoint_append_ranges {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (range (fun u : Ulam => u ++ [j])) (range (fun u : Ulam => u ++ [k])) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, rfl⟩ ⟨v, h⟩
  have hr := congrArg List.reverse h
  change (v ++ [k]).reverse = (u ++ [j]).reverse at hr
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at hr
  exact hjk (List.cons.inj hr).1.symm

/-- The full driver families of two different daughter subtrees are independent. -/
theorem indepFun_shiftDrivers {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} {μ : Measure Ω} (hξ : IsDriving ξ μ)
    {j k : ℕ} (hjk : j ≠ k) : IndepFun (shiftDrivers j ξ) (shiftDrivers k ξ) μ := by
  let A : Ulam → Ulam := fun u => u ++ [j]
  let B : Ulam → Ulam := fun u => u ++ [k]
  have h := hξ.indep.indepFun_set (range A) (range B) (disjoint_append_ranges hjk)
    (measurable_drivers hξ)
  let inA : Ulam → range A := fun u => ⟨A u, mem_range_self u⟩
  let inB : Ulam → range B := fun u => ⟨B u, mem_range_self u⟩
  have hA : Measurable fun X : (range A → (ℝ≥0 → ℝ)) => fun u => X (inA u) :=
    measurable_pi_iff.2 fun u => measurable_pi_apply (inA u)
  have hB : Measurable fun X : (range B → (ℝ≥0 → ℝ)) => fun u => X (inB u) :=
    measurable_pi_iff.2 fun u => measurable_pi_apply (inB u)
  exact h.comp hA hB

/-- The root driver is independent of every full daughter-subtree driver family. -/
theorem indepFun_root_shiftDrivers {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} {μ : Measure Ω} (hξ : IsDriving ξ μ) (j : ℕ) :
    IndepFun (fun ω => ξ ω []) (shiftDrivers j ξ) μ := by
  let A : Ulam → Ulam := fun u => u ++ [j]
  have hdisjoint : Disjoint ({[]} : Set Ulam) (range A) := by
    rw [Set.disjoint_left]
    rintro _ rfl ⟨u, hu⟩
    simp [A] at hu
  have h := hξ.indep.indepFun_set ({[]} : Set Ulam) (range A) hdisjoint
    (measurable_drivers hξ)
  let root : ({[]} : Set Ulam) := ⟨[], rfl⟩
  let inA : Ulam → range A := fun u => ⟨A u, mem_range_self u⟩
  have hroot : Measurable fun X : (({[]} : Set Ulam) → (ℝ≥0 → ℝ)) => X root :=
    measurable_pi_apply root
  have hA : Measurable fun X : (range A → (ℝ≥0 → ℝ)) => fun u => X (inA u) :=
    measurable_pi_iff.2 fun u => measurable_pi_apply (inA u)
  exact h.comp hroot hA

end PlanarMapsGrowthFragmentations.CellLaw.Branching
