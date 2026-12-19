/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.TwigClockIso
public import PlanarMapsGrowthFragmentations.Proofs.BoltzmannProbability

/-!
# Measurability of the discrete observations in Corollary 18
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations.Corollary18Node

open BoltzmannProbability Counting

/-- An isomorphism-invariant observable is a.e.-measurable for the Boltzmann law, which
is a countable sum of masses on measurable finite triangulation classes. -/
theorem aemeasurable_boltzmann_of_iso {β : Type*} [MeasurableSpace β]
    (p : ℕ) {f : Triangulation → β} (hf : ∀ T U, T.Iso U → f T = f U) :
    AEMeasurable f (boltzmann p) := by
  rw [boltzmann, aemeasurable_sum_measure_iff]
  intro n
  apply AEMeasurable.smul_measure
  let := (Enumeration.finite_triangulations n p).to_subtype
  rw [countingLaw, aemeasurable_sum_measure_iff]
  intro q
  exact aemeasurable_const.congr
    (((ae_dirac_iff (measurableSet_isoClass _ (out_spec q).1)).2
      (Triangulation.isoSetoid.iseqv.refl _)).mono fun U h => hf _ U h)

/-- Every relative size evaluation is a.e.-measurable for the Boltzmann law. -/
theorem aemeasurable_relativeSize (A : PeelingAlgorithm) (p : ℕ) (u : Ulam) (r : ℕ) :
    AEMeasurable (fun T => A.relativeSize T u r) (boltzmann p) :=
  aemeasurable_boltzmann_of_iso p fun _ _ h => by
    obtain ⟨e⟩ := Counting.iso_mapIso h
    exact (relativeSize_map e A u r).symm

/-- Every relative birth-height mark is a.e.-measurable for the Boltzmann law. -/
theorem aemeasurable_birthHeight (A : PeelingAlgorithm) (p : ℕ) (u : Ulam) :
    AEMeasurable (fun T => A.birthHeight T u) (boltzmann p) :=
  aemeasurable_boltzmann_of_iso p fun _ _ h => by
    obtain ⟨e⟩ := Counting.iso_mapIso h
    exact (birthHeight_map e A u).symm

end PlanarMapsGrowthFragmentations.Corollary18Node
