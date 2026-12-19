/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary18ChronologicalMoments
public import PlanarMapsGrowthFragmentations.Proofs.Lemma13Orthogonality

/-!
# Centered height along predictably selected peels

The martingale is indexed by the full exploration. Its summands are zero when the current
peel is outside the chosen chronological career or after its perimeter cutoff.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical ENNReal

namespace PlanarMapsGrowthFragmentations.Corollary18Node

open Lemma13Geometry PeelingD2 Proposition3Finite

/-- The selected perimeter and high count give the drift in Lemma 13. -/
noncomputable def selectedDrift (A : PeelingAlgorithm) (n : ℕ) (T : Triangulation) : ℝ :=
  drift (selectedCycle A T n).length (highCount (selectedCycle A T n))

/-- The centered height increment of an exploration step, included on a predictable set. -/
noncomputable def centeredSelectedStep (A : PeelingAlgorithm) (S : ℕ → Set Triangulation)
    (n : ℕ) : Triangulation → ℝ :=
  (S n).indicator fun T => selectedIncrement A T n - selectedDrift A n T

/-- The sum of centered, predictably selected increments of the full exploration. -/
noncomputable def centeredSelectedHeight (A : PeelingAlgorithm) (S : ℕ → Set Triangulation)
    (n : ℕ) (T : Triangulation) : ℝ :=
  ∑ k ∈ Finset.range n, centeredSelectedStep A S k T

/-- On a predictably retained peel at perimeter at least three, the increment has
absolute value at most two after centering. -/
theorem abs_centeredSelectedStep_le (A : PeelingAlgorithm) (hA : A.IsLayers)
    (S : ℕ → Set Triangulation)
    (hlarge : ∀ n T, T ∈ S n → 3 ≤ (selectedCycle A T n).length)
    (n : ℕ) (T : Triangulation) : |centeredSelectedStep A S n T| ≤ 2 := by
  by_cases hT : T ∈ S n
  · have hm := hlarge n T hT
    rw [centeredSelectedStep, indicator_of_mem hT]
    exact (abs_sub _ _).trans (by
      have h := add_le_add (abs_selectedIncrement_le_one hA hm)
        (abs_drift_le_one hm (highCount_le_perimeter (selectedCycle A T n)))
      norm_num at h
      exact h)
  · simp [centeredSelectedStep, indicator_of_notMem hT]

private theorem measurable_selectedDrift (A : PeelingAlgorithm) (hA : A.IsLayers) (n : ℕ) :
    Measurable[A.filtration n] (selectedDrift A n) := by
  let _ := A.filtration n
  change Measurable ((fun z : ℕ × ℕ => drift z.1 z.2) ∘
    fun T => ((selectedCycle A T n).length, highCount (selectedCycle A T n)))
  exact (measurable_of_countable _).comp (measurable_selectedCount A hA n)

/-- A predictably retained increment is measurable after the current peel. -/
theorem measurable_centeredSelectedStep (A : PeelingAlgorithm) (hA : A.IsLayers)
    (S : ℕ → Set Triangulation) (hS : ∀ n, MeasurableSet[A.filtration n] (S n))
    (hlarge : ∀ n T, T ∈ S n → 3 ≤ (selectedCycle A T n).length)
    (n : ℕ) : Measurable[A.filtration (n + 1)] (centeredSelectedStep A S n) := by
  let X (T : Triangulation) :=
    if 3 ≤ (selectedCycle A T n).length then selectedIncrement A T n else 0
  have he : centeredSelectedStep A S n = (S n).indicator fun T => X T - selectedDrift A n T := by
    funext T
    by_cases hT : T ∈ S n
    · simp [centeredSelectedStep, hT, X, hlarge n T hT]
    · simp [centeredSelectedStep, hT]
  rw [he]
  exact ((measurable_selectedIncrement_large A hA n).sub
    ((measurable_selectedDrift A hA n).mono (A.filtration.mono (Nat.le_succ n)) le_rfl)).indicator
    (A.filtration.mono (Nat.le_succ n) _ (hS n))

/-- Centering each retained peel by its oriented drift gives a martingale for the full
exploration filtration. The predictable selection may depend on all holes. -/
theorem martingale_centeredSelectedHeight (A : PeelingAlgorithm) (hA : A.IsLayers)
    (p : ℕ) (hp : 1 ≤ p)
    (S : ℕ → Set Triangulation) (hS : ∀ n, MeasurableSet[A.filtration n] (S n))
    (hlarge : ∀ n T, T ∈ S n → 3 ≤ (selectedCycle A T n).length) :
    Martingale (centeredSelectedHeight A S) A.filtration (boltzmann p) := by
  let := boltzmannProbability p hp
  have hmeas := measurable_centeredSelectedStep A hA S hS hlarge
  have hint (n : ℕ) : Integrable (centeredSelectedStep A S n) (boltzmann p) :=
    Integrable.of_bound ((hmeas n).mono (A.filtration.le _) le_rfl).aestronglyMeasurable 2
      (ae_of_all _ fun T => by
        simpa only [Real.norm_eq_abs] using abs_centeredSelectedStep_le A hA S hlarge n T)
  have hI (n : ℕ) : Integrable (centeredSelectedHeight A S n) (boltzmann p) :=
    integrable_finsetSum _ fun i _ => hint i
  have hadp : StronglyAdapted A.filtration (centeredSelectedHeight A S) := by
    intro n
    apply Measurable.stronglyMeasurable
    apply Finset.measurable_fun_sum
    intro i hi
    exact (hmeas i).mono (A.filtration.mono (Finset.mem_range.mp hi)) le_rfl
  apply martingale_of_setIntegral_eq_succ hadp hI
  intro n B hB
  have hes : centeredSelectedHeight A S (n + 1) =
      fun T => centeredSelectedHeight A S n T + centeredSelectedStep A S n T :=
    funext fun _ => Finset.sum_range_succ _ _
  rw [hes, integral_add (hI n).integrableOn (hint n).integrableOn]
  suffices hh : ∫ T in B, centeredSelectedStep A S n T ∂boltzmann p = 0 by rw [hh, add_zero]
  let D := B ∩ S n
  have hD : MeasurableSet[A.filtration n] D := hB.inter (hS n)
  have hmD := A.filtration.le n _ hD
  have hτ := isStoppingTime_const A.filtration n
  have hDs : MeasurableSet[hτ.measurableSpace] D := by
    have he : hτ.measurableSpace = A.filtration n :=
      IsStoppingTime.measurableSpace_const A.filtration n
    exact he.symm ▸ (hD)
  have hδ := (setIntegral_selectedStep_moments A hA p hp hτ hDs
    (fun _ _ => WithTop.coe_ne_top)
    (fun T hT => hlarge n T hT.2)).1
  change (∫ T in D, selectedIncrement A T n ∂boltzmann p) =
    (∫ T in D, selectedDrift A n T ∂boltzmann p) at hδ
  have ha := ae_restrict_mem (μ := boltzmann p) hmD
  have hi : IntegrableOn (fun T => selectedIncrement A T n) D (boltzmann p) := by
    have hg : Measurable (fun T =>
        if 3 ≤ (selectedCycle A T n).length then selectedIncrement A T n else 0) :=
      (measurable_selectedIncrement_large A hA n).mono (A.filtration.le _) le_rfl
    have he : (fun T => if 3 ≤ (selectedCycle A T n).length then selectedIncrement A T n else 0)
        =ᵐ[(boltzmann p).restrict D] fun T => selectedIncrement A T n :=
      ha.mono fun T hT => ite_eq_left (hlarge n T hT.2)
    apply Integrable.of_bound (hg.aestronglyMeasurable.congr he) 1
    exact ha.mono fun T hT => by
      simpa only [Real.norm_eq_abs] using abs_selectedIncrement_le_one hA (hlarge n T hT.2)
  have hd : IntegrableOn (selectedDrift A n) D (boltzmann p) :=
    Integrable.of_bound ((measurable_selectedDrift A hA n).mono
      (A.filtration.le _) le_rfl).aestronglyMeasurable 1 (ha.mono fun T hT => by
        rw [Real.norm_eq_abs]
        exact abs_drift_le_one (hlarge n T hT.2) (highCount_le_perimeter _))
  rw [centeredSelectedStep, setIntegral_indicator (A.filtration.le _ _ (hS n)),
    integral_sub hi hd, hδ, sub_self]

end PlanarMapsGrowthFragmentations.Corollary18Node
