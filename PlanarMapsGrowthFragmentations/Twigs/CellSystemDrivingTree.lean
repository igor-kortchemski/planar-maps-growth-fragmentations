/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Twigs.CellSystemBirth
public import PlanarMapsGrowthFragmentations.Twigs.CellSystemSupport

/-!
# Probabilities of decoded finite families in the marked driving system
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

open Twigs

private theorem prescribedBirth_eq_start {A : PeelingAlgorithm} {T : Triangulation}
    {s : PeelTree} (hf : s.Fits A T (0, T.boundary)) (hE : Ends A T) (p : ℕ)
    (hp : s.size = p) (u : Ulam) :
    prescribedBirth p s.careers u = (s.careers u 0).1 := by
  cases u with
  | nil => exact hp.symm
  | cons j u =>
    rw [prescribedBirth, funext (careers_of_fits hf u), careers_of_fits hf (j :: u) 0]
    exact (twig_birth_eq_rankedDaughter hE u j).symm

private theorem driving_at_zero_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Ω → Ulam → ℕ → ℕ → ℕ × ℕ}
    (hD : IsMarkedDriving D μ) : ∀ᵐ ω ∂μ, ∀ u, D ω u 0 = PeelTree.career none := by
  apply ae_all_iff.mpr
  intro u
  change {ω | D ω u 0 = PeelTree.career none} ∈ ae μ
  apply (mem_ae_iff_prob_eq_one ?_).mpr
  · rw [markedDriving_complete_probability hD u 0 0 _ rfl (fun k _ => PeelTree.career_none k)]
    simp
  · have hm : Measurable (fun ω => D ω u 0) := Measurable.of_eval (hD.measurable u 0)
    exact measurableSet_eq_fun hm measurable_const

private theorem driving_careers_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Ω → Ulam → ℕ → ℕ → ℕ × ℕ}
    (hD : IsMarkedDriving D μ) {A : PeelingAlgorithm} {T : Triangulation}
    {s : PeelTree} (hf : s.Fits A T (0, T.boundary)) (hE : Ends A T) (p : ℕ)
    (hp : s.size = p) :
    {ω | markedCell p (D ω) = s.careers} =ᵐ[μ]
      {ω | ∀ u ∈ s.support, markedCell p (D ω) u = s.careers u} := by
  classical
  filter_upwards [driving_at_zero_ae hD] with ω hz
  apply propext
  refine ⟨fun h u _ => congrFun h u, fun h => funext fun u => ?_⟩
  induction u with
  | nil =>
    apply h
    rw [s.mem_support]
    rfl
  | cons j u ih =>
    by_cases hu : j :: u ∈ s.support
    · exact h _ hu
    · have ht : s.twigRoot (j :: u) = none := by
        rw [s.mem_support] at hu
        cases h' : s.twigRoot (j :: u) <;> simp_all
      have h0 : prescribedBirth p s.careers (j :: u) = 0 := by
        rw [prescribedBirth_eq_start hf hE p hp, PeelTree.careers, ht, PeelTree.career_none]
      rw [markedCell, ih]
      change D ω (j :: u) (prescribedBirth p s.careers (j :: u)) = s.careers (j :: u)
      rw [h0]
      change D ω (j :: u) 0 = PeelTree.career (s.twigRoot (j :: u))
      rw [hz, ht]

/-- Prescribing a complete career family from a fitted tree gives a null-measurable event. -/
theorem driving_careers_nullMeasurableSet {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Ω → Ulam → ℕ → ℕ → ℕ × ℕ}
    (hD : IsMarkedDriving D μ) {A : PeelingAlgorithm} {T : Triangulation}
    {s : PeelTree} (hf : s.Fits A T (0, T.boundary)) (hE : Ends A T) (p : ℕ)
    (hp : s.size = p) : NullMeasurableSet {ω | markedCell p (D ω) = s.careers} μ := by
  refine NullMeasurableSet.congr ?_ (driving_careers_ae hD hf hE p hp).symm
  have he : {ω | ∀ u ∈ s.support, markedCell p (D ω) u = s.careers u} =
      ⋂ u ∈ s.support, {ω | D ω u (prescribedBirth p s.careers u) = s.careers u} := by
    ext ω
    simpa only [Set.mem_ofPred_eq, Set.mem_iInter] using
      markedCell_eq_iff (D := D ω) (fun _ _ => PeelTree.mem_support_parent) s.careers
  rw [he]
  apply MeasurableSet.nullMeasurableSet
  exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ =>
    measurableSet_eq_fun (Measurable.of_eval (hD.measurable u _)) measurable_const

/-- A decoded family from a completed map exploration has the same probability in the
independent marked system as its peel tree has under the Boltzmann law. -/
theorem driving_careers_probability {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Ω → Ulam → ℕ → ℕ → ℕ × ℕ}
    (hD : IsMarkedDriving D μ) {A : PeelingAlgorithm} {T : Triangulation}
    {s : PeelTree} (hf : s.Fits A T (0, T.boundary)) (hE : Ends A T) (p : ℕ)
    (hp : s.size = p) :
    μ {ω | markedCell p (D ω) = s.careers} = s.weight := by
  classical
  have he := driving_careers_ae hD hf hE p hp
  rw [measure_congr he,
    markedCell_complete_career_probability hD (fun _ _ => PeelTree.mem_support_parent) p _,
    ← s.prod_support_weight]
  apply Finset.prod_congr rfl
  intro u hu
  obtain ⟨t, ht⟩ : ∃ t, s.twigRoot u = some t := by
    rw [s.mem_support] at hu
    cases h : s.twigRoot u <;> simp_all
  rw [prescribedBirth_eq_start hf hE p hp]
  simp only [PeelTree.careers, ht, PeelTree.career_start, Option.map_some, Option.getD_some]
  have hw : s.careers u = PeelTree.career (some t) := by
    change PeelTree.career (s.twigRoot u) = _
    rw [ht]
  rw [hw]
  exact t.twigWeight_eq_probability hD u

end Lemma17Node
end PlanarMapsGrowthFragmentations
