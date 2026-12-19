/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Statements.Scaling

/-!
# Probabilities of prescribed marked careers in the driving system
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

/-- The birth perimeter prescribed by a complete template of marked careers. -/
noncomputable def prescribedBirth (p : ℕ) (w : Ulam → ℕ → ℕ × ℕ) : Ulam → ℕ
  | [] => p
  | j :: u => rankedDaughter (w u) j

/-- For an ancestor-closed family, fixing the careers fixes all the inputs to its drivers. -/
theorem markedCell_eq_iff {p : ℕ} {D : Ulam → ℕ → ℕ → ℕ × ℕ}
    {F : Finset Ulam} (hF : ∀ j u, j :: u ∈ F → u ∈ F) (w : Ulam → ℕ → ℕ × ℕ) :
    (∀ u ∈ F, markedCell p D u = w u) ↔
      ∀ u ∈ F, D u (prescribedBirth p w u) = w u := by
  constructor
  · intro h u hu
    cases u with
    | nil => exact h [] hu
    | cons j u =>
      have he := h (j :: u) hu
      rw [markedCell, h u (hF j u hu)] at he
      exact he
  · intro h u
    induction u with
    | nil => exact h []
    | cons j u ih =>
      intro hu
      rw [markedCell, ih (hF j u hu)]
      exact h (j :: u) hu

/-- With the birth perimeters prescribed by the template, the probability of complete
careers factors over an ancestor-closed finite family. -/
theorem markedCell_complete_career_probability {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {D : Ω → Ulam → ℕ → ℕ → ℕ × ℕ}
    (hD : IsMarkedDriving D μ) {F : Finset Ulam}
    (hF : ∀ j u, j :: u ∈ F → u ∈ F) (p : ℕ) (w : Ulam → ℕ → ℕ × ℕ) :
    μ {ω | ∀ u ∈ F, markedCell p (D ω) u = w u} =
      ∏ u ∈ F, μ {ω | D ω u (prescribedBirth p w u) = w u} := by
  classical
  let S (u : Ulam) : Set (ℕ → ℕ → ℕ × ℕ) :=
    {v | v (prescribedBirth p w u) = w u}
  have hm (u : Ulam) : MeasurableSet (S u) :=
    measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have he : {ω | ∀ u ∈ F, markedCell p (D ω) u = w u} =
      ⋂ u ∈ F, (fun ω => D ω u) ⁻¹' S u := by
    ext ω
    simpa only [mem_ofPred_eq, mem_iInter, mem_preimage, S]
      using (markedCell_eq_iff (D := D ω) hF w)
  rw [he]
  exact hD.indep.measure_inter_preimage_eq_mul F (fun u _ => hm u)

/-- A complete career ending at zero has the same mass as its prefix through the
absorption transition. -/
theorem markedDriving_complete_probability {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Ω → Ulam → ℕ → ℕ → ℕ × ℕ}
    (hD : IsMarkedDriving D μ) (u : Ulam) (p N : ℕ) (w : ℕ → ℕ × ℕ)
    (hstart : (w 0).1 = p) (hzero : ∀ k ≥ N, w k = (0, 0)) :
    μ {ω | D ω u p = w} =
      ENNReal.ofReal (∏ i ∈ Finset.range N, markedKernel (w i).1 ((w (i + 1)).1, (w i).2)) := by
  let E (n : ℕ) : Set Ω := {ω |
    (∀ i ≤ N + n, (D ω u p i).1 = (w i).1) ∧ ∀ i < N + n, (D ω u p i).2 = (w i).2}
  have hm (n : ℕ) : NullMeasurableSet (E n) μ := by
    apply MeasurableSet.nullMeasurableSet
    have hE : E n = (⋂ i, ⋂ _ : i ≤ N + n, {ω | (D ω u p i).1 = (w i).1}) ∩
        (⋂ i, ⋂ _ : i < N + n, {ω | (D ω u p i).2 = (w i).2}) := by
      ext ω
      simp only [E, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [hE]
    exact (MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun _ => measurableSet_eq_fun (hD.measurable u p i).fst
        measurable_const).inter
      (MeasurableSet.iInter fun i =>
        MeasurableSet.iInter fun _ => measurableSet_eq_fun (hD.measurable u p i).snd
          measurable_const)
  have he : {ω | D ω u p = w} = ⋂ n, E n := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, E]
    refine ⟨fun h n => by simp [h], fun h => ?_⟩
    funext k
    exact Prod.ext ((h k).1 k (by omega)) ((h (k + 1)).2 k (by omega))
  have ha : Antitone E :=
    fun m n h ω hω => ⟨fun i hi => hω.1 i (by omega), fun i hi => hω.2 i (by omega)⟩
  have hp (n : ℕ) :
      (∏ i ∈ Finset.range (N + n), markedKernel (w i).1 ((w (i + 1)).1, (w i).2)) =
        ∏ i ∈ Finset.range N, markedKernel (w i).1 ((w (i + 1)).1, (w i).2) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← Nat.add_assoc, Finset.prod_range_succ, ih, hzero (N + n) (by omega),
        hzero (N + n + 1) (by omega)]
      simp [markedKernel]
  rw [he, ha.measure_iInter hm ⟨0, measure_ne_top _ _⟩]
  have hmass (n : ℕ) := hD.chain u p (N + n) (fun i => (w i).1) (fun i => (w i).2) hstart
  simp only [E, hmass, hp]
  simp


end Lemma17Node
end PlanarMapsGrowthFragmentations
