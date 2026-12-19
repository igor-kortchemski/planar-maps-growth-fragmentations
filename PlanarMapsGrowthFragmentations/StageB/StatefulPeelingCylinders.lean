/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.StatefulPeelingPlan

/-!
# Measurable stateful cylinders and prefix-disjoint observations
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace StatefulPeeling

open PeelingD2 Proposition3Finite WithHoles

namespace Policy

variable {σ : Type*} (P : Policy σ)

/-- On a reference map that observes a list of events, the event cylinder above
its current history is precisely its longer explored-history class. -/
theorem sameHistory_append_observes {T U : Triangulation} [Finite T.Dart] {n : ℕ}
    {events : List Event}
    (hsteps : ∀ j < n, (P.selected (P.run T j).1 (P.run T j).2).isSome)
    (ht : P.observes T n events) :
    P.SameHistory T U (n + events.length) ↔
      P.SameHistory T U n ∧ P.observes U n events := by
  induction events generalizing n with
  | nil => simp [observes]
  | cons e t ih =>
    obtain ⟨hTe, hTt⟩ := ht
    have hsel (n : ℕ) {e : Event} (he : P.observedEvent T n = some e) :
        ∃ (c : List T.Dart) (d : T.Dart),
          P.selected (P.run T n).1 (P.run T n).2 = some (c, d) ∧ event d (after d c) = e := by
      obtain ⟨⟨c, d⟩, hcd, he⟩ := Option.map_eq_some_iff.mp he
      exact ⟨c, d, hcd, he⟩
    obtain ⟨c, d, hcd, he⟩ := hsel n hTe
    have hsteps' (j : ℕ) (hj : j < n + 1) :
        (P.selected (P.run T j).1 (P.run T j).2).isSome := by
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
      · exact hsteps j hj'
      · simp [hcd]
    rw [List.length_cons, show n + (t.length + 1) = n + 1 + t.length by omega,
      ih hsteps' hTt, P.sameHistory_succ_iff_observed hsteps hcd, he]
    exact and_assoc

/-- All the specified observations correspond to performed peels. -/
theorem observes_steps {T : Triangulation} {n : ℕ} {es : List Event}
    (h : P.observes T n es) {j : ℕ} (hj : n ≤ j) (hlt : j < n + es.length) :
    (P.selected (P.run T j).1 (P.run T j).2).isSome := by
  induction es generalizing n with
  | nil => simp at hlt; omega
  | cons e t ih =>
    rcases eq_or_lt_of_le hj with rfl | hj'
    · obtain ⟨cd, hd, _⟩ := Option.map_eq_some_iff.mp h.1
      simp [hd]
    · exact ih h.2 hj' (by simp only [List.length_cons] at hlt; omega)

/-- A stateful event cylinder is null measurable for the finite Boltzmann law. -/
theorem nullMeasurableSet_observes {T : Triangulation} [Finite T.Dart] {n : ℕ}
    (hsteps : ∀ j < n, (P.selected (P.run T j).1 (P.run T j).2).isSome)
    (es : List Event) :
    NullMeasurableSet {U | P.SameHistory T U n ∧ P.observes U n es} (boltzmann T.perimeter) := by
  let S := {U | P.SameHistory T U n ∧ P.observes U n es}
  by_cases h : boltzmann T.perimeter S = 0
  · exact NullMeasurableSet.of_null h
  · obtain ⟨U, hU, hfin, hp⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae h
      (ae_mono Measure.restrict_le_self (BoltzmannProbability.ae_finite_perimeter T.perimeter))
    let := hfin
    have hUsteps (j : ℕ) (hj : j < n + es.length) :
        (P.selected (P.run U j).1 (P.run U j).2).isSome := by
      by_cases hj' : j < n
      · rw [P.sameHistory_selected hsteps hU.1 j hj'.le]
        exact hsteps j hj'
      · exact P.observes_steps hU.2 (by omega) hj
    have heq : S = {V | P.SameHistory U V (n + es.length)} := by
      ext V
      change ((P.SameHistory T V n ∧ P.observes V n es) ↔ P.SameHistory U V (n + es.length))
      rw [P.sameHistory_append_observes (fun j hj => hUsteps j (by omega)) hU.2]
      refine and_congr_left fun _ => ?_
      constructor <;> intro hh j hj
      · exact same_trans (valid_of_reachable (P.run_reachable U j))
          (same_symm (valid_of_reachable (P.run_reachable T j))
            (valid_of_reachable (P.run_reachable U j)) (hU.1 j hj)) (hh j hj)
      · exact same_trans (valid_of_reachable (P.run_reachable T j)) (hU.1 j hj) (hh j hj)
    change NullMeasurableSet S (boltzmann T.perimeter)
    rw [heq, ← hp]
    exact P.nullMeasurableSet_sameHistory U _ _ hUsteps

/-- Two observed event lists from the same time are prefix-comparable. -/
theorem observes_prefix_comparable {T : Triangulation} {n : ℕ} {es fs : List Event}
    (he : P.observes T n es) (hf : P.observes T n fs) : es <+: fs ∨ fs <+: es := by
  induction es generalizing fs n with
  | nil => exact Or.inl List.nil_prefix
  | cons e es ih =>
    cases fs with
    | nil => exact Or.inr List.nil_prefix
    | cons f fs =>
      have heq := Option.some.inj (he.1.symm.trans hf.1)
      subst f
      rcases ih he.2 hf.2 with ⟨l, hl⟩ | ⟨l, hl⟩
      · exact Or.inl ⟨l, congrArg (List.cons e) hl⟩
      · exact Or.inr ⟨l, congrArg (List.cons e) hl⟩

end Policy
end StatefulPeeling
end PlanarMapsGrowthFragmentations
