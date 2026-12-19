/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.Lemma25StatefulFilling

/-!
# Conditional probabilities of specified stateful peeling steps
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

open PeelingD2 WithHoles StatefulPeeling Proposition3Finite

private theorem replacement_injective (z : ℕ) :
    Function.Injective (replacementPerimeters z) := by
  intro e f h
  cases e <;> cases f <;> simp_all [replacementPerimeters]

/-- On a stateful history the next ordered replacement perimeters reveal the
oriented event. Their joint mass with the history is its Boltzmann mass times
the corresponding transition weight. -/
theorem boltzmann_stateful_step_mass {σ : Type*} (P : Policy σ)
    (T : Triangulation) [Finite T.Dart] (n : ℕ)
    (hsteps : ∀ j < n, (P.selected (P.run T j).1 (P.run T j).2).isSome)
    {L R : List (List T.Dart)} {c : List T.Dart}
    (hh : (P.run T n).1.holes = L ++ c :: R)
    {k : ℕ} (hk : k < c.length) (hn : P.selected (P.run T n).1 (P.run T n).2 = some (c, c[k]))
    {e : Event} (he : Admissible c.length e) :
    let S := {U : Triangulation | P.SameHistory T U n}
    let q := L.map List.length ++ replacementPerimeters c.length e ++ R.map List.length
    boltzmann T.perimeter {U ∈ S | (P.run U (n + 1)).1.holes.map List.length = q} =
      boltzmann T.perimeter S * ENNReal.ofReal (eventWeight c.length e) := by
  intro S q
  let F : Set Triangulation := {U | (P.run U (n + 1)).1.holes.map List.length = q}
  let G (xs : List ℕ) : ℝ≥0∞ := if xs = q then 1 else 0
  have h := P.boltzmann_one_step_on_history hsteps hh hk hn G
  change (∫⁻ U in S, G ((P.run U (n + 1)).1.holes.map List.length) ∂boltzmann T.perimeter) =
      _ at h
  have hG : (fun U : Triangulation => G ((P.run U (n + 1)).1.holes.map List.length)) =
      F.indicator (fun _ => 1) := by
    funext U
    simp only [G, indicator_apply, F, mem_ofPred_eq]
  rw [hG] at h
  have hF : NullMeasurableSet F ((boltzmann T.perimeter).restrict S) := by
    apply NullMeasurableSet.mono (μ := boltzmann T.perimeter) _ Measure.restrict_le_self
    apply nullMeasurableSet_of_iso T.perimeter F
    intro U V huv hU
    obtain ⟨f⟩ := Counting.iso_mapIso huv
    have hh := same_perimeters ⟨f.darts, (stateful_run_iso P f (n + 1)).1⟩
    exact hh.symm.trans hU
  rw [lintegral_indicator_const₀ hF, one_mul, Measure.restrict_apply₀ hF] at h
  have hsum : (∑' E : {E // Admissible c.length E},
        ENNReal.ofReal (eventWeight c.length E.val) *
          G (L.map List.length ++ replacementPerimeters c.length E.val ++
            R.map List.length)) = ENNReal.ofReal (eventWeight c.length e) := by
    rw [tsum_eq_single (⟨e, he⟩ : {E // Admissible c.length E})]
    · simp [G, q]
    · intro E hne
      have hh' : L.map List.length ++ replacementPerimeters c.length E.val ++
          R.map List.length ≠ q := by
        intro heq
        have hmid : replacementPerimeters c.length E.val = replacementPerimeters c.length e := by
          simpa only [q, List.append_cancel_right_eq, List.append_cancel_left_eq] using heq
        exact hne (Subtype.ext (replacement_injective _ hmid))
      simp only [G, ite_eq_right hh', mul_zero]
  rw [hsum] at h
  change boltzmann T.perimeter (S ∩ F) = _
  rwa [Set.inter_comm]

end Lemma25Node
end PlanarMapsGrowthFragmentations
