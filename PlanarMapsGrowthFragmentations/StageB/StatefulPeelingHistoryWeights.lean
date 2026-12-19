/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.StatefulPeelingReplay

/-!
# Ordered event weights for stateful histories
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical BigOperators

namespace PlanarMapsGrowthFragmentations
namespace StatefulPeeling

open WithHoles PeelingD2 Proposition3Finite

namespace Policy

variable {σ : Type*} (P : Policy σ)

/-- The ordered event observed by the next peel, with no event when the policy halts. -/
noncomputable def observedEvent (T : Triangulation) (n : ℕ) : Option Event :=
  (P.selected (P.run T n).1 (P.run T n).2).map fun (c, d) => event d (after d c)

/-- On a reference history the next event is determined by the two explored maps. -/
theorem sameHistory_succ_iff_observed {T U : Triangulation} [Finite T.Dart] {n : ℕ}
    (hsteps : ∀ k < n, (P.selected (P.run T k).1 (P.run T k).2).isSome)
    {c : List T.Dart} {d : T.Dart}
    (hd : P.selected (P.run T n).1 (P.run T n).2 = some (c, d)) :
    P.SameHistory T U (n + 1) ↔
      P.SameHistory T U n ∧ P.observedEvent U n = some (event d (after d c)) := by
  have key (h : P.SameHistory T U n) :
      (P.run T (n + 1)).1.Same (P.run U (n + 1)).1 ↔
        P.observedEvent U n = some (event d (after d c)) := by
    obtain ⟨f, hf⟩ := h n le_rfl
    have hm := P.memory_eq_of_sameHistory hsteps h
    have hu := P.selected_iso hf (P.run T n).2
    rw [hd] at hu
    rw [hm] at hu
    change P.selected (P.run U n).1 (P.run U n).2 =
      some (c.map (across f), across f d) at hu
    obtain ⟨hc, hdc⟩ := P.selected_mem hd
    rw [P.run_succ_of_selected hd, P.run_succ_of_selected hu,
      same_peel_iff_event reachableRegions (P.run_reachable T n)
        (P.run_reachable U n) hf hc hdc, observedEvent, hu]
    simp only [Option.map_some, Option.some_inj, eq_comm]
  constructor
  · intro h
    have h₀ : P.SameHistory T U n := fun i hi => h i (hi.trans (Nat.le_succ n))
    exact ⟨h₀, (key h₀).mp (h _ le_rfl)⟩
  · rintro ⟨h, he⟩ i hi
    rcases Nat.lt_or_eq_of_le hi with hl | rfl
    · exact h i (Nat.le_of_lt_succ hl)
    · exact (key h).mpr he

private theorem replacement_injective (p : ℕ) :
    Function.Injective (replacementPerimeters p) := by
  intro a b h
  cases a <;> cases b <;> simp_all [replacementPerimeters]

private theorem nextPerimeters_of_selected {T : Triangulation} {n : ℕ}
    {L R : List (List T.Dart)} {c : List T.Dart} {d : T.Dart}
    (hh : (P.run T n).1.holes = L ++ c :: R)
    (hd : P.selected (P.run T n).1 (P.run T n).2 = some (c, d)) :
    (P.run T (n + 1)).1.holes.map List.length =
      L.map List.length ++ replacementPerimeters c.length (event d (after d c)) ++
        R.map List.length := by
  obtain ⟨_, hm⟩ := P.selected_mem hd
  obtain ⟨_, hR⟩ := reachableRegions T _ (P.run_reachable T n)
  rw [P.run_succ_of_selected hd, peel_holes_append hR hh hm, List.map_append,
    List.map_append, replacement_perimeters _ hm]
  rfl

/-- Each ordered event on a finite reference history has its finite Boltzmann weight. -/
theorem boltzmann_event_on_history (T : Triangulation) [Finite T.Dart] {n : ℕ}
    (hsteps : ∀ k < n, (P.selected (P.run T k).1 (P.run T k).2).isSome)
    {L R : List (List T.Dart)} {c : List T.Dart}
    (hh : (P.run T n).1.holes = L ++ c :: R) {k : ℕ} (hk : k < c.length)
    (hd : P.selected (P.run T n).1 (P.run T n).2 = some (c, c[k]))
    {e : Event} (he : Admissible c.length e) :
    let S := {U : Triangulation | P.SameHistory T U n}
    boltzmann T.perimeter {U ∈ S | P.observedEvent U n = some e} =
      boltzmann T.perimeter S * ENNReal.ofReal (eventWeight c.length e) := by
  classical
  dsimp only
  let S := {U : Triangulation | P.SameHistory T U n}
  let C := {U ∈ S | P.observedEvent U n = some e}
  let target := L.map List.length ++ replacementPerimeters c.length e ++ R.map List.length
  have htarget {e' : Event} :
      L.map List.length ++ replacementPerimeters c.length e' ++ R.map List.length =
        target ↔ e' = e := by
    dsimp [target]
    simp only [List.append_cancel_left_eq, List.append_cancel_right_eq]
    exact ⟨fun h => replacement_injective _ h, fun h => congrArg (replacementPerimeters c.length) h⟩
  let G (q : List ℕ) : ℝ≥0∞ := if q = target then 1 else 0
  have hG := P.boltzmann_one_step_on_history hsteps hh hk hd G
  change (∫⁻ U in S, G ((P.run U (n + 1)).1.holes.map List.length) ∂boltzmann T.perimeter) =
    boltzmann T.perimeter S * _ at hG
  have hfun : (fun U : Triangulation => G ((P.run U (n + 1)).1.holes.map List.length)) =ᵐ[
      (boltzmann T.perimeter).restrict S] C.indicator (fun _ => 1) := by
    apply (ae_restrict_iff'₀ (P.nullMeasurableSet_sameHistory T n _ hsteps)).mpr
    filter_upwards with U hU
    obtain ⟨f, hf⟩ := hU n le_rfl
    have hm := P.memory_eq_of_sameHistory hsteps hU
    have hdu := P.selected_iso hf (P.run T n).2
    rw [hd] at hdu
    rw [hm] at hdu
    change P.selected (P.run U n).1 (P.run U n).2 =
      some (c.map (across f), across f c[k]) at hdu
    have hholes := hf.holes
    rw [hh, List.map_append, List.map_cons] at hholes
    have hnext := P.nextPerimeters_of_selected hholes hdu
    simp only [List.map_map, Function.comp_def, List.length_map] at hnext
    rw [hnext]
    change G _ = _
    have hS : U ∈ S := hU
    simp only [G, indicator_apply, C, Set.mem_ofPred_eq, hS, true_and, observedEvent,
      hdu, Option.map_some, Option.some_inj, htarget]
  have hCm : NullMeasurableSet C (boltzmann T.perimeter) := by
    -- It suffices to find a reference on finite Boltzmann support.
    by_cases hw : ∃ U ∈ C, Finite U.Dart ∧ U.perimeter = T.perimeter
    · obtain ⟨U, hU, hF, hp⟩ := hw
      let := hF
      have hU₀ : P.SameHistory T U n := hU.1
      have hUs : ∀ j < n + 1, (P.selected (P.run U j).1 (P.run U j).2).isSome := by
        intro j hj
        have hj' : j ≤ n := Nat.le_of_lt_succ hj
        obtain ⟨f, hf⟩ := hU₀ j hj'
        have hm := P.memory_eq_of_sameHistory
          (fun k hk => hsteps k (hk.trans_le hj')) (fun k hk => hU₀ k (hk.trans hj'))
        rw [← hm, P.selected_iso hf, Option.isSome_map]
        rcases lt_or_eq_of_le hj' with hj'' | rfl
        · exact hsteps j hj''
        · simp [hd]
      obtain ⟨c', d', hd'⟩ : ∃ c' d',
          P.selected (P.run U n).1 (P.run U n).2 = some (c', d') := by
        obtain ⟨⟨a, b⟩, h⟩ := Option.isSome_iff_exists.mp (hUs n (Nat.lt_succ_self _))
        exact ⟨a, b, h⟩
      have hObs : event d' (after d' c') = e := by
        have hey := hU.2
        rwa [observedEvent, hd', Option.map_some, Option.some_inj] at hey
      have hEq : C = {V | P.SameHistory U V (n + 1)} := by
        ext V
        change (P.SameHistory T V n ∧ P.observedEvent V n = some e) ↔
          P.SameHistory U V (n + 1)
        rw [P.sameHistory_succ_iff_observed (fun j hj => hUs j (by omega)) hd', hObs]
        refine and_congr_left fun _ => ?_
        constructor <;> intro hv i hi
        · exact same_trans (valid_of_reachable (P.run_reachable U i))
            (same_symm (valid_of_reachable (P.run_reachable T i))
              (valid_of_reachable (P.run_reachable U i)) (hU₀ i hi)) (hv i hi)
        · exact same_trans (valid_of_reachable (P.run_reachable T i)) (hU₀ i hi) (hv i hi)
      rw [hEq, ← hp]
      exact P.nullMeasurableSet_sameHistory U _ _ hUs
    · refine MeasurableSet.empty.nullMeasurableSet.congr ?_
      filter_upwards [BoltzmannProbability.ae_finite_perimeter T.perimeter] with U hU
      simp only [mem_empty_iff_false]
      exact propext (iff_false_intro (fun hc => hw ⟨U, hc, hU⟩)).symm
  rw [lintegral_congr_ae hfun, lintegral_indicator₀] at hG
  swap
  · exact hCm.mono Measure.restrict_le_self
  rw [lintegral_const, Measure.restrict_apply_univ,
    Measure.restrict_apply₀' (P.nullMeasurableSet_sameHistory T n _ hsteps),
    one_mul, inter_eq_left.mpr (fun _ h => h.1)] at hG
  rw [hG]
  congr 1
  rw [tsum_eq_single (⟨e, he⟩ : {e // Admissible c.length e})]
  · change _ * G target = _
    simp [G]
  · intro e' hne
    simp only [G, htarget, ite_eq_right (fun h => hne (Subtype.ext h)), mul_zero]

/-- A selected dart is an indexed dart of one of the ordered holes. -/
theorem selected_split {T : Triangulation} {n : ℕ} {c : List T.Dart} {d : T.Dart}
    (h : P.selected (P.run T n).1 (P.run T n).2 = some (c, d)) :
    ∃ (L R : List (List T.Dart)) (j : ℕ) (hj : j < c.length),
      (P.run T n).1.holes = L ++ c :: R ∧ d = c[j] := by
  obtain ⟨hc, hd⟩ := P.selected_mem h
  obtain ⟨L, R, hL⟩ := List.append_of_mem hc
  obtain ⟨j, hj, hj'⟩ := List.getElem_of_mem hd
  exact ⟨L, R, j, hj, hL, hj'.symm⟩

/-- The probability multiplier at the selected dart in the given reference map. -/
noncomputable def selectedWeight (T : Triangulation) (n : ℕ) : ℝ≥0∞ :=
  match P.selected (P.run T n).1 (P.run T n).2 with
  | none => 1
  | some (c, d) => ENNReal.ofReal (eventWeight c.length (event d (after d c)))

/-- The mass of a realized successor history is the mass of its prefix times
the ordered weight of its final event. -/
theorem boltzmann_history_succ (T : Triangulation) [Finite T.Dart] {n : ℕ}
    (hsteps : ∀ k < n + 1, (P.selected (P.run T k).1 (P.run T k).2).isSome) :
    boltzmann T.perimeter {U | P.SameHistory T U (n + 1)} =
      boltzmann T.perimeter {U | P.SameHistory T U n} * P.selectedWeight T n := by
  have hn := hsteps n (Nat.lt_succ_self _)
  obtain ⟨⟨c, d⟩, hd⟩ := Option.isSome_iff_exists.mp hn
  obtain ⟨L, R, k, hk, hh, rfl⟩ := P.selected_split hd
  have hpre : ∀ j < n, (P.selected (P.run T j).1 (P.run T j).2).isSome :=
    fun j hj => hsteps j (hj.trans (Nat.lt_succ_self n))
  have he : Admissible c.length (event c[k] (after c[k] c)) :=
    event_admissible (List.getElem_mem hk)
  rw [show {U | P.SameHistory T U (n + 1)} =
      {U | P.SameHistory T U n ∧ P.observedEvent U n = some (event c[k] (after c[k] c))}
    from Set.ext fun _ => P.sameHistory_succ_iff_observed hpre hd,
    selectedWeight, hd]
  exact P.boltzmann_event_on_history T hpre hh hk hd he

/-- The mass of a realized finite history is the product of its ordered event
probabilities. The initial cylinder has full mass at the reference perimeter. -/
theorem boltzmann_history_product (T : Triangulation) [Finite T.Dart] {n : ℕ}
    (hsteps : ∀ k < n, (P.selected (P.run T k).1 (P.run T k).2).isSome) :
    boltzmann T.perimeter {U | P.SameHistory T U n} =
      ∏ j ∈ Finset.range n, P.selectedWeight T j := by
  induction n with
  | zero =>
    have h : {U | P.SameHistory T U 0} =ᵐ[boltzmann T.perimeter] Set.univ := by
      filter_upwards [BoltzmannProbability.ae_finite_perimeter T.perimeter] with U hU
      simp only [Set.mem_univ]
      apply eq_true
      intro i hi
      have hzero : i = 0 := by omega
      subst i
      exact (start_same_iff T U).mpr hU.2.symm
    let := boltzmannProbability T.perimeter T.perimeter_pos
    rw [measure_congr h, measure_univ, Finset.prod_range_zero]
  | succ n ih =>
    rw [P.boltzmann_history_succ T hsteps, Finset.prod_range_succ,
      ih (fun i hi => hsteps i (hi.trans (Nat.lt_succ_self n)))]

/-- A positive admissible event has a realizing map in the finite support of the
same Boltzmann perimeter, while preserving the previous explored history. -/
theorem exists_history_extension (T : Triangulation) [Finite T.Dart] {n : ℕ}
    (hsteps : ∀ k < n, (P.selected (P.run T k).1 (P.run T k).2).isSome)
    {c : List T.Dart} {d : T.Dart}
    (hd : P.selected (P.run T n).1 (P.run T n).2 = some (c, d))
    {e : Event} (he : Admissible c.length e)
    (hw : 0 < eventWeight c.length e)
    (hS : boltzmann T.perimeter {U | P.SameHistory T U n} ≠ 0) :
    ∃ U : Triangulation, Finite U.Dart ∧ U.perimeter = T.perimeter ∧
      P.SameHistory T U n ∧ P.observedEvent U n = some e := by
  obtain ⟨L, R, j, hj, hh, rfl⟩ := P.selected_split hd
  let C := {U : Triangulation | P.SameHistory T U n ∧ P.observedEvent U n = some e}
  have hC : boltzmann T.perimeter C ≠ 0 := by
    change boltzmann T.perimeter {U ∈ {U | P.SameHistory T U n} |
      P.observedEvent U n = some e} ≠ 0
    rw [P.boltzmann_event_on_history T hsteps hh hj hd he]
    exact mul_ne_zero hS (ne_of_gt (ENNReal.ofReal_pos.mpr hw))
  obtain ⟨U, hU, hF, hp⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hC
    (ae_mono Measure.restrict_le_self (BoltzmannProbability.ae_finite_perimeter T.perimeter))
  exact ⟨U, hF, hp, hU.1, hU.2⟩

/-- The selected perimeter is the value at the selected hole index. -/
theorem run_selected_position {T : Triangulation} {n : ℕ} {p : Position} {q : ℕ}
    (hchoose : P.choose (P.run T n).2 ((P.run T n).1.holes.map List.length) = some p)
    (hper : ((P.run T n).1.holes.map List.length)[p.1]? = some q) (hk : p.2 < q) :
    ∃ c : List T.Dart, ∃ d : T.Dart, c.length = q ∧
      P.selected (P.run T n).1 (P.run T n).2 = some (c, d) := by
  rw [List.getElem?_map] at hper
  obtain ⟨c, hc, hlen⟩ := Option.map_eq_some_iff.mp hper
  have hj : p.2 < c.length := by simpa only [hlen] using hk
  exact ⟨c, c[p.2], hlen, by
    simp [selected, hchoose, atPosition, hc, List.getElem?_eq_getElem hj]⟩

end Policy
end StatefulPeeling
end PlanarMapsGrowthFragmentations
