/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.TwigClockChronology
public import PlanarMapsGrowthFragmentations.Proofs.Lemma13Trace

/-!
# Oriented increments at chronological peels

The one-step law is tested against sets in the full exploration filtration. It uses the
profile and perimeter of the hole selected by the algorithm in the current history.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical ENNReal

namespace PlanarMapsGrowthFragmentations.Corollary18Node

open WithHoles PeelingD2 Twigs LocallyLargestChainNode MartingaleNode Proposition3Finite
open Lemma13Geometry Lemma17Node

/-- The selected cycle, with an empty default when exploration has stopped. -/
noncomputable def selectedCycle (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ) :
    List T.Dart :=
  ((selectedHoleIndex A T n).bind fun i => (A.explore T n).holes[i]?).getD []

theorem selectedCycle_eq {A : PeelingAlgorithm} {T : Triangulation} {n : ℕ}
    {L R : List (List T.Dart)} {c : List T.Dart} {d : T.Dart}
    (hh : (A.explore T n).holes = L ++ c :: R) (hd : d ∈ c)
    (hn : A.next T (A.explore T n) = some d) : selectedCycle A T n = c := by
  simp [selectedCycle, selectedHoleIndex_eq hh hd hn, hh]

/-- Current selected cycles correspond under isomorphism of the revealed history. -/
theorem selectedCycle_iso (A : PeelingAlgorithm) {T U : Triangulation} {n : ℕ}
    {f : T.Dart → U.Dart} (hf : IsIso f (A.explore T n) (A.explore U n)) :
    selectedCycle A U n = (selectedCycle A T n).map (across f) := by
  unfold selectedCycle
  rw [← selectedHoleIndex_iso A hf, hf.holes]
  cases selectedHoleIndex A T n with
  | none => rfl
  | some i =>
    simp only [Option.bind_some, List.getElem?_map]
    cases (A.explore T n).holes[i]? <;> rfl

/-- The ordered event at the selected hole, with a default when exploration has stopped. -/
noncomputable def selectedEvent (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ) : Event :=
  ((A.next T (A.explore T n)).map fun d => event d (after d (selectedCycle A T n))).getD
    .close

/-- The selected event is determined by the ordered observation of this peel. -/
theorem selectedEvent_eq_observation (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ) :
    selectedEvent A T n =
      ((peelObservation A T n).map fun x => decodeEvent 0 0 x.2).getD .close := by
  cases hn : A.next T (A.explore T n) with
  | none => simp [selectedEvent, peelObservation, hn]
  | some d =>
    obtain ⟨c, hc, hd⟩ := A.mem_hole T _ _ hn
    obtain ⟨L, R, hh⟩ := List.append_of_mem hc
    obtain ⟨S, hS⟩ := reachableRegions T _ (explore_reachable A T n)
    rw [peelObservation_eq hh hd hn, explore_succ_of_some hn, peel_holes_append hS hh hd,
      List.map_append, List.map_append, replacement_perimeters _ hd _ rfl]
    have hb := replacementBlock_append (L.map List.length)
      (replacementPerimeters c.length (event d (after d c))) (R.map List.length)
    simp only [List.length_map] at hb
    simp only [hb, Option.map_some, Option.getD_some, selectedEvent, hn,
      selectedCycle_eq hh hd hn]
    simpa only [List.length_nil, List.nil_append, List.append_nil] using
      (decode_replacement [] [] c.length (event d (after d c))).symm

/-- The change of mean height along the larger child of the selected hole. -/
noncomputable def selectedIncrement (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ) : ℝ :=
  ((A.next T (A.explore T n)).map fun d =>
    let c := selectedCycle A T n
    meanHeight ((newCycles d c)[0]?.getD []) - meanHeight c).getD 0

/-- The increment assigned by the oriented event agrees with the actual change of mean
height in every selected cycle of perimeter at least three. -/
theorem selectedIncrement_eq_event {A : PeelingAlgorithm} (hA : A.IsLayers)
    {T : Triangulation} {n : ℕ} (hm : 3 ≤ (selectedCycle A T n).length) :
    selectedIncrement A T n =
      eventIncrement (selectedCycle A T n).length (highCount (selectedCycle A T n))
        (selectedEvent A T n) := by
  cases hn : A.next T (A.explore T n) with
  | none => simp [selectedCycle, selectedHoleIndex, hn] at hm
  | some d =>
    obtain ⟨c, hc, hd⟩ := A.mem_hole T _ _ hn
    obtain ⟨L, R, hh⟩ := List.append_of_mem hc
    rw [selectedCycle_eq hh hd hn] at hm
    simp only [selectedIncrement, selectedEvent, hn, Option.map_some, Option.getD_some,
      selectedCycle_eq hh hd hn]
    obtain ⟨q, hq⟩ : ∃ q, (newCycles d c)[0]? = some q := by
      rcases newCycles_cases hd with h | h | h
      · omega
      · obtain ⟨q, hq, -⟩ := h
        exact ⟨q, by simp [hq]⟩
      · obtain ⟨q, r, hq, -⟩ := h
        exact ⟨q, by simp [hq]⟩
    cases he : event d (after d c) with
    | close =>
      have hclose : after d c = [T.edge d] := by
        unfold event at he
        split at he
        · assumption
        · split at he <;> cases he
      have hlen := Twigs.length_cons_after hd
      rw [hclose] at hlen
      simp at hlen
      omega
    | grow =>
      obtain ⟨j, r, hp, -, hg⟩ :=
        grow_profile_of_isLayers hA hc hd hn he (mem_newCycles.mp (List.mem_of_getElem? hq))
      simpa only [eventIncrement, hq, Option.getD_some, (hp.counts (by omega)).2] using hg
    | split k =>
      simpa only [eventIncrement, hq, Option.getD_some] using
        (split_mean_of_isLayers hA hc hd hn he hq).1

/-- The expectation of a nonnegative test of the oriented event and height increment. -/
noncomputable def selectedStepMean (m j : ℕ) (F : ℕ → ℕ → Event → ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' E : {E // Admissible m E},
    ENNReal.ofReal (eventWeight m E.val) * F m j E.val (eventIncrement m j E.val)

/-- On a history class, the oriented event and increment at the current peel have the
Boltzmann law of the selected perimeter and high count. -/
theorem selectedStep_law (A : PeelingAlgorithm) (hA : A.IsLayers)
    (T : Triangulation) (n : ℕ) (hm : 3 ≤ (selectedCycle A T n).length)
    (F : ℕ → ℕ → Event → ℝ → ℝ≥0∞) :
    let S := {U : Triangulation | (A.explore T n).Same (A.explore U n)}
    (∫⁻ U in S, F (selectedCycle A U n).length (highCount (selectedCycle A U n))
        (selectedEvent A U n) (selectedIncrement A U n) ∂boltzmann T.perimeter) =
      boltzmann T.perimeter S *
        selectedStepMean (selectedCycle A T n).length (highCount (selectedCycle A T n)) F := by
  cases hn : A.next T (A.explore T n) with
  | none => simp [selectedCycle, selectedHoleIndex, hn] at hm
  | some d =>
    obtain ⟨c, hc, hd⟩ := A.mem_hole T _ _ hn
    obtain ⟨L, R, hh⟩ := List.append_of_mem hc
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
    let S := {U : Triangulation | (A.explore T n).Same (A.explore U n)}
    let G (E : Event) := F c.length (highCount c) E (eventIncrement c.length (highCount c) E)
    have hstay : ∀ U ∈ S,
        F (selectedCycle A U n).length (highCount (selectedCycle A U n))
          (selectedEvent A U n) (selectedIncrement A U n) =
        G (decodeEvent L.length R.length ((A.explore U (n + 1)).holes.map List.length)) := by
      rintro U ⟨f, hf⟩
      let q := c.map (across f)
      have hhu : (A.explore U n).holes =
          L.map (List.map (across f)) ++ q :: R.map (List.map (across f)) := by
        rw [hf.holes, hh, List.map_append, List.map_cons]
      have hdu : across f c[k] ∈ q := List.mem_map_of_mem hd
      have hnu : A.next U (A.explore U n) = some (across f c[k]) := by
        rw [A.next_eq T U _ _ _ (explore_reachable A T n) (explore_reachable A U n) hf, hn]
        rfl
      have hcu := selectedCycle_eq hhu hdu hnu
      have hlen : (selectedCycle A U n).length = c.length := by simp [hcu, q]
      have hhigh : highCount (selectedCycle A U n) = highCount c :=
        highCount_eq_of_heights_eq (by rw [hcu]; exact heights_map_across hA hf hc)
      have hmu : 3 ≤ (selectedCycle A U n).length := by
        rwa [hlen, ← selectedCycle_eq hh hd hn]
      obtain ⟨B, hB⟩ := reachableRegions U _ (explore_reachable A U n)
      rw [selectedIncrement_eq_event hA hmu, hlen, hhigh]
      rw [explore_succ_of_some hnu, peel_holes_append hB hhu hdu,
        List.map_append, List.map_append, replacement_perimeters _ hdu _ rfl]
      have hdec := decode_replacement ((L.map (List.map (across f))).map List.length)
        ((R.map (List.map (across f))).map List.length) q.length
        (event (across f c[k]) (after (across f c[k]) q))
      simp only [List.length_map] at hdec
      rw [hdec]
      simp only [G, selectedEvent, hnu, Option.map_some, hcu, Option.getD_some]
    have hS := nullMeasurableSet_history T.perimeter A T n
    change (∫⁻ U in S, _ ∂_) = _
    rw [lintegral_congr_ae ((ae_restrict_iff'₀ hS).mpr (Eventually.of_forall hstay)),
      selectedCycle_eq hh hd hn]
    have h := one_step_event_law A hh hk hn G
    have hpos := boltzmann_history_pos reachableRegions A T n
    let := boltzmannProbability T.perimeter T.perimeter_pos
    have heq := congrArg (fun z => z * boltzmann T.perimeter S) h
    rw [ENNReal.div_mul_cancel hpos.ne' (measure_ne_top _ _), mul_comm] at heq
    exact heq

end PlanarMapsGrowthFragmentations.Corollary18Node
