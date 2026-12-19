/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFPhaseTwo
public import PlanarMapsGrowthFragmentations.StageB.LemmaFPhaseOneControl

/-!
# Cyclic active-arc preservation during finite phase-two paths
-/

@[expose] public section

open scoped Classical List

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open StatefulPeeling PeelingD2

/-- An encoded interval is a cyclic active arc. -/
theorem EncodesInterval.isActiveArc {labels : List Label} {flags : List Bool}
    (h : EncodesInterval labels flags) : IsActiveArc Label.active labels := by
  obtain ⟨g, hg⟩ := h
  refine ⟨flags.map activeLabel, inactiveGap g, hg, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    cases b <;> rfl
  · intro a ha
    have h := List.eq_of_mem_replicate ha
    subst a
    rfl

/-- Linearizing the active arc of a cycle yields an encoding. -/
theorem IsActiveArc.encodesInterval {labels : List Label}
    (h : IsActiveArc Label.active labels) : ∃ flags, EncodesInterval labels flags := by
  obtain ⟨a, b, hr, ha, hb⟩ := h
  let flags := a.map (fun x => x == .high)
  have he : flags.map activeLabel = a := by
    change (a.map _).map _ = _
    rw [List.map_map]
    calc
      _ = a.map id := by
        apply List.map_congr_left
        intro x hx
        have hh := ha x hx
        cases x <;> first | contradiction | rfl
      _ = _ := List.map_id _
  have hb' : b = inactiveGap b.length :=
    List.eq_replicate_of_mem (fun x hx => by
      have hh := hb x hx
      cases x <;> first | contradiction | rfl)
  refine ⟨flags, b.length, ?_⟩
  rw [he, ← hb']
  exact hr

private theorem finish_has_low {f : List Bool} (h : f ≠ []) : false ∈ idealFinish f := by
  by_cases hh : false ∈ f
  · simpa only [idealFinish, ite_eq_left hh] using hh
  · rw [idealFinish, ite_eq_right hh]
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ h
    exact List.mem_map.mpr ⟨b, hb, rfl⟩

private theorem finish_retain_arc {s : IntervalState} (h : IsActiveArc Label.active s.labels)
    {j : ℕ} (hj : j < s.labels.length) :
    ∃ flags, EncodesInterval
      (finishLayer {s with labels := retainOrActivate s.labels j}).labels flags ∧
      false ∈ flags := by
  by_cases ha : s.labels.any Label.active = true
  · obtain ⟨f, hf⟩ := h.encodesInterval
    have hp : 0 < f.length := by
      rw [← hf.active_count]
      exact List.countP_pos_iff.mpr (List.any_eq_true.mp ha)
    exact ⟨idealFinish f, by simpa only [retainOrActivate, ite_eq_left ha] using finish_encoding hf,
      finish_has_low (List.length_pos_iff.mp hp)⟩
  · have hn := List.any_eq_false.mp (Bool.eq_false_iff.mpr ha)
    have hrep : s.labels = inactiveGap s.labels.length := List.eq_replicate_of_mem fun a ha => by
      have hh := hn a ha
      cases a <;> first | contradiction | rfl
    let f : Label → Label := fun a => if a = .low then .high else a
    have hmap : ((inactiveGap s.labels.length).set j Label.low).map f =
        (inactiveGap s.labels.length).set j Label.high := by
      rw [List.map_set, List.map_replicate]
      rfl
    obtain ⟨g, hg⟩ := singleton_encoding hj
    have hw : EncodesInterval (retainOrActivate s.labels j) [true] := by
      rw [retainOrActivate, ite_eq_right ha]
      nth_rw 1 [hrep]
      rw [← hmap]
      refine ⟨g, ?_⟩
      simpa [f, activeLabel, inactiveGap] using hg.map f
    exact ⟨idealFinish [true], finish_encoding hw, finish_has_low (by simp)⟩

private theorem left_raw_arc {head : Label} {t : List Label}
    (h : IsActiveArc Label.active (head :: t)) (i : ℕ) :
    IsActiveArc Label.active ((t.drop i).headD head :: t.take i) := by
  cases hd : t.drop i with
  | nil => exact h.of_sublist ((List.take_sublist i t).cons_cons head)
  | cons a r =>
    have hs : t.take i ++ [a] <+ t := by
      nth_rw 2 [← List.take_append_drop i t]
      rw [hd]
      exact (List.sublist_append_left _ _).append_left _
    have hsub := h.of_sublist (hs.trans (List.sublist_cons_self head t))
    exact hsub.rotate List.isRotated_append

/-- Even across a wrap-around split the strict finite-cycle update preserves
cyclic contiguity. The singleton fallback is included. -/
theorem finiteCycle_encodes_next {s : IntervalState} {flags : List Bool} {j : ℕ}
    (henc : EncodesInterval s.labels flags) (hj : s.labels[j]? = some .low)
    {e : OrientedJump} (he : e = .grow ∨ 2 * e.loss + 1 < s.labels.length) :
    ∃ f, EncodesInterval
      (s.advance (s.hole, j) (finiteIntervalEvent s.labels.length e)).labels f ∧ false ∈ f := by
  obtain ⟨l, r, g, _, hr⟩ := henc.at_low hj
  let t := r.map activeLabel ++ inactiveGap g ++ l.map activeLabel
  have ht : s.labels.rotate j = Label.low :: t := hr
  have hh : IsActiveArc Label.active (Label.low :: t) :=
    henc.isActiveArc.rotate ⟨j, ht⟩
  have hlen := congrArg List.length ht
  simp only [List.length_rotate, List.length_cons] at hlen
  cases e with
  | grow =>
    refine ⟨idealStep (l ++ false :: r) l.length .grow, ?_, idealStep_has_low _ _ _⟩
    exact finiteInterval_grow (pos := (s.hole, j)) (b := false) (l := l) (r := r) (g := g) hr
  | left k =>
    have hk : 2 * k + 1 < s.labels.length := he.resolve_left (by simp)
    rw [advance_left_shape (pos := (s.hole, j)) ht hk]
    exact finish_retain_arc
      (s := {s with labels := (t.drop (t.length - k)).headD Label.low :: t.take (t.length - k)})
      (left_raw_arc hh _) (by simp)
  | right k =>
    have hk : 2 * k + 1 < s.labels.length := he.resolve_left (by simp)
    have hlt : k < (t.drop k).length := by simp only [List.length_drop]; omega
    unfold IntervalState.advance finiteIntervalEvent
    rw [ht]
    dsimp only
    rw [ite_eq_right (not_le_of_gt hlt)]
    exact finish_retain_arc
      (s := {s with hole := s.hole + 1, labels := Label.low :: t.drop k})
      (hh.of_sublist ((List.drop_sublist k t).cons_cons Label.low)) (by simp; omega)

end LemmaF
end PlanarMapsGrowthFragmentations
