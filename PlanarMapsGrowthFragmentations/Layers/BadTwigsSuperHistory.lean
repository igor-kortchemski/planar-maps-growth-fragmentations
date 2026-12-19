/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.BadTwigsProcess
public import PlanarMapsGrowthFragmentations.Twigs.CellSystemMapTrace

/-!
# Bad-twig tags from the explored history

The tag follows the larger child at a split. The smaller child also checks its own birth
perimeter. This only uses the current peel, although ranking daughters uses the full career.
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations
namespace BadTwigs
namespace Super

open WithHoles PeelingD2 Twigs LocallyLargestChainNode Lemma17Node Proposition3Finite

/-- The ordered replacement perimeters with their badness tags. -/
noncomputable def replacement (b : ℝ) (bad : Bool) : List ℕ → List (ℕ × Bool)
  | [] => []
  | [s] => [(s, bad)]
  | a :: c :: _ =>
    if c ≤ a then [(a, bad), (c, bad || decide ((c : ℝ) ≤ b))]
    else [(a, bad || decide ((a : ℝ) ≤ b)), (c, bad)]

/-- The perimeters and badness tags of the holes, in exploration order. -/
noncomputable def taggedHoles (A : PeelingAlgorithm) (b : ℝ) (T : Triangulation) :
    ℕ → List (ℕ × Bool)
  | 0 => [(T.perimeter, decide ((T.perimeter : ℝ) ≤ b))]
  | n + 1 =>
    let pending := taggedHoles A b T n
    match peelObservation A T n with
    | none => pending
    | some (i, qs) =>
      pending.take i ++ replacement b (pending[i]?.map Prod.snd |>.getD false) qs ++
        pending.drop (i + 1)

/-- The tags and perimeters are determined by the explored history. -/
theorem taggedHoles_iso (A : PeelingAlgorithm) (b : ℝ) {T U : Triangulation} {n : ℕ}
    {f : T.Dart → U.Dart} (h : IsIso f (A.explore T n) (A.explore U n)) :
    taggedHoles A b T n = taggedHoles A b U n := by
  induction n with
  | zero =>
    have hp := MartingaleNode.perimeter_eq_of_history A ⟨f, h⟩
    simp only [taggedHoles, hp]
  | succ n ih =>
    rw [taggedHoles, taggedHoles, ih (explore_isIso_of_le reachableRegions A (Nat.le_succ n) h),
      peelObservation_iso A h]

/-- At a stopped state the ordered tagged list is unchanged. -/
theorem taggedHoles_stop {A : PeelingAlgorithm} {b : ℝ} {T : Triangulation} {n : ℕ}
    (hn : A.next T (A.explore T n) = none) :
    taggedHoles A b T (n + 1) = taggedHoles A b T n := by
  simp [taggedHoles, peelObservation, hn]

/-- At a peel the selected tag determines the tags of the replacement holes. -/
theorem taggedHoles_step {A : PeelingAlgorithm} {b : ℝ} {T : Triangulation} {n : ℕ}
    {L R : List (List T.Dart)} {c : List T.Dart} {d : T.Dart}
    (hh : (A.explore T n).holes = L ++ c :: R) (hd : d ∈ c)
    (hn : A.next T (A.explore T n) = some d)
    {P Q : List (ℕ × Bool)} {z : ℕ × Bool}
    (ht : taggedHoles A b T n = P ++ z :: Q) (hP : P.length = L.length) :
    taggedHoles A b T (n + 1) =
      P ++ replacement b z.2 ((peelHole d (after d c)).map List.length) ++ Q := by
  obtain ⟨S, hS⟩ := reachableRegions T _ (explore_reachable A T n)
  have he : (A.explore T (n + 1)).holes = L ++ peelHole d (after d c) ++ R := by
    rw [explore_succ_some hn, peel_holes_append hS hh hd]
  rw [taggedHoles, peelObservation_eq hh hd hn, ht, he]
  simp only [List.map_append]
  have hb := replacementBlock_append (L.map List.length)
    ((peelHole d (after d c)).map List.length) (R.map List.length)
  simp only [List.length_map] at hb
  rw [hb, ← hP]
  simp

/-- A list with the given perimeters can be split at the same selected position. -/
theorem split_tagged {P : List (ℕ × Bool)} {L R : List ℕ} {m : ℕ}
    (h : P.map Prod.fst = L ++ m :: R) :
    ∃ B C bad, P = B ++ (m, bad) :: C ∧ B.map Prod.fst = L ∧ C.map Prod.fst = R := by
  induction L generalizing P with
  | nil =>
    rcases P with _ | ⟨⟨q, bad⟩, C⟩
    · simp at h
    · simp at h
      obtain ⟨rfl, hC⟩ := h
      exact ⟨[], C, bad, rfl, rfl, hC⟩
  | cons l L ih =>
    rcases P with _ | ⟨⟨q, tag⟩, P⟩
    · simp at h
    · simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
      obtain ⟨B, C, bad, rfl, hB, hC⟩ := ih h.2
      exact ⟨(q, tag) :: B, C, bad, rfl, by simp [h.1, hB], hC⟩

private theorem replacement_fst (b : ℝ) (bad : Bool) (qs : List ℕ) (h : qs.length ≤ 2) :
    (replacement b bad qs).map Prod.fst = qs := by
  rcases qs with _ | ⟨a, _ | ⟨c, _ | ⟨d, qs⟩⟩⟩
  · rfl
  · rfl
  · simp [replacement]; split <;> rfl
  · simp at h

/-- The first coordinates are the actual perimeters in exploration order. -/
theorem taggedHoles_fst (A : PeelingAlgorithm) (b : ℝ) (T : Triangulation) (n : ℕ) :
    (taggedHoles A b T n).map Prod.fst = (A.explore T n).holes.map List.length := by
  induction n with
  | zero => simp [taggedHoles, PeelingAlgorithm.explore, start, length_boundary]
  | succ n ih =>
    cases hn : A.next T (A.explore T n) with
    | none => rw [taggedHoles_stop hn, explore_succ_none hn, ih]
    | some d =>
      obtain ⟨c, hc, hd⟩ := A.mem_hole T _ _ hn
      obtain ⟨L, R, hh⟩ := List.append_of_mem hc
      rw [hh, List.map_append, List.map_cons] at ih
      obtain ⟨P, Q, bad, ht, hP, hQ⟩ := split_tagged ih
      have hl := congrArg List.length hP
      simp only [List.length_map] at hl
      obtain ⟨S, hS⟩ := reachableRegions T _ (explore_reachable A T n)
      rw [taggedHoles_step hh hd hn ht hl, explore_succ_some hn, peel_holes_append hS hh hd]
      have hlen : ((peelHole d (after d c)).map List.length).length ≤ 2 := by
        rw [peelHole_perimeters]
        cases event d (after d c) <;> simp
      simp only [List.map_append, replacement_fst b bad _ hlen, hP, hQ]

end Super
end BadTwigs
end PlanarMapsGrowthFragmentations
