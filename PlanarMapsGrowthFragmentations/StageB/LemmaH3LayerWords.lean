/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaH3LayerPosition
public import PlanarMapsGrowthFragmentations.StageB.LemmaH3PrefixCodes

/-!
# Updating the height word of a marked contour

The ordered H1 outcomes determine the new contour word, including its first
dart.
-/

@[expose] public section

open scoped Classical

namespace PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus

open PeelingD2 WithHoles Lemma13Geometry

/-- At a split, the first child's contour starts at the last corner of its
arc. The second child's contour starts at the peeled origin. -/
theorem split_heights_exact {T : Triangulation} {H : WithHoles T.toRootedMap}
    (hH : H.Reachable) {c : List T.Dart} (hc : c ∈ H.holes)
    {d : T.Dart} (hd : d ∈ c) {k : ℕ} (hk : event d (after d c) = .split k) :
    ∃ c₁ c₂, peelHole d (after d c) = [c₁, c₂] ∧
      heights c₁ =
        (((heights (after d c)) ++ [T.height (T.origin d)]).take (k + 1)).rotate k ∧
      heights c₂ = T.height (T.origin d) :: (heights (after d c)).drop k := by
  let l := after d c
  let v := T.origin (T.face (T.face d))
  let p : T.Dart → Bool := fun e => decide (T.origin e ≠ v)
  have hn : l ≠ [T.edge d] := by
    intro he
    simp [event, show after d c = l from rfl, he] at hk
  have hex : ∃ e ∈ d :: l, T.origin e = v := by
    by_contra he
    rw [event, ite_eq_right hn, ite_eq_right he] at hk
    cases hk
  have ht : (l.takeWhile p).length = k := by
    rw [event, ite_eq_right hn, ite_eq_left hex] at hk
    exact Event.split.inj hk
  have hs : d ∉ H.sides := fun he => hn ((after_eq_iff_mem_sides hH hc hd).mpr he)
  have hf := leftFace_ne_external_of_not_side (valid_of_reachable hH) hs
  have ha : T.origin (T.edge (T.face d)) = v := (origin_face_eq_target (T.face d)).symm
  have hb : T.origin (T.edge (T.face (T.face d))) = T.origin d := target_third hf
  let u := l.takeWhile p
  let w := l.dropWhile p
  have huv : u ++ w = l := List.takeWhile_append_dropWhile
  have hdrop : w = l.drop k := by rw [← huv, ← ht, List.drop_append_length]
  refine ⟨T.edge (T.face d) :: u, T.edge (T.face (T.face d)) :: w, ?_, ?_, ?_⟩
  · rw [peelHole, ite_eq_right hn, ite_eq_left hex]
  · have hlen : (heights u).length = k := by simpa [heights, u] using ht
    have hfirst :
        ((heights l ++ [T.height (T.origin d)]).take (k + 1)) =
          heights u ++ [T.height v] := by
      cases hw : w with
      | nil =>
        have hv : T.origin d = v := by
          obtain ⟨e, he, he'⟩ := hex
          rcases List.mem_cons.mp he with rfl | he
          · exact he'
          · have H := List.dropWhile_eq_nil_iff.mp hw e he
            simp [p, he'] at H
        have hlu : u = l := by simpa only [hw, List.append_nil] using huv
        rw [← hlu, hv, ← hlen]
        exact List.take_of_length_le (by simp)
      | cons x xs =>
        have hx : T.origin x = v := by
          have hpos : 0 < (l.dropWhile p).length := by simp [show l.dropWhile p = x :: xs from hw]
          have H := List.dropWhile_get_zero_not (p := p) l hpos
          have hget : (l.dropWhile p)[0] = x := List.getElem_of_eq hw hpos
          simp only [List.get_eq_getElem, hget] at H
          simpa [p] using H
        have hword : heights l = heights u ++ T.height (T.origin x) :: heights xs := by
          simpa only [heights, hw, List.map_append, List.map_cons] using
            congrArg (fun z => heights z) huv.symm
        rw [hword, List.append_assoc, ← hlen, List.take_append, Nat.add_sub_cancel_left,
          List.take_of_length_le (by omega)]
        simp [hx]
    change heights (T.edge (T.face d) :: u) = _
    rw [show after d c = l from rfl, hfirst, ← hlen, List.rotate_append_length_eq]
    simp [heights, ha]
  · simp [heights, hb, hdrop, l]

/-- Rotate a height word to the chosen dart and discard that dart's height. -/
def layerTail (w : List ℕ) (i : ℕ) : List ℕ := (w.rotate i).tail

/-- Height word of the growth child of a marked peel. -/
def growWord (w : List ℕ) (i : ℕ) : List ℕ :=
  let h := (w.rotate i).headD 0
  h :: (h + 1) :: layerTail w i

/-- Height word of the surviving child of a split. The orientation records
whether the ordinary sibling is the first hole. -/
def splitWord (w : List ℕ) (i k j : ℕ) (ordinaryFirst : Bool) : List ℕ :=
  let h := (w.rotate i).headD 0
  let l := layerTail w i
  if ordinaryFirst then h :: l.drop j
  else ((l ++ [h]).take (k - j)).rotate (k - j - 1)

theorem rotated_word {T : RootedMap} {c : List T.Dart} (hc : c.Nodup)
    {i : ℕ} (hi : i < c.length) :
    (heights c).rotate i = T.height (T.origin c[i]) :: heights (after c[i] c) := by
  have he : c.idxOf c[i] = i := hc.idxOf_getElem i hi
  have hd : c[i] ∈ c := List.getElem_mem hi
  calc
    _ = (heights c).rotate (c.idxOf c[i]) := congrArg (List.rotate (heights c)) he.symm
    _ = _ := by rw [heights, ← List.map_rotate, ← cons_after hd, List.map_cons]; rfl

private theorem replacement_eq {T : Triangulation} (P : PeelingAlgorithm) {n : ℕ}
    {L R : List (List T.Dart)} {c : List T.Dart}
    (hc : (P.explore T n).holes = L ++ c :: R)
    {i : ℕ} (hi : i < c.length) (hd : P.next T (P.explore T n) = some c[i])
    {q : List (List T.Dart)} (hq : (P.explore T (n + 1)).holes = L ++ q ++ R) :
    peelHole c[i] (after c[i] c) = q := by
  obtain ⟨S, hS⟩ := reachableRegions T _ (explore_reachable P T n)
  rw [Proposition3Finite.explore_succ_of_next P T n hd,
    peel_holes_append hS hc (List.getElem_mem hi)] at hq
  exact List.append_cancel_left (List.append_cancel_right hq)

/-- A growth outcome updates the actual marked contour by the height word
of a creation at the selected minimum. -/
theorem growth_word_of_explore {T : Triangulation} {P : PeelingAlgorithm} (hP : P.IsLayers)
    {n : ℕ} {L R : List (List T.Dart)} {c q : List T.Dart}
    (hc : (P.explore T n).holes = L ++ c :: R)
    {i : ℕ} (hi : i < c.length) (hd : P.next T (P.explore T n) = some c[i])
    (hq : (P.explore T (n + 1)).holes = L ++ [q] ++ R) :
    heights q = growWord (heights c) i := by
  have hr := explore_reachable P T n
  obtain ⟨S, hS⟩ := reachableRegions T _ hr
  have hcm : c ∈ (P.explore T n).holes := hc ▸ List.mem_append_right _ List.mem_cons_self
  have hdm : c[i] ∈ c := List.getElem_mem hi
  have hl := replacement_eq P hc hi hd hq
  have hp := peelHole_perimeters c[i] (after c[i] c)
  rw [hl] at hp
  have he : event c[i] (after c[i] c) = .grow := by
    cases h : event c[i] (after c[i] c) <;> simp_all
  have hmin := (IsLayersFrozenBelow.next_spec hP reachableRegions hd hcm hdm).2
    c hcm (by positivity)
  have hword := grow_heights hr hcm hdm hmin he (hl.symm ▸ List.mem_singleton_self q)
  rw [hword, growWord, layerTail, rotated_word (hS.simple c hcm).nodup hi]
  rfl

/-- A split updates the surviving child's height word using the ordinary
sibling perimeter and the orientation of the split. -/
theorem split_word_of_explore {T : Triangulation} {P : PeelingAlgorithm}
    {n : ℕ} {L R : List (List T.Dart)} {c q e : List T.Dart}
    (hc : (P.explore T n).holes = L ++ c :: R)
    {i : ℕ} (hi : i < c.length) (hd : P.next T (P.explore T n) = some c[i])
    {k j : ℕ} (hqk : q.length = k - j) (hej : e.length = j + 1)
    (o : Bool)
    (hq : (P.explore T (n + 1)).holes = L ++ (if o then [e, q] else [q, e]) ++ R) :
    heights q = splitWord (heights c) i k j o := by
  have hr := explore_reachable P T n
  obtain ⟨S, hS⟩ := reachableRegions T _ hr
  have hcm : c ∈ (P.explore T n).holes := hc ▸ List.mem_append_right _ List.mem_cons_self
  have hdm : c[i] ∈ c := List.getElem_mem hi
  have hl := replacement_eq P hc hi hd hq
  have hp := peelHole_perimeters c[i] (after c[i] c)
  rw [hl] at hp
  have he : ∃ t, event c[i] (after c[i] c) = .split t := by
    cases h : event c[i] (after c[i] c) <;> cases o <;> simp_all
  obtain ⟨t, ht⟩ := he
  rw [ht] at hp
  obtain ⟨a, b, hab, ha, hb⟩ := split_heights_exact hr hcm hdm ht
  rw [hl] at hab
  rw [splitWord, layerTail, rotated_word (hS.simple c hcm).nodup hi]
  cases o
  · simp only [Bool.false_eq_true, ite_false, List.headD_cons, List.tail_cons] at hab hp ⊢
    obtain ⟨rfl, rfl⟩ := by simpa only [List.cons.injEq, and_true] using hab.symm
    have hlen := congrArg List.head? hp
    have ht' : t + 1 = k - j := by simpa [hqk] using hlen.symm
    simpa only [ht', show k - j - 1 = t by omega] using ha
  · simp only [ite_true, List.headD_cons, List.tail_cons] at hab hp ⊢
    obtain ⟨rfl, rfl⟩ := by simpa only [List.cons.injEq, and_true] using hab.symm
    have ht' : t = j := by
      have hlen := congrArg List.head? hp
      simp [hej] at hlen
      omega
    simpa only [ht'] using hb

end PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus
