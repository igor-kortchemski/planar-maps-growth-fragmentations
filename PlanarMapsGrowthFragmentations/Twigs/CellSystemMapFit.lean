/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Twigs.CellSystemMapTree

/-!
# Replay succeeds exactly for the tree that fits the exploration
-/

@[expose] public section

open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

open WithHoles PeelingD2 Proposition3Finite Twigs LocallyLargestChainNode

private theorem fits_wait {A : PeelingAlgorithm} {T : Triangulation} {n : ℕ}
    {d : T.Dart} {c : List T.Dart} (hn : A.next T (A.explore T n) = some d) (hd : d ∉ c)
    (s : PeelTree) : s.Fits A T (n, c) ↔ s.Fits A T (n + 1, c) := by
  by_cases hp : ∃ m, PeeledAt A (n, c) m
  · obtain ⟨m, ha, e, he, hm⟩ := exists_first_peel hp
    have hlt : n < m := lt_of_le_of_ne ha.1 fun h => by
      subst m
      exact hd ((Option.some.inj (hn.symm.trans hm)).symm ▸ he)
    have ha' : AliveAt A (n + 1, c) m :=
      ⟨hlt, fun l hl h => ha.2 l hl ⟨Nat.le_of_succ_le h.1, h.2⟩⟩
    cases s <;> simp only [PeelTree.Fits, children_of_peel ha he hm,
      children_of_peel ha' he hm]
  · have hp' : ∀ m, ¬ PeeledAt A (n + 1, c) m :=
      fun m h => hp ⟨m, Nat.le_of_succ_le h.1, h.2⟩
    have never_fit (m : ℕ) (hm : ∀ a, ¬ PeeledAt A (m, c) a) (t : PeelTree) :
        ¬ t.Fits A T (m, c) := by
      induction t with
      | close p => simp [PeelTree.Fits, children_of_never hm]
      | grow p u ih => simpa [PeelTree.Fits, children_of_never hm] using
          (fun (_ : p = c.length) => ih)
      | split p u v => simp [PeelTree.Fits, children_of_never hm]
    exact iff_of_false (never_fit n (not_exists.mp hp) s) (never_fit _ hp' s)

private def FitsForest (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ)
    (Q : List PeelTree) (C : List (List T.Dart)) : Prop :=
  List.Forall₂ (fun s c => s.Fits A T (n, c)) Q C

private theorem fitsForest_append {A : PeelingAlgorithm} {T : Triangulation} {n : ℕ}
    {B C : List PeelTree} {L R : List (List T.Dart)} (h : B.length = L.length) :
    FitsForest A T n (B ++ C) (L ++ R) ↔
      FitsForest A T n B L ∧ FitsForest A T n C R := by
  induction B generalizing L with
  | nil => cases L <;> simp_all [FitsForest]
  | cons s B ih =>
    cases L with
    | nil => simp at h
    | cons c L =>
      change B.length + 1 = L.length + 1 at h
      simp only [List.cons_append, FitsForest, List.forall₂_cons]
      have he := ih (L := L) (by omega)
      unfold FitsForest at he
      rw [he, and_assoc]

private theorem fitsForest_wait {A : PeelingAlgorithm} {T : Triangulation} {n : ℕ}
    {d : T.Dart} (hn : A.next T (A.explore T n) = some d)
    {Q : List PeelTree} {C : List (List T.Dart)} (hC : ∀ c ∈ C, d ∉ c) :
    FitsForest A T n Q C ↔ FitsForest A T (n + 1) Q C := by
  unfold FitsForest
  rw [List.forall₂_iff_get, List.forall₂_iff_get]
  refine and_congr_right (fun h => ?_)
  constructor <;> intro H i hi hj
  · exact (fits_wait hn (hC _ (List.getElem_mem hj)) _).mp (H i hi hj)
  · exact (fits_wait hn (hC _ (List.getElem_mem hj)) _).mpr (H i hi hj)

private theorem fits_at_peel {A : PeelingAlgorithm} {T : Triangulation} {n : ℕ} {d : T.Dart}
    {c : List T.Dart} (hd : d ∈ c) (hn : A.next T (A.explore T n) = some d)
    {s : PeelTree} (hs : s.size = c.length) :
    s.Fits A T (n, c) ↔
      ∃ Q, s.replacement ((peelHole d (after d c)).map List.length) = some Q ∧
        FitsForest A T (n + 1) Q (peelHole d (after d c)) := by
  let C := peelHole d (after d c)
  have hc := children_of_peel (aliveAt_self A (n, c)) hd hn
  change A.children T (n, c) = (C.mergeSort fun c c' => c'.length ≤ c.length).map
    (fun c => (n + 1, c)) at hc
  have hlen : C.length ≤ 2 := by
    rw [← List.length_map (f := List.length)]
    change ((peelHole d (after d c)).map List.length).length ≤ 2
    rw [replacement_perimeters T.toRootedMap hd _ rfl]
    cases event d (after d c) <;> simp [replacementPerimeters]
  change s.Fits A T (n, c) ↔ ∃ Q, s.replacement (C.map List.length) = some Q ∧
    FitsForest A T (n + 1) Q C
  rcases C with _ | ⟨a, _ | ⟨b, _ | ⟨e, C⟩⟩⟩
  · cases s <;> simp_all [PeelTree.Fits, PeelTree.size, PeelTree.replacement, FitsForest]
  · cases s with
    | close p => simp [PeelTree.Fits, hc, PeelTree.replacement]
    | grow p s =>
      change p = c.length at hs
      simp only [PeelTree.Fits, hs, true_and, List.mergeSort_singleton, List.map_cons,
        List.map_nil, List.cons.injEq, and_true, exists_eq_left', hc, PeelTree.replacement]
      by_cases h : a.length = s.size
      · simp [h, FitsForest]
      · simp only [ite_eq_right h, reduceCtorEq, false_and, exists_false]
        refine iff_false_intro ?_
        intro hf
        exact h (PeelTree.size_eq_of_fits hf).symm
    | split p s t => simp [PeelTree.Fits, hc, PeelTree.replacement]
  · by_cases hab : b.length ≤ a.length
    · simp [List.mergeSort_pair, hab] at hc
      cases s with
      | close p => simp [PeelTree.Fits, hc, PeelTree.replacement]
      | grow p s => simp [PeelTree.Fits, hc, PeelTree.replacement]
      | split p s t =>
        change p = c.length at hs
        simp only [PeelTree.Fits, hs, true_and, hc, List.cons.injEq, and_true,
          List.map_cons, List.map_nil, PeelTree.replacement,
          max_eq_left hab, min_eq_right hab, ite_eq_left hab]
        by_cases h : (a.length, b.length) = (s.size, t.size)
        · simp [h, FitsForest, List.forall₂_cons]
        · simp only [ite_eq_right h, reduceCtorEq, false_and, exists_false]
          refine iff_false_intro ?_
          rintro ⟨_, _, ⟨rfl, rfl⟩, hf, hg⟩
          exact h (Prod.ext (PeelTree.size_eq_of_fits hf).symm
            (PeelTree.size_eq_of_fits hg).symm)
    · have hba := le_of_lt (Nat.lt_of_not_ge hab)
      simp [List.mergeSort_pair, hab] at hc
      cases s with
      | close p => simp [PeelTree.Fits, hc, PeelTree.replacement]
      | grow p s => simp [PeelTree.Fits, hc, PeelTree.replacement]
      | split p s t =>
        change p = c.length at hs
        simp only [PeelTree.Fits, hs, true_and, hc, List.cons.injEq, and_true,
          List.map_cons, List.map_nil, PeelTree.replacement,
          max_eq_right hba, min_eq_left hba, ite_eq_right hab]
        by_cases h : (b.length, a.length) = (s.size, t.size)
        · simp [h, FitsForest, List.forall₂_cons, and_comm]
        · simp only [ite_eq_right h, reduceCtorEq, false_and, exists_false]
          refine iff_false_intro ?_
          rintro ⟨_, _, ⟨rfl, rfl⟩, hf, hg⟩
          exact h (Prod.ext (PeelTree.size_eq_of_fits hf).symm
            (PeelTree.size_eq_of_fits hg).symm)
  · simp at hlen

private def fitsState (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ) :
    Option (List PeelTree) → Prop
  | none => False
  | some Q => FitsForest A T n Q (A.explore T n).holes

private theorem fits_replay (A : PeelingAlgorithm) (hA : A.IsLayers) (T : Triangulation)
    {s : PeelTree} (hs : s.Positive) (n : ℕ) :
    s.Fits A T (0, T.boundary) ↔ fitsState A T n (replay A T s n) := by
  induction n with
  | zero =>
    by_cases h : s.size = T.perimeter
    · simp [replay, h, fitsState, FitsForest, PeelingAlgorithm.explore, start,
        List.forall₂_cons]
    · refine iff_of_false (fun hf => h ?_) (by simp [replay, h, fitsState])
      rw [← length_boundary]
      exact s.size_eq_of_fits hf
  | succ n ih =>
    rw [ih]
    cases hP : replay A T s n with
    | none => simp [replay, hP, fitsState]
    | some P =>
      obtain ⟨hsize, hpos⟩ := replay_pending_spec A T hs n hP
      cases hn : A.next T (A.explore T n) with
      | none =>
        have he := IsLayers.holes_of_next_none hA hn
        simp [replay, hP, peelObservation, hn, fitsState, he, explore_succ_none hn, FitsForest]
      | some d =>
        obtain ⟨L, c, R, hh, hd, hh'⟩ := peelData hn
        have hpair := pairwise_holes reachableRegions A T n
        rw [hh, List.pairwise_append, List.pairwise_cons] at hpair
        have hL (q : List T.Dart) (hq : q ∈ L) : d ∉ q :=
          fun hdq => List.disjoint_left.mp (hpair.2.2 q hq c (by simp)) hdq hd
        have hR (q : List T.Dart) (hq : q ∈ R) : d ∉ q :=
          fun hdq => List.disjoint_left.mp (hpair.2.1.1 q hq) hd hdq
        rw [hh] at hsize
        obtain ⟨B, t, C, rfl, hB, htc, hC⟩ := pending_split hsize
        have hlen : B.length = L.length := by simpa using congrArg List.length hB
        let raw := peelHole d (after d c)
        have ho := peelObservation_eq hh hd hn
        rw [hh', List.map_append, List.map_append] at ho
        have hb := replacementBlock_append (L.map List.length)
          (raw.map List.length) (R.map List.length)
        simp only [List.length_map] at hb
        rw [show peelHole d (after d c) = raw from rfl, hb] at ho
        simp only [replay, hP, Option.bind_some, ho, ← hlen, replacePending_append,
          fitsState, hh]
        rw [fitsForest_append hlen]
        have hcons : FitsForest A T n (t :: C) (c :: R) ↔
            t.Fits A T (n, c) ∧ FitsForest A T n C R := List.forall₂_cons
        rw [hcons, fits_at_peel hd hn htc, fitsForest_wait hn hL, fitsForest_wait hn hR]
        change (FitsForest A T (n + 1) B L ∧
          (∃ Q, t.replacement (raw.map List.length) = some Q ∧
            FitsForest A T (n + 1) Q raw) ∧ FitsForest A T (n + 1) C R) ↔ _
        cases hQ : t.replacement (raw.map List.length) with
        | none => simp
        | some Q =>
          have hQlen : Q.length = raw.length := by
            have he := (replacement_spec (hpos t (by simp)) hQ).1
            simpa using congrArg List.length he
          simp only [Option.some.injEq, exists_eq_left', Option.map_some, hh']
          rw [List.append_assoc B Q C, List.append_assoc L _ R,
            fitsForest_append hlen, fitsForest_append hQlen]

/-- A positive peel tree matches the map genealogy precisely when the replay completes. -/
theorem fits_iff_replay_complete (A : PeelingAlgorithm) (hA : A.IsLayers)
    (T : Triangulation) {s : PeelTree} (hs : s.Positive) :
    s.Fits A T (0, T.boundary) ↔ replay A T s s.peels = some [] := by
  rw [fits_replay A hA T hs s.peels]
  cases h : replay A T s s.peels with
  | none => simp [fitsState]
  | some P =>
    obtain rfl := replay_complete_of_success hA T hs h
    have hh := (replay_pending_spec A T hs s.peels h).1
    have he : (A.explore T s.peels).holes = [] := by
      simpa using hh.symm
    simp [fitsState, FitsForest, he]


/-- The probability of a prescribed finite map genealogy is the product of its
marked transition weights. -/
theorem fits_probability (A : PeelingAlgorithm) (hA : A.IsLayers) {s : PeelTree}
    (hs : s.Positive) (p : ℕ) (hp : 1 ≤ p) (hsp : s.size = p) :
    boltzmann p {T | s.Fits A T (0, T.boundary)} = s.weight := by
  have he : {T | s.Fits A T (0, T.boundary)} = {T | replay A T s s.peels = some []} := by
    ext T
    exact fits_iff_replay_complete A hA T hs
  rw [he]
  exact replay_complete_probability A hA hs p hp hsp


end Lemma17Node
end PlanarMapsGrowthFragmentations
