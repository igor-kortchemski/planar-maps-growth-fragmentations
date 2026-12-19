/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Twigs.CellSystemMapTrace
public import PlanarMapsGrowthFragmentations.Proofs.MartingaleIntegrals

/-!
# Probability of replaying a prescribed tree of marked peels
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

open WithHoles PeelingD2 Proposition3Finite Twigs LocallyLargestChainNode MartingaleNode

/-- All recorded perimeters in the tree are positive. -/
def PeelTree.Positive : PeelTree → Prop
  | .close p => 0 < p
  | .grow p t => 0 < p ∧ t.Positive
  | .split p t d => 0 < p ∧ t.Positive ∧ d.Positive

theorem PeelTree.Positive.size_pos {s : PeelTree} (h : s.Positive) : 0 < s.size := by
  cases s <;> simp_all [PeelTree.size, PeelTree.Positive]

theorem PeelTree.positiveChildren_of_positive {s : PeelTree} (h : s.Positive) :
    s.positiveChildren := by
  cases s with
  | close _ => trivial
  | grow _ t => exact PeelTree.Positive.size_pos h.2
  | split _ t d => exact ⟨PeelTree.Positive.size_pos h.2.1, PeelTree.Positive.size_pos h.2.2⟩

/-- Number of peels prescribed by the tree. -/
def PeelTree.peels : PeelTree → ℕ
  | .close _ => 1
  | .grow _ t => t.peels + 1
  | .split _ t d => t.peels + d.peels + 1

theorem PeelTree.peels_pos (s : PeelTree) : 0 < s.peels := by
  cases s <;> simp [PeelTree.peels]

theorem replacement_spec {s : PeelTree} {qs : List ℕ} {R : List PeelTree}
    (hs : s.Positive) (h : s.replacement qs = some R) :
    R.map PeelTree.size = qs ∧ (∀ t ∈ R, t.Positive) ∧
      (R.map PeelTree.peels).sum + 1 = s.peels := by
  rcases qs with _ | ⟨q, _ | ⟨r, _ | ⟨z, zs⟩⟩⟩ <;> cases s
  all_goals simp only [PeelTree.replacement, Option.some.injEq, reduceCtorEq] at h
  · subst R
    simp [PeelTree.peels]
  · split at h
    · rename_i hq
      obtain rfl := Option.some.inj h
      simpa [PeelTree.Positive, PeelTree.peels, hq] using hs.2
    · contradiction
  · split at h
    · rename_i hqr
      obtain ⟨hq, hr⟩ := Prod.mk.inj hqr
      split at h
      · rename_i hle
        obtain rfl := Option.some.inj h
        rw [max_eq_left hle] at hq
        rw [min_eq_right hle] at hr
        simp [PeelTree.peels, ← hq, ← hr, hs.2.1, hs.2.2]
      · rename_i hnot
        have hle : q ≤ r := le_of_lt (Nat.lt_of_not_ge hnot)
        obtain rfl := Option.some.inj h
        rw [max_eq_right hle] at hq
        rw [min_eq_left hle] at hr
        simp [PeelTree.peels, ← hq, ← hr, hs.2.1, hs.2.2, Nat.add_comm]
    · contradiction

theorem pending_split {α : Type*} {L R : List (List α)} {c : List α} {P : List PeelTree}
    (h : P.map PeelTree.size = (L ++ c :: R).map List.length) :
    ∃ B s C, P = B ++ s :: C ∧ B.map PeelTree.size = L.map List.length ∧
      s.size = c.length ∧ C.map PeelTree.size = R.map List.length := by
  rw [List.map_append, List.map_eq_append_iff] at h
  obtain ⟨B, Q, rfl, hB, hQ⟩ := h
  obtain ⟨s, C, rfl, hs, hC⟩ := List.map_eq_cons_iff.mp hQ
  exact ⟨B, s, C, rfl, hB, hs, hC⟩

theorem peelData {A : PeelingAlgorithm} {T : Triangulation} {n : ℕ} {d : T.Dart}
    (hn : A.next T (A.explore T n) = some d) :
    ∃ L c R, (A.explore T n).holes = L ++ c :: R ∧ d ∈ c ∧
      (A.explore T (n + 1)).holes = L ++ peelHole d (after d c) ++ R := by
  obtain ⟨c, hc, hd⟩ := A.mem_hole T _ _ hn
  obtain ⟨L, R, hh⟩ := List.append_of_mem hc
  obtain ⟨_, hR⟩ := reachableRegions T _ (explore_reachable A T n)
  exact ⟨L, c, R, hh, hd, by rw [explore_succ_some hn, peel_holes_append hR hh hd]⟩

/-- A successful replay assigns a tree of the correct positive perimeters to the holes. -/
theorem replay_pending_spec (A : PeelingAlgorithm) (T : Triangulation) {s : PeelTree}
    (hs : s.Positive) (n : ℕ) {P : List PeelTree} (h : replay A T s n = some P) :
    P.map PeelTree.size = (A.explore T n).holes.map List.length ∧ ∀ t ∈ P, t.Positive := by
  induction n generalizing P with
  | zero =>
    unfold replay at h
    split at h
    · rename_i he
      obtain rfl := Option.some.inj h
      simp [PeelingAlgorithm.explore, start, length_boundary, he, hs]
    · contradiction
  | succ n ih =>
    cases hP : replay A T s n with
    | none => simp [replay, hP] at h
    | some Q =>
      obtain ⟨hsize, hpos⟩ := ih hP
      cases hn : A.next T (A.explore T n) with
      | none =>
        have he : Q = P := by simpa [replay, hP, peelObservation, hn] using h
        subst P
        exact ⟨by rwa [explore_succ_none hn], hpos⟩
      | some d =>
        obtain ⟨L, c, R, hh, hd, hh'⟩ := peelData hn
        rw [hh] at hsize
        obtain ⟨B, t, C, rfl, hB, -, hC⟩ := pending_split hsize
        have hlen : B.length = L.length := by simpa using congrArg List.length hB
        have hob := peelObservation_eq hh hd hn
        rw [hh', List.map_append, List.map_append] at hob
        have hb := replacementBlock_append (L.map List.length)
          ((peelHole d (after d c)).map List.length) (R.map List.length)
        simp only [List.length_map] at hb
        rw [hb] at hob
        simp only [replay, hP, Option.bind_some, hob, ← hlen, replacePending_append] at h
        obtain ⟨D, hD, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨hDs, hDp, -⟩ := replacement_spec (hpos t (by simp)) hD
        rw [hh']
        simp only [List.map_append, hB, hC, hDs, List.mem_append]
        exact ⟨True.intro, fun v hv =>
          hv.elim (fun h => h.elim (fun h => hpos v (by simp [h])) (hDp v))
            (fun h => hpos v (by simp [h]))⟩

end Lemma17Node
end PlanarMapsGrowthFragmentations
