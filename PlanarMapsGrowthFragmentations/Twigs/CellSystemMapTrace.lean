/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Twigs.CellSystemReplay
public import PlanarMapsGrowthFragmentations.Twigs.Coverage

/-!
# Replay of a prescribed peel tree along the map exploration
-/

@[expose] public section

open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

open WithHoles PeelingD2 Proposition3Finite LocallyLargestChainNode Twigs

/-- Replace a pending tree by its children when the observed transition matches. -/
def replacePending (qs : List ℕ) : ℕ → List PeelTree → Option (List PeelTree)
  | _, [] => none
  | 0, s :: R => (s.replacement qs).map (· ++ R)
  | k + 1, s :: R => (replacePending qs k R).map (s :: ·)

theorem replacePending_append (qs : List ℕ) (L R : List PeelTree) (s : PeelTree) :
    replacePending qs L.length (L ++ s :: R) =
      (s.replacement qs).map (fun Q => L ++ Q ++ R) := by
  induction L with
  | nil => simp [replacePending]
  | cons t L ih =>
    simp only [List.length_cons, List.cons_append, replacePending, ih,
      Option.map_map, Function.comp_def]

/-- At a peel, record the position of the selected hole and the replacement perimeters. -/
noncomputable def peelObservation (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ) :
    Option (ℕ × List ℕ) :=
  (A.next T (A.explore T n)).map fun d =>
    let H := (A.explore T n).holes
    let i := H.findIdx (fun c => decide (d ∈ c))
    (i, replacementBlock i (H.length - (i + 1))
      ((A.explore T (n + 1)).holes.map List.length))

private theorem findIdx_hole_eq {A : PeelingAlgorithm} {T : Triangulation} {n : ℕ}
    {L R : List (List T.Dart)} {c : List T.Dart} {d : T.Dart}
    (hh : (A.explore T n).holes = L ++ c :: R) (hd : d ∈ c) :
    ((A.explore T n).holes.findIdx fun l => decide (d ∈ l)) = L.length := by
  have hp := pairwise_holes reachableRegions A T n
  rw [hh, List.pairwise_append] at hp
  have hm (l : List T.Dart) (hl : l ∈ L) : decide (d ∈ l) = false := by
    exact decide_eq_false (fun h => List.disjoint_left.mp (hp.2.2 _ hl _ (by simp)) h hd)
  rw [hh, List.findIdx_append, List.findIdx_eq_length_of_false hm]
  simp [List.findIdx_cons, hd]

/-- The selected position and replacement perimeters computed from a decomposition of the
hole list. -/
theorem peelObservation_eq {A : PeelingAlgorithm} {T : Triangulation} {n : ℕ}
    {L R : List (List T.Dart)} {c : List T.Dart} {d : T.Dart}
    (hh : (A.explore T n).holes = L ++ c :: R) (hd : d ∈ c)
    (hn : A.next T (A.explore T n) = some d) :
    peelObservation A T n = some (L.length,
      replacementBlock L.length R.length ((A.explore T (n + 1)).holes.map List.length)) := by
  have hlen : (A.explore T n).holes.length - (L.length + 1) = R.length := by
    rw [hh, List.length_append, List.length_cons]
    omega
  simp only [peelObservation, hn, Option.map_some, findIdx_hole_eq hh hd, hlen]

/-- Replay the marked tree up to a global peeling step. Failure is absorbing. -/
noncomputable def replay (A : PeelingAlgorithm) (T : Triangulation) (s : PeelTree) :
    ℕ → Option (List PeelTree)
  | 0 => if s.size = T.perimeter then some [s] else none
  | n + 1 =>
    (replay A T s n).bind fun pending =>
      match peelObservation A T n with
      | none => some pending
      | some (i, qs) => replacePending qs i pending

/-- The observation is unchanged under an isomorphism of the history through the peel. -/
theorem peelObservation_iso (A : PeelingAlgorithm) {T U : Triangulation} {n : ℕ}
    {f : T.Dart → U.Dart} (h : IsIso f (A.explore T (n + 1)) (A.explore U (n + 1))) :
    peelObservation A T n = peelObservation A U n := by
  have hi := explore_isIso_of_le reachableRegions A (Nat.le_succ n) h
  have hnext := A.next_eq T U _ _ _ (explore_reachable A T n) (explore_reachable A U n) hi
  cases hd : A.next T (A.explore T n) with
  | none => simp [peelObservation, hnext, hd]
  | some d =>
    obtain ⟨c, hc, hdc⟩ := A.mem_hole T _ _ hd
    obtain ⟨L, R, hh⟩ := List.append_of_mem hc
    have hh' : (A.explore U n).holes =
        L.map (List.map (across f)) ++ c.map (across f) :: R.map (List.map (across f)) := by
      rw [hi.holes, hh, List.map_append, List.map_cons]
    rw [peelObservation_eq hh hdc hd,
      peelObservation_eq hh' (List.mem_map_of_mem hdc) (by simp [hnext, hd]),
      h.holes]
    simp [List.map_map, Function.comp_def]

/-- Replay through time `n` is determined by the explored history at time `n`. -/
theorem replay_iso (A : PeelingAlgorithm) (s : PeelTree) {T U : Triangulation} {n : ℕ}
    {f : T.Dart → U.Dart} (h : IsIso f (A.explore T n) (A.explore U n)) :
    replay A T s n = replay A U s n := by
  induction n with
  | zero =>
    have hh := h.holes
    simp only [PeelingAlgorithm.explore, start, List.map_cons, List.map_nil,
      List.cons.injEq, and_true] at hh
    have hp : T.perimeter = U.perimeter := by rw [← length_boundary, ← length_boundary, hh,
      List.length_map]
    simp [replay, hp]
  | succ n ih =>
    rw [replay, replay, ih (explore_isIso_of_le reachableRegions A (Nat.le_succ n) h),
      peelObservation_iso A h]

end Lemma17Node
end PlanarMapsGrowthFragmentations
