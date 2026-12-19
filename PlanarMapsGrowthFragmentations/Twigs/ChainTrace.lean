/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Twigs.ChainKernel

/-!
# The finite history of the root twig
-/

@[expose] public section

open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace LocallyLargestChainNode

open WithHoles PeelingD2 Proposition3Finite Twigs

/-- The active recorded cycle of the root twig and its marks seen so far.
Once the twig dies, each subsequent step records one cemetery transition. -/
noncomputable def trace (A : PeelingAlgorithm) (T : Triangulation) :
    ℕ → Option (ℕ × List T.Dart) × List (ℕ × ℕ)
  | 0 => (some (0, T.boundary), [])
  | n + 1 =>
    let (active, word) := trace A T n
    match active with
    | none => (none, word ++ [(0, 0)])
    | some x =>
      match A.next T (A.explore T n) with
      | none => (active, word)
      | some d => if d ∈ x.2 then
          (((newCycles d x.2)[0]?).map (fun c => (n + 1, c)),
            word ++ [mark ((peelHole d (after d x.2)).map List.length)])
        else (active, word)

/-- Every active cycle of the finite trace is a hole of the current exploration. -/
theorem trace_active_mem (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ)
    {x : ℕ × List T.Dart} (hx : (trace A T n).1 = some x) :
    x.2 ∈ (A.explore T n).holes := by
  induction n generalizing x with
  | zero =>
    have he : (0, T.boundary) = x := Option.some.inj hx
    rw [← he]
    simp [PeelingAlgorithm.explore, start]
  | succ n ih =>
    cases ht : trace A T n with
    | mk a w =>
      cases a with
      | none => simp [trace, ht] at hx
      | some s =>
        have hs := ih (x := s) (by rw [ht])
        cases hn : A.next T (A.explore T n) with
        | none =>
          simp only [trace, ht, hn, Option.some.injEq] at hx
          rw [← hx, explore_succ_none hn]
          exact hs
        | some d =>
          rw [explore_succ_some hn]
          by_cases hd : d ∈ s.2
          · simp only [trace, ht, hn, ite_eq_left hd, Option.map_eq_some_iff] at hx
            obtain ⟨c, hc, rfl⟩ := hx
            exact mem_holes_peel_of_mem hs hd (mem_newCycles.mp (List.mem_of_getElem? hc))
          · simp only [trace, ht, hn, ite_eq_right hd, Option.some.injEq] at hx
            exact hx ▸ mem_holes_peel_of_notMem hs hd

/-- The ordered replacement list is determined by the old and new hole lists. -/
theorem replacement_cycles_eq (A : PeelingAlgorithm)
    {T U : Triangulation} {n : ℕ} {f : T.Dart → U.Dart}
    (hi : IsIso f (A.explore T n) (A.explore U n))
    (hj : IsIso f (A.explore T (n + 1)) (A.explore U (n + 1)))
    {c : List T.Dart} (hc : c ∈ (A.explore T n).holes)
    {d : T.Dart} (hn : A.next T (A.explore T n) = some d) (hd : d ∈ c) :
    peelHole (across f d) (after (across f d) (c.map (across f))) =
      (peelHole d (after d c)).map (List.map (across f)) := by
  obtain ⟨L, R, hh⟩ := List.append_of_mem hc
  obtain ⟨S, hS⟩ := reachableRegions T _ (explore_reachable A T n)
  obtain ⟨S', hS'⟩ := reachableRegions U _ (explore_reachable A U n)
  have hn' : A.next U (A.explore U n) = some (across f d) := by
    rw [A.next_eq T U _ _ _ (explore_reachable A T n) (explore_reachable A U n) hi, hn]
    rfl
  have hh' : (A.explore U n).holes = L.map (List.map (across f)) ++
      c.map (across f) :: R.map (List.map (across f)) := by
    rw [hi.holes, hh, List.map_append, List.map_cons]
  have h := hj.holes
  rw [explore_succ_some hn, explore_succ_some hn',
    peel_holes_append hS hh hd, peel_holes_append hS' hh' (List.mem_map_of_mem hd),
    List.map_append, List.map_append] at h
  exact List.append_cancel_left (List.append_cancel_right h)

private theorem trace_iso_aux (A : PeelingAlgorithm) {T U : Triangulation}
    {n : ℕ} {f : T.Dart → U.Dart} (h : IsIso f (A.explore T n) (A.explore U n)) :
    trace A U n =
      ((trace A T n).1.map (fun x => (x.1, x.2.map (across f))), (trace A T n).2) := by
  induction n with
  | zero =>
    have hh := h.holes
    simp only [PeelingAlgorithm.explore, start, List.map_cons, List.map_nil,
      List.cons.injEq, and_true] at hh
    simp [trace, hh]
  | succ n ih =>
    have hi := explore_isIso_of_le reachableRegions A (Nat.le_succ n) h
    have hu := ih hi
    have hnext := A.next_eq T U _ _ _ (explore_reachable A T n) (explore_reachable A U n) hi
    cases ht : trace A T n with
    | mk a w =>
      cases a with
      | none => simp [trace, ht, hu]
      | some x =>
        have hc := trace_active_mem A T n (x := x) (by rw [ht])
        cases hn : A.next T (A.explore T n) with
        | none => simp [trace, ht, hu, hnext, hn]
        | some d =>
          have hd' : across f d ∈ x.2.map (across f) ↔ d ∈ x.2 := by
            refine ⟨?_, List.mem_map_of_mem⟩
            intro hm
            obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
            obtain ⟨c, hc', hd⟩ := A.mem_hole T _ _ hn
            have he' := (valid_of_reachable (explore_reachable A T n)).right_side x.2 hc e he
            have hd'' := (valid_of_reachable (explore_reachable A T n)).right_side c hc' d hd
            have hed : T.edge e = T.edge d :=
              hi.bijOn.injOn he' hd'' (U.edge.injective heq)
            exact T.edge.injective hed ▸ he
          by_cases hd : d ∈ x.2
          · have hs := replacement_cycles_eq A hi h hc hn hd
            have hm : newCycles (across f d) (x.2.map (across f)) =
                (newCycles d x.2).map (List.map (across f)) := by
              unfold newCycles
              rw [hs]
              symm
              exact List.map_mergeSort
                (r := fun a b : List T.Dart => decide (b.length ≤ a.length))
                (s := fun a b : List U.Dart => decide (b.length ≤ a.length))
                (fun a _ b _ => by simp)
            simp [trace, ht, hu, hnext, hn, hd'.2 hd, hd, hs, hm,
              List.map_map, Function.comp_def, Option.map_map]
          · simp [trace, ht, hu, hnext, hn, hd, mt hd'.1 hd]

/-- The trace's marks and active perimeter are determined by the current history. -/
theorem trace_iso (A : PeelingAlgorithm) {T U : Triangulation} {n : ℕ}
    {f : T.Dart → U.Dart} (h : IsIso f (A.explore T n) (A.explore U n)) :
    trace A U n =
      ((trace A T n).1.map (fun x => (x.1, x.2.map (across f))), (trace A T n).2) :=
  trace_iso_aux A h

end LocallyLargestChainNode
end PlanarMapsGrowthFragmentations
