/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Counting.RootStepTransport
public import PlanarMapsGrowthFragmentations.Layers.TwigClock

/-!
# Transport of relative twig observables under rooted map isomorphisms
-/

@[expose] public section

open Set
open scoped Classical ENNReal

namespace PlanarMapsGrowthFragmentations.Corollary18Node

open Counting WithHoles Twigs PeelingD2

variable {T U : Triangulation} (e : MapIso T.toRootedMap U.toRootedMap)

private theorem across_darts : across e.darts = (e.darts : T.Dart → U.Dart) := by
  funext d
  simp [across, e.edge, U.edge_edge]

private theorem map_after (d : T.Dart) (c : List T.Dart) :
    (after d c).map e.darts = after (e.darts d) (c.map e.darts) := by
  have hidx : (c.map e.darts).idxOf (e.darts d) = c.idxOf d := by
    induction c with
    | nil => rfl
    | cons a c ih =>
      by_cases h : a = d
      · simp [h]
      · simp [List.idxOf_cons_ne, h, e.darts.injective.ne h, ih]
  unfold after
  rw [hidx, List.map_tail, List.map_rotate]

private theorem map_newCycles (d : T.Dart) (c : List T.Dart) :
    (newCycles d c).map (List.map e.darts) = newCycles (e.darts d) (c.map e.darts) := by
  unfold newCycles
  rw [List.map_mergeSort, RootStep.map_peelHole, map_after]
  intro a _ b _
  simp

private theorem iso_of_map {H : WithHoles T.toRootedMap} {K : WithHoles U.toRootedMap}
    (hs : ∀ d, d ∈ H.sides ↔ e.darts d ∈ K.sides)
    (hh : K.holes = H.holes.map (List.map e.darts)) :
    IsIso e.darts H K := by
  refine ⟨⟨fun d hd => (hs d).mp hd, e.darts.injective.injOn, ?_⟩,
    ?_, fun d _ => e.face d, fun d _ _ => e.edge d, ?_⟩
  · intro d hd
    obtain ⟨x, rfl⟩ := e.darts.surjective d
    exact ⟨x, (hs x).mpr hd, rfl⟩
  · rw [e.edge, e.root]
  · simpa only [across_darts] using hh

private theorem explore_map (A : PeelingAlgorithm) (n : ℕ) :
    (∀ d, d ∈ (A.explore T n).sides ↔ e.darts d ∈ (A.explore U n).sides) ∧
      (A.explore U n).holes = (A.explore T n).holes.map (List.map e.darts) := by
  induction n with
  | zero =>
    exact ⟨fun d => e.external_iff d, by simp [PeelingAlgorithm.explore, start,
      RootStep.map_boundary]⟩
  | succ n ih =>
    obtain ⟨hs, hh⟩ := ih
    have hnext := A.next_eq T U _ _ _ (explore_reachable A T n) (explore_reachable A U n)
      (iso_of_map e hs hh)
    cases ht : A.next T (A.explore T n) with
    | none =>
      have hu : A.next U (A.explore U n) = none := by simpa [ht] using hnext
      simpa only [PeelingAlgorithm.explore, ht, hu] using And.intro hs hh
    | some d =>
      have hu : A.next U (A.explore U n) = some (e.darts d) := by
        simpa [ht, across_darts] using hnext
      simp only [PeelingAlgorithm.explore, ht, hu]
      constructor
      · intro x
        change T.leftFace x ∈ insert (T.leftFace d) (A.explore T n).faces ↔
          U.leftFace (e.darts x) ∈ insert (U.leftFace (e.darts d)) (A.explore U n).faces
        simp only [mem_insert_iff, ← e.faces_leftFace, e.faces.apply_eq_iff_eq]
        exact or_congr Iff.rfl (hs x)
      · obtain ⟨c, hc, hd⟩ := A.mem_hole T _ _ ht
        obtain ⟨L, R, hLR⟩ := List.append_of_mem hc
        obtain ⟨S, hS⟩ := reachableRegions T _ (explore_reachable A T n)
        obtain ⟨S', hS'⟩ := reachableRegions U _ (explore_reachable A U n)
        have hLR' := hh
        rw [hLR, List.map_append, List.map_cons] at hLR'
        rw [peel_holes_append hS hLR hd,
          peel_holes_append hS' hLR' (List.mem_map_of_mem hd)]
        simp only [List.map_append, RootStep.map_peelHole, map_after]

private theorem next_map (A : PeelingAlgorithm) (n : ℕ) :
    A.next U (A.explore U n) = (A.next T (A.explore T n)).map e.darts := by
  obtain ⟨hs, hh⟩ := explore_map e A n
  have h := A.next_eq T U _ _ _ (explore_reachable A T n) (explore_reachable A U n)
    (iso_of_map e hs hh)
  simpa only [across_darts] using h

private def mapCycle : ℕ × List T.Dart → ℕ × List U.Dart :=
  Prod.map id (List.map e.darts)

private theorem children_map (A : PeelingAlgorithm) (x : ℕ × List T.Dart) :
    A.children U (mapCycle e x) = (A.children T x).map (mapCycle e) := by
  have h (m : ℕ) : PeeledAt A (mapCycle e x) m ↔ PeeledAt A x m := by
    unfold PeeledAt
    rw [next_map e A m]
    simp only [mapCycle, Prod.map_fst, Prod.map_snd, id_eq, List.mem_map]
    constructor
    · rintro ⟨hx, d, ⟨a, ha, rfl⟩, hd⟩
      cases ht : A.next T (A.explore T m) with
      | none => simp [ht] at hd
      | some b =>
        exact ⟨hx, a, ha, congrArg some (e.darts.injective (by simpa [ht] using hd))⟩
    · rintro ⟨hx, a, ha, hd⟩
      exact ⟨hx, e.darts a, ⟨a, ha, rfl⟩, by simp [hd]⟩
  rcases children_cases A x with ⟨n, d, hd, hn, hnext, hc⟩ | ⟨hn, hc⟩
  · have hn' : AliveAt A (mapCycle e x) n :=
      ⟨hn.1, fun m hm hpeel => hn.2 m hm ((h m).mp hpeel)⟩
    have hnext' : A.next U (A.explore U n) = some (e.darts d) := by
      rw [next_map e A n, hnext, Option.map_some]
    have hd' : e.darts d ∈ (mapCycle e x).2 := List.mem_map_of_mem hd
    rw [children_of_peel hn' hd' hnext', hc]
    simp only [mapCycle, ← map_newCycles, List.map_map, Function.comp_def,
      Prod.map, id_eq]
  · rw [children_of_never (fun m hm => hn m ((h m).mp hm)), hc]
    rfl

private theorem twigFrom_map (A : PeelingAlgorithm) (x : ℕ × List T.Dart) (k : ℕ) :
    A.twigFrom U (mapCycle e x) k = (A.twigFrom T x k).map (mapCycle e) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [PeelingAlgorithm.twigFrom, PeelingAlgorithm.twigFrom, ih]
    cases (A.twigFrom T x k) <;> simp [children_map]

private theorem daughters_map (A : PeelingAlgorithm) (x : ℕ × List T.Dart) :
    A.daughters U (mapCycle e x) = (A.daughters T x).map (mapCycle e) := by
  have hfirst : firstTime (fun k => A.twigFrom U (mapCycle e x) k = none) =
      firstTime (fun k => A.twigFrom T x k = none) := by
    congr 1
    funext k
    simp [twigFrom_map]
  have hD (k : ℕ) : A.daughterAt U (mapCycle e x) k =
      (A.daughterAt T x k).map (mapCycle e) := by
    unfold PeelingAlgorithm.daughterAt
    rw [twigFrom_map]
    cases (A.twigFrom T x k) <;> simp [children_map]
  unfold PeelingAlgorithm.daughters
  rw [hfirst, List.map_mergeSort]
  · congr 1
    rw [List.map_filterMap, funext hD]
  · intro a _ b _
    simp [mapCycle]

private theorem twigStart_map (A : PeelingAlgorithm) (u : Ulam) :
    A.twigStart U u = (A.twigStart T u).map (mapCycle e) := by
  induction u with
  | nil => simp [PeelingAlgorithm.twigStart, mapCycle, RootStep.map_boundary]
  | cons j u ih =>
    rw [PeelingAlgorithm.twigStart, PeelingAlgorithm.twigStart, ih]
    cases A.twigStart T u <;> simp [daughters_map]

/-- Every cycle of the ranked genealogy is transported by a rooted isomorphism. -/
theorem twig_cycle_map (A : PeelingAlgorithm) (u : Ulam) (k : ℕ) :
    A.cycle U u k = (A.cycle T u k).map e.darts := by
  unfold PeelingAlgorithm.cycle
  rw [twigStart_map e A u]
  cases A.twigStart T u with
  | none => rfl
  | some x =>
    simp only [Option.map_some, Option.bind_some, twigFrom_map e A x k]
    cases A.twigFrom T x k <;> simp [mapCycle]

private def graphIso : T.graph ≃g U.graph where
  toEquiv := e.vertices
  map_rel_iff' := by
    have h (a b : T.Vertex) :
        (∃ d, U.origin d = e.vertices a ∧ U.target d = e.vertices b) ↔
          (∃ d, T.origin d = a ∧ T.target d = b) := by
      symm
      apply e.darts.exists_congr
      intro d
      simp only [RootedMap.target, ← e.edge, ← e.vertices_origin, e.vertices.apply_eq_iff_eq]
    intro a b
    simp only [RootedMap.graph, SimpleGraph.fromRel_adj, h, ne_eq, e.vertices.apply_eq_iff_eq]

private theorem dist_map (x y : T.Vertex) :
    U.graph.dist (e.vertices x) (e.vertices y) = T.graph.dist x y := by
  let g := graphIso e
  change U.graph.dist (g x) (g y) = T.graph.dist x y
  obtain ⟨w, hw⟩ := (graph_reachable x y).exists_walk_length_eq_dist
  obtain ⟨v, hv⟩ := (graph_reachable (g x) (g y)).exists_walk_length_eq_dist
  apply le_antisymm
  · simpa [hw] using SimpleGraph.dist_le (w.map g.toHom)
  · simpa [hv] using SimpleGraph.dist_le (v.map g.symm.toHom)

private theorem cycleDist_map (q c : List T.Dart) :
    U.cycleDist (q.map e.darts) (c.map e.darts) = T.cycleDist q c := by
  apply le_antisymm
  · apply le_cycleDist_iff.mpr
    intro d hd f hf
    have h := le_cycleDist_iff.mp
      (le_refl (U.cycleDist (q.map e.darts) (c.map e.darts))) (e.darts d)
      (List.mem_map_of_mem hd) (e.darts f) (List.mem_map_of_mem hf)
    rwa [← e.vertices_origin, ← e.vertices_origin, dist_map e] at h
  · apply le_cycleDist_iff.mpr
    intro d hd f hf
    obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
    obtain ⟨f', hf', rfl⟩ := List.mem_map.mp hf
    rw [← e.vertices_origin, ← e.vertices_origin, dist_map e]
    exact le_cycleDist_iff.mp le_rfl d' hd' f' hf'

include e

/-- Relative sizes of ranked twigs are invariant under rooted map isomorphism. -/
theorem relativeSize_map (A : PeelingAlgorithm) (u : Ulam) (r : ℕ) :
    A.relativeSize U u r = A.relativeSize T u r := by
  unfold PeelingAlgorithm.relativeSize
  rw [← length_firstCycle, ← length_firstCycle]
  let P (c : List T.Dart) := (r : ℕ∞) ≤ T.cycleDist c (A.cycle T u 0)
  let Q (c : List U.Dart) := (r : ℕ∞) ≤ U.cycleDist c (A.cycle U u 0)
  change (firstCycle A U u Q).length = (firstCycle A T u P).length
  have he (k : ℕ) : Q (A.cycle U u k) ↔ P (A.cycle T u k) := by
    dsimp only [P, Q]
    rw [twig_cycle_map e A u k, twig_cycle_map e A u 0, cycleDist_map]
  by_cases h : ∃ k, P (A.cycle T u k)
  · rw [firstCycle_eq (Nat.find_spec h) (fun _ hi => Nat.find_min h hi),
      firstCycle_eq ((he _).mpr (Nat.find_spec h))
        (fun i hi hq => Nat.find_min h hi ((he i).mp hq)),
      twig_cycle_map e A, List.length_map]
  · have hq : ¬ ∃ k, Q (A.cycle U u k) := fun ⟨k, hk⟩ => h ⟨k, (he k).mp hk⟩
    rw [firstCycle, dite_eq_right hq, firstCycle, dite_eq_right h]
    rfl

/-- Relative birth heights of ranked twigs are invariant under rooted map isomorphism. -/
theorem birthHeight_map (A : PeelingAlgorithm) (u : Ulam) :
    A.birthHeight U u = A.birthHeight T u := by
  cases u with
  | nil => rfl
  | cons j u =>
    simp only [PeelingAlgorithm.birthHeight, twig_cycle_map e A, cycleDist_map e]

end PlanarMapsGrowthFragmentations.Corollary18Node
