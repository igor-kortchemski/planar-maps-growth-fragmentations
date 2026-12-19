/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.AbsoluteClockBirth
public import PlanarMapsGrowthFragmentations.Proofs.Proposition3FiniteTransport
public import PlanarMapsGrowthFragmentations.Proofs.Lemma13Trace

/-!
# Transport of twigs and observations at a fixed height under rooted isomorphisms
-/

@[expose] public section

open scoped Classical ENNReal
open Set MeasureTheory

namespace PlanarMapsGrowthFragmentations.Corollary19Node

open Counting MapIso WithHoles PeelingD2 Proposition3Finite Twigs

variable {T U : Triangulation} (A : PeelingAlgorithm) (e : MapIso T.toRootedMap U.toRootedMap)

/-- Transport a recorded cycle along a rooted isomorphism, preserving its discovery time. -/
def transportCycle (x : ℕ × List T.Dart) : ℕ × List U.Dart := (x.1, x.2.map e.darts)

private theorem next_map (m : ℕ) :
    A.next U (A.explore U m) = (A.next T (A.explore T m)).map e.darts := by
  simpa only [across_darts] using A.next_eq T U _ _ _ (explore_reachable A T m)
    (explore_reachable A U m) (explore_iso A e m)

private theorem peel_exists_iff (c : List T.Dart) (m : ℕ) :
    (∃ d ∈ c.map e.darts, A.next U (A.explore U m) = some d) ↔
      (∃ d ∈ c, A.next T (A.explore T m) = some d) := by
  rw [next_map A e]
  constructor
  · rintro ⟨d, hd, hn⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd
    exact ⟨a, ha, Option.map_eq_some_iff.mp hn |>.elim
      fun b ⟨hb, he⟩ => e.darts.injective he ▸ hb⟩
  · rintro ⟨d, hd, hn⟩
    exact ⟨e.darts d, List.mem_map_of_mem hd, by simp [hn]⟩

private theorem children_map (x : ℕ × List T.Dart) :
    A.children U (transportCycle e x) = (A.children T x).map (transportCycle e) := by
  unfold PeelingAlgorithm.children
  have he (m : ℕ) :
      ((transportCycle e x).1 ≤ m ∧
        ∃ d ∈ (transportCycle e x).2, A.next U (A.explore U m) = some d) ↔
      (x.1 ≤ m ∧ ∃ d ∈ x.2, A.next T (A.explore T m) = some d) :=
    and_congr_right (fun _ => peel_exists_iff A e x.2 m)
  by_cases h : ∃ m, x.1 ≤ m ∧ ∃ d ∈ x.2, A.next T (A.explore T m) = some d
  · have h' := (exists_congr he).mpr h
    rw [dite_eq_left h, dite_eq_left h']
    have hm : Nat.find h' = Nat.find h := by
      exact le_antisymm (Nat.find_min' h' ((he _).mpr (Nat.find_spec h)))
        (Nat.find_min' h ((he _).mp (Nat.find_spec h')))
    let d := (Nat.find_spec h).2.choose
    let d' := (Nat.find_spec h').2.choose
    have hn := (Nat.find_spec h).2.choose_spec.2
    have hn' : A.next U (A.explore U (Nat.find h')) = some d' :=
      (Nat.find_spec h').2.choose_spec.2
    rw [next_map A e, hm, hn, Option.map_some] at hn'
    have hdd : e.darts d = d' := Option.some.inj hn'
    change ((peelHole d' (after d' (x.2.map e.darts))).mergeSort _).map
      (fun c => (Nat.find h' + 1, c)) = _
    rw [hm, ← hdd, ← map_after e, ← RootStep.map_peelHole e, ← List.map_mergeSort
      (r := fun (c c' : List T.Dart) => decide (c'.length ≤ c.length))]
    · simp [transportCycle, List.map_map, Function.comp_def, d]
    · simp
  · rw [dite_eq_right h, dite_eq_right ((exists_congr he).not.mpr h)]
    rfl

private theorem twigFrom_map (x : ℕ × List T.Dart) (k : ℕ) :
    A.twigFrom U (transportCycle e x) k = (A.twigFrom T x k).map (transportCycle e) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [PeelingAlgorithm.twigFrom, PeelingAlgorithm.twigFrom, ih]
    cases A.twigFrom T x k with
    | none => rfl
    | some y => simp [children_map A e]

private theorem daughterAt_map (x : ℕ × List T.Dart) (k : ℕ) :
    A.daughterAt U (transportCycle e x) k = (A.daughterAt T x k).map (transportCycle e) := by
  unfold PeelingAlgorithm.daughterAt
  rw [twigFrom_map A e]
  cases A.twigFrom T x k with
  | none => rfl
  | some y => simp [children_map A e]

private theorem daughters_map (x : ℕ × List T.Dart) :
    A.daughters U (transportCycle e x) = (A.daughters T x).map (transportCycle e) := by
  unfold PeelingAlgorithm.daughters
  simp only [twigFrom_map A e, Option.map_eq_none_iff, daughterAt_map A e]
  rw [← List.map_filterMap]
  rw [← List.map_mergeSort (f := transportCycle e)]
  simp [transportCycle]

/-- Rooted isomorphisms preserve the ranked daughter labels. -/
theorem twigStart_map (u : Ulam) :
    A.twigStart U u = (A.twigStart T u).map (transportCycle e) := by
  induction u with
  | nil => simp [PeelingAlgorithm.twigStart, transportCycle, RootStep.map_boundary]
  | cons j u ih =>
    rw [PeelingAlgorithm.twigStart, PeelingAlgorithm.twigStart, ih]
    cases A.twigStart T u with
    | none => rfl
    | some y => simp [daughters_map A e]

private theorem twig_map (u : Ulam) (k : ℕ) :
    twig A U u k = (twig A T u k).map (transportCycle e) := by
  unfold twig
  rw [twigStart_map A e]
  cases A.twigStart T u with
  | none => rfl
  | some y => exact twigFrom_map A e y k

include e in
/-- The cycle perimeter is preserved by rooted isomorphisms at every twig index. -/
theorem cycle_length_map (u : Ulam) (k : ℕ) :
    (A.cycle U u k).length = (A.cycle T u k).length := by
  cases h : twig A T u k with
  | none =>
    rw [cycle_of_twig_none h, cycle_of_twig_none (by rw [twig_map A e, h]; rfl)]
    rfl
  | some x =>
    rw [cycle_of_twig h, cycle_of_twig (by rw [twig_map A e, h]; rfl)]
    simp [transportCycle]

include e in
/-- The minimum of each cycle, including the value at the cemetery state, is invariant. -/
theorem minOn_cycle_map (hA : A.IsLayers) (u : Ulam) (k : ℕ) :
    minOn U.toRootedMap (A.cycle U u k) = minOn T.toRootedMap (A.cycle T u k) := by
  cases h : twig A T u k with
  | none =>
    rw [cycle_of_twig_none h, cycle_of_twig_none (by rw [twig_map A e, h]; rfl)]
    simp
  | some x =>
    rw [cycle_of_twig h, cycle_of_twig (by rw [twig_map A e, h]; rfl)]
    have hw := Lemma13Geometry.heights_map_across hA (explore_iso A e x.1) (twig_recorded h)
    rw [across_darts] at hw
    apply le_antisymm <;> apply le_minOn_iff.mpr
    · intro d hd
      have hh : T.height (T.origin d) ∈ Lemma13Geometry.heights (x.2.map e.darts) := by
        rw [hw]
        exact List.mem_map_of_mem hd
      obtain ⟨a, ha, he⟩ := List.mem_map.mp hh
      exact he ▸ minOn_le ha
    · intro d hd
      have hh : U.height (U.origin d) ∈ Lemma13Geometry.heights x.2 := by
        rw [← hw]
        exact List.mem_map_of_mem hd
      obtain ⟨a, ha, he⟩ := List.mem_map.mp hh
      exact he ▸ minOn_le ha

private theorem alive_map (x : ℕ × List T.Dart) (n : ℕ) :
    AliveAt A (transportCycle e x) n ↔ AliveAt A x n := by
  simp only [AliveAt, PeeledAt, transportCycle]
  exact and_congr_right fun _ => forall_congr' fun m =>
    imp_congr_right fun _ => (and_congr_right (fun _ => peel_exists_iff A e x.2 m)).not

private theorem cycleAt_map (u : Ulam) (n : ℕ) :
    cycleAt A U u n = (cycleAt A T u n).map e.darts := by
  by_cases h : ∃ k x, twig A T u k = some x ∧ AliveAt A x n
  · obtain ⟨k, x, hx, ha⟩ := h
    rw [cycleAt_of_alive hx ha, cycleAt_of_alive
      (by rw [twig_map A e, hx]; rfl) ((alive_map A e x n).mpr ha)]
    rfl
  · have hT : cycleAt A T u n = [] := by
      by_contra ht
      obtain ⟨k, y, hy, ha, _⟩ := cycleAt_spec ht
      exact h ⟨k, y, hy, ha⟩
    rw [hT, List.map_nil]
    by_contra hU
    obtain ⟨k, y, hy, ha, _⟩ := cycleAt_spec hU
    rw [twig_map A e, Option.map_eq_some_iff] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact h ⟨k, x, hx, (alive_map A e x n).mp ha⟩

include e in
private theorem theta_map (hA : A.IsLayers) (r : ℕ) : A.theta r U = A.theta r T := by
  unfold PeelingAlgorithm.theta
  congr 1
  funext n
  apply propext
  have hi := explore_iso A e n
  have hh := hi.holes
  rw [across_darts] at hh
  rw [hh]
  constructor
  · intro h c hc d hd
    have hw := Lemma13Geometry.heights_map_across hA hi hc
    rw [across_darts] at hw
    have hmem : T.height (T.origin d) ∈ Lemma13Geometry.heights (c.map e.darts) := by
      rw [hw]
      exact List.mem_map_of_mem hd
    obtain ⟨d', hd', he⟩ := List.mem_map.mp hmem
    rw [← he]
    exact h _ (List.mem_map_of_mem hc) _ hd'
  · intro h c hc d hd
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    have hw := Lemma13Geometry.heights_map_across hA hi hb
    rw [across_darts] at hw
    have hmem : U.height (U.origin d) ∈ Lemma13Geometry.heights b := by
      rw [← hw]
      exact List.mem_map_of_mem hd
    obtain ⟨d', hd', he⟩ := List.mem_map.mp hmem
    rw [← he]
    exact h _ hb _ hd'

include e in
/-- The absolute-height size is invariant under rooted isomorphism of finite triangulations. -/
theorem sizeAtHeight_eq_of_iso (hA : A.IsLayers) [Finite T.Dart] (u : Ulam) (r : ℕ) :
    A.sizeAtHeight U u r = A.sizeAtHeight T u r := by
  obtain ⟨n, hn, _⟩ := theta_spec reachableRegions hA T r
  have hm := (theta_map A e hA r).trans hn
  rw [sizeAtHeight_eq_length reachableRegions hA hm, sizeAtHeight_eq_length reachableRegions hA hn,
    cycleAt_map A e, List.length_map]

/-- Absolute-height size evaluations are almost everywhere measurable under the Boltzmann law. -/
theorem aemeasurable_sizeAtHeight (hA : A.IsLayers) (p : ℕ) (u : Ulam) (r : ℕ) :
    AEMeasurable (fun T => A.sizeAtHeight T u r) (boltzmann p) := by
  let f (T : Triangulation) := if Finite T.Dart ∧ T.perimeter = p then A.sizeAtHeight T u r else 0
  refine ⟨f, measurable_to_countable' (fun q => ?_), ?_⟩
  · let S := {T : Triangulation | Finite T.Dart ∧ A.sizeAtHeight T u r = q}
    have hm := measurable_finite_event p S (fun {V W} h hw => by
      obtain ⟨hf, hs⟩ := hw
      let _ := hf
      obtain ⟨e'⟩ := iso_mapIso h
      exact ⟨Finite.of_equiv _ e'.darts, (sizeAtHeight_eq_of_iso A e' hA u r).trans hs⟩)
    have hfin := BoltzmannProbability.measurableSet_finite_perimeter p
    have he : f ⁻¹' {q} =
        {T : Triangulation | Finite T.Dart ∧ T.perimeter = p ∧ T ∈ S} ∪
          (if q = 0 then {T : Triangulation | Finite T.Dart ∧ T.perimeter = p}ᶜ else ∅) := by
      ext T
      by_cases hT : Finite T.Dart ∧ T.perimeter = p
      · simp [f, S, hT]
      · have he : ¬ (Finite T.Dart ∧ T.perimeter = p ∧ T ∈ S) :=
          fun hh => hT ⟨hh.1, hh.2.1⟩
        simp only [Set.mem_preimage, f, ite_eq_right hT, Set.mem_singleton_iff, Set.mem_union,
          Set.mem_ofPred_eq, he, false_or]
        by_cases hq : q = 0
        · simp [hq, hT]
        · simp [hq, Ne.symm hq]
    rw [he]
    split <;> first | exact hm.union hfin.compl | exact hm.union MeasurableSet.empty
  · filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T h
    exact (ite_eq_left h).symm

end PlanarMapsGrowthFragmentations.Corollary19Node
