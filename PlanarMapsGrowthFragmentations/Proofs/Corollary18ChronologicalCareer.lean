/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.TwigClockChronologyTrace
public import PlanarMapsGrowthFragmentations.Proofs.Corollary18ChronologicalRanks

/-!
# Chronological indices in a twig career

A mother's tag counts the qualifying daughters of her career already born at the current
peeling age. This identifies the birth tag with the ordinal in the chronological daughter list.
-/

@[expose] public section

open scoped Classical

namespace PlanarMapsGrowthFragmentations.Corollary18Node

open WithHoles PeelingD2 Twigs LocallyLargestChainNode Proposition3Finite

/-- At any cycle of a tagged twig the daughter's ordinal is the initial counter plus
the number of qualifying daughters already born along this career. -/
theorem chronologicalTaggedCycle_twigFrom_count {A : PeelingAlgorithm} (hA : A.IsLayers)
    {cutoff : ℝ} {T : Triangulation} {x y : ℕ × List T.Dart} {i : ℕ} {t : ChronologicalTag}
    (hx : (x.2, some t) ∈ chronologicalTaggedCycles A cutoff T x.1)
    (hy : A.twigFrom T x i = some y) :
    ∃ s, (y.2, some s) ∈ chronologicalTaggedCycles A cutoff T y.1 ∧ s.word = t.word ∧
      s.age = t.age + i ∧
      s.daughters = t.daughters + (chronologicalDaughtersBefore A cutoff x i).length := by
  induction i generalizing y with
  | zero =>
    have hxy : x = y := Option.some.inj hy
    exact ⟨t, hxy ▸ hx, rfl, by simp, by simp [chronologicalDaughtersBefore]⟩
  | succ i ih =>
    obtain ⟨z, hz, hchild⟩ := twigFrom_succ_eq_some hy
    obtain ⟨s, hs, hword, hage, hcount⟩ := ih hz
    have hr : Recorded A z := (List.of_mem_zip hs).1
    rcases children_cases A z with ⟨n, d, hd, halive, hn, hcs⟩ | ⟨hnever, -⟩
    · have htag := chronologicalTaggedCycle_of_alive hs halive
      rw [hcs, List.getElem?_map] at hchild
      cases hq : (newCycles d z.2)[0]? with
      | none => simp [hq] at hchild
      | some q =>
        have hy' : (n + 1, q) = y := by simpa [hq] using hchild
        subst y
        obtain ⟨s', hq', hw', ha', hc'⟩ :=
          (chronologicalTaggedCycle_children htag hd hn).1 q hq
        refine ⟨s', hq', hw'.trans hword, by omega, ?_⟩
        rw [hc', hcount, chronologicalDaughtersBefore_succ, List.length_append, Nat.add_assoc]
        congr 1
        simp only [PeelingAlgorithm.daughterAt, hz, Option.bind_some, hcs, List.getElem?_map]
        cases he : (newCycles d z.2)[1]? with
        | none => simp
        | some r =>
          simp only [Option.map_some, Option.some.injEq, exists_eq_left', Option.filter_some]
          split <;> simp_all
    · obtain ⟨n, hn⟩ := peeled_of_isLayers reachableRegions hA hr
      exact (hnever n hn).elim

/-- At the birth of a qualifying daughter the tag uses the mother's current count.
The tag starts with zero age and zero daughters. -/
theorem chronologicalTaggedCycle_daughterAt {A : PeelingAlgorithm} (hA : A.IsLayers)
    {cutoff : ℝ} {T : Triangulation} {x y : ℕ × List T.Dart} {i : ℕ} {t : ChronologicalTag}
    (hx : (x.2, some t) ∈ chronologicalTaggedCycles A cutoff T x.1)
    (hy : A.daughterAt T x i = some y) (hlarge : cutoff ≤ (y.2.length : ℝ)) :
    (y.2, some ⟨(t.daughters + (chronologicalDaughtersBefore A cutoff x i).length) :: t.word,
        0, 0⟩) ∈ chronologicalTaggedCycles A cutoff T y.1 := by
  obtain ⟨z, hz, hchild⟩ := Option.bind_eq_some_iff.mp hy
  obtain ⟨s, hs, hword, -, hcount⟩ := chronologicalTaggedCycle_twigFrom_count hA hx hz
  rcases children_cases A z with ⟨n, d, hd, halive, hn, hcs⟩ | ⟨-, hcs⟩
  · have htag := chronologicalTaggedCycle_of_alive hs halive
    rw [hcs, List.getElem?_map] at hchild
    cases hq : (newCycles d z.2)[1]? with
    | none => simp [hq] at hchild
    | some q =>
      have hy' : (n + 1, q) = y := by simpa [hq] using hchild
      subst y
      simpa only [hcount, hword] using
        (chronologicalTaggedCycle_children htag hd hn).2 q hq hlarge
  · simp [hcs] at hchild

private theorem exists_index_chronologicalDaughtersBefore {A : PeelingAlgorithm}
    {T : Triangulation} {cutoff : ℝ} {x y : ℕ × List T.Dart} {i j : ℕ}
    (hy : (chronologicalDaughtersBefore A cutoff x i)[j]? = some y) :
    ∃ k < i, A.daughterAt T x k = some y ∧ cutoff ≤ (y.2.length : ℝ) ∧
      (chronologicalDaughtersBefore A cutoff x k).length = j := by
  induction i with
  | zero => simp [chronologicalDaughtersBefore] at hy
  | succ i ih =>
    rw [chronologicalDaughtersBefore_succ] at hy
    by_cases hj : j < (chronologicalDaughtersBefore A cutoff x i).length
    · rw [List.getElem?_append_left hj] at hy
      obtain ⟨k, hk, hky, hcut, hlen⟩ := ih hy
      exact ⟨k, hk.trans (Nat.lt_succ_self _), hky, hcut, hlen⟩
    · rw [List.getElem?_append_right (not_lt.mp hj)] at hy
      cases hd : A.daughterAt T x i with
      | none => simp [hd] at hy
      | some z =>
        by_cases hcut : cutoff ≤ (z.2.length : ℝ)
        · simp only [hd, Option.filter_some, decide_eq_true hcut,
            ite_true, Option.toList_some] at hy
          obtain ⟨hpos, href⟩ := List.getElem?_eq_some_iff.mp hy
          have hlen : (chronologicalDaughtersBefore A cutoff x i).length = j := by
            simp only [List.length_cons, List.length_nil] at hpos
            omega
          have hzy : z = y := by simpa [← hlen] using href
          exact ⟨i, Nat.lt_succ_self _, hd.trans (congrArg some hzy), hzy ▸ hcut, hlen⟩
        · simp [hd, Option.filter_some, hcut] at hy

/-- At every generation the chronological word computed from completed mother careers
is already attached to the daughter's cycle at birth. -/
theorem chronologicalTwigStart_tagged {A : PeelingAlgorithm} (hA : A.IsLayers)
    {cutoff : ℝ} {T : Triangulation} {w : List ℕ} {y : ℕ × List T.Dart}
    (hy : chronologicalTwigStart A T cutoff w = some y) :
    (y.2, some ⟨w, 0, 0⟩) ∈ chronologicalTaggedCycles A cutoff T y.1 := by
  induction w generalizing y with
  | nil =>
    have h : (0, T.boundary) = y := Option.some.inj hy
    subst y
    simp [chronologicalTaggedCycles, PeelingAlgorithm.explore, start, chronologicalTags]
  | cons j w ih =>
    obtain ⟨x, hx, hj⟩ := Option.bind_eq_some_iff.mp hy
    have hj' : (chronologicalDaughtersBefore A cutoff x
        ((firstTime fun k => A.twigFrom T x k = none).untopD 0))[j]? = some y := hj
    obtain ⟨i, hi, hiy, hcut, hlen⟩ := exists_index_chronologicalDaughtersBefore hj'
    simpa only [Nat.zero_add, hlen] using chronologicalTaggedCycle_daughterAt hA (ih hx) hiy hcut

/-- A qualifying daughter appears at its counted ordinal in the completed chronological
list, provided the mother's career ends. -/
theorem chronologicalDaughters_getElem_of_daughterAt {A : PeelingAlgorithm}
    {T : Triangulation} {cutoff : ℝ} {x y : ℕ × List T.Dart} {i : ℕ}
    (hEnd : ∃ k, A.twigFrom T x k = none)
    (hy : A.daughterAt T x i = some y) (hlarge : cutoff ≤ (y.2.length : ℝ)) :
    (chronologicalDaughters A cutoff x)[(chronologicalDaughtersBefore A cutoff x i).length]? =
      some y := by
  let k := (firstTime fun k => A.twigFrom T x k = none).untopD 0
  have he : A.twigFrom T x k = none := by
    obtain ⟨j, hj, hj', -⟩ := firstTime_spec hEnd
    have hk : k = j := by unfold k; rw [hj]; rfl
    rwa [hk]
  have hik : i < k := by
    by_contra! h
    have := twigFrom_none_of_le he h
    simp [PeelingAlgorithm.daughterAt, this] at hy
  have hprefix : ∃ R, chronologicalDaughtersBefore A cutoff x k =
      chronologicalDaughtersBefore A cutoff x (i + 1) ++ R := by
    induction k, (Nat.succ_le_of_lt hik) using Nat.le_induction with
    | base => exact ⟨[], by simp⟩
    | succ k hle ih =>
      obtain ⟨R, hR⟩ := ih
      rw [chronologicalDaughtersBefore_succ, hR, List.append_assoc]
      exact ⟨_, rfl⟩
  obtain ⟨R, hR⟩ := hprefix
  rw [chronologicalDaughtersBefore_succ, hy] at hR
  simp only [Option.filter_some, decide_eq_true hlarge, ite_true, Option.toList_some,
    List.append_assoc] at hR
  change (chronologicalDaughtersBefore A cutoff x k)[_]? = _
  rw [hR]
  simp

end PlanarMapsGrowthFragmentations.Corollary18Node
