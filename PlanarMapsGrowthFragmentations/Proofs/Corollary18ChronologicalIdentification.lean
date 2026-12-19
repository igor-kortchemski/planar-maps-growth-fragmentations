/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary18ChronologicalCareer
public import PlanarMapsGrowthFragmentations.Proofs.Corollary18ChronologicalCutoff

/-!
# Identification of the selected chronological career
-/

@[expose] public section

open scoped Classical

namespace PlanarMapsGrowthFragmentations.Corollary18Node

open WithHoles PeelingD2 Twigs LocallyLargestChainNode Proposition3Finite

variable {A : PeelingAlgorithm} {T : Triangulation} {cutoff : ℝ}

private def TaggedCareer (A : PeelingAlgorithm) (T : Triangulation) (cutoff : ℝ)
    (n : ℕ) (c : List T.Dart) (t : ChronologicalTag) : Prop :=
  ∃ x y, chronologicalTwigStart A T cutoff t.word = some x ∧
    A.twigFrom T x t.age = some y ∧
    y.2 = c ∧ AliveAt A y n ∧
    t.daughters = (chronologicalDaughtersBefore A cutoff x t.age).length

private theorem TaggedCareer.succ_of_noPeel {n : ℕ} {c : List T.Dart} {t : ChronologicalTag}
    (ht : TaggedCareer A T cutoff n c t)
    (hn : ∀ d ∈ c, A.next T (A.explore T n) ≠ some d) :
    TaggedCareer A T cutoff (n + 1) c t := by
  obtain ⟨x, y, hx, hy, rfl, ha, he⟩ := ht
  refine ⟨x, y, hx, hy, rfl, ⟨ha.1.trans (Nat.le_succ n), ?_⟩, he⟩
  intro l hl hp
  rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hlt | rfl
  · exact ha.2 l hlt hp
  · obtain ⟨-, d, hd, hn'⟩ := hp
    exact hn d hd hn'

private theorem taggedCareer_of_child {n : ℕ} {c q : List T.Dart} {d : T.Dart}
    {z : Option ChronologicalTag} {s : ChronologicalTag}
    (hA : A.IsLayers) (hn : A.next T (A.explore T n) = some d) (hd : d ∈ c)
    (hE : Ends A T)
    (hprev : ∀ t, z = some t → TaggedCareer A T cutoff n c t)
    (hq : (q, some s) ∈ (peelHole d (after d c)).zip
      (chronologicalReplacement cutoff z ((peelHole d (after d c)).map List.length))) :
    TaggedCareer A T cutoff (n + 1) q s := by
  have hp := chronologicalReplacement_perm_sorted cutoff z (peelHole_length_le_two hd)
  have hq' := hp.mem_iff.mp hq
  have he : newCycles d c = (peelHole d (after d c)).mergeSort
      (fun q r => decide (r.length ≤ q.length)) := rfl
  rw [← he] at hq'
  rcases newCycles_cases hd with ⟨h, -, -⟩ | ⟨a, h, -⟩ | ⟨a, b, h, -⟩
  · simp [h] at hq'
  · cases hzt : z with
    | none => simp [h, hzt] at hq'
    | some t =>
      simp only [h, hzt, Option.map_some, List.mem_singleton, Prod.mk.injEq,
        Option.some.injEq] at hq'
      obtain ⟨haq, rfl⟩ := hq'
      subst q
      obtain ⟨x, y, hx, hy, rfl, ha, hcount⟩ := hprev t hzt
      have hcs := children_of_peel ha hd hn
      rw [h] at hcs
      have hra : A.daughterAt T x t.age = none := by simp [PeelingAlgorithm.daughterAt, hy, hcs]
      refine ⟨x, (n + 1, a), hx, ?_, rfl, aliveAt_self _ _, ?_⟩
      · simp [advanceTag, twigFrom_succ_of hy, hcs]
      · simp [advanceTag, chronologicalDaughtersBefore_succ, hra, hcount]
  · cases hzt : z with
    | none => simp [h, hzt] at hq'
    | some t =>
      obtain ⟨x, y, hx, hy, rfl, ha, hcount⟩ := hprev t hzt
      have hcs := children_of_peel ha hd hn
      rw [h] at hcs
      have hrb : A.daughterAt T x t.age = some (n + 1, b) := by
        simp [PeelingAlgorithm.daughterAt, hy, hcs]
      by_cases hcut : cutoff ≤ (b.length : ℝ)
      · simp only [h, hzt, Option.map_some, Option.getD_some, splitChronologicalTag,
          ite_eq_left hcut, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
          Option.some.injEq] at hq'
        rcases hq' with ⟨haq, rfl⟩ | ⟨hbq, rfl⟩
        · subst q
          refine ⟨x, (n + 1, a), hx, ?_, rfl, aliveAt_self _ _, ?_⟩
          · simp [advanceTag, twigFrom_succ_of hy, hcs]
          · simp [advanceTag, chronologicalDaughtersBefore_succ, hrb, Option.filter_some,
              hcut, hcount]
        · subst q
          obtain ⟨N, hN⟩ := hE
          have hrx : Recorded A x := (List.of_mem_zip (chronologicalTwigStart_tagged hA hx)).1
          have hb := chronologicalDaughters_getElem_of_daughterAt
            ⟨N, twigFrom_eq_none hN hrx⟩ hrb hcut
          refine ⟨(n + 1, b), (n + 1, b), ?_, rfl, rfl, aliveAt_self _ _, ?_⟩
          · simp only [chronologicalTwigStart, hx, Option.bind_some, hcount, hb]
          · simp [chronologicalDaughtersBefore]
      · simp only [h, hzt, Option.map_some, Option.getD_some, splitChronologicalTag,
          ite_eq_right hcut, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
          Option.some.injEq,
          reduceCtorEq, and_false] at hq'
        obtain ⟨haq, rfl⟩ := hq'
        subst q
        refine ⟨x, (n + 1, a), hx, ?_, rfl, aliveAt_self _ _, ?_⟩
        · simp [advanceTag, twigFrom_succ_of hy, hcs]
        · simp [advanceTag, chronologicalDaughtersBefore_succ, hrb, Option.filter_some,
            hcut, hcount]

/-- Every live tag identifies the recorded cycle of the corresponding chronological twig.
This converse to the forward trace shows that a tag cannot select a different career at
an earlier exploration step. -/
theorem chronologicalTaggedCycle_identifies {n : ℕ} {c : List T.Dart} {t : ChronologicalTag}
    (hA : A.IsLayers) (hE : Ends A T) (ht : (c, some t) ∈ chronologicalTaggedCycles A cutoff T n) :
    ∃ x y, chronologicalTwigStart A T cutoff t.word = some x ∧
      A.twigFrom T x t.age = some y ∧ y.2 = c ∧ AliveAt A y n := by
  suffices hh : TaggedCareer A T cutoff n c t by
    obtain ⟨x, y, hx, hy, hc, ha, -⟩ := hh
    exact ⟨x, y, hx, hy, hc, ha⟩
  induction n generalizing c t with
  | zero =>
    simp [chronologicalTaggedCycles, PeelingAlgorithm.explore, start, chronologicalTags] at ht
    obtain ⟨rfl, rfl⟩ := ht
    exact ⟨(0, T.boundary), (0, T.boundary), rfl, rfl, rfl, aliveAt_self _ _,
      by simp [chronologicalDaughtersBefore]⟩
  | succ n ih =>
    cases hn : A.next T (A.explore T n) with
    | none =>
      have ht' : (c, some t) ∈ chronologicalTaggedCycles A cutoff T n := by
        simpa only [chronologicalTaggedCycles, explore_succ_none hn, chronologicalTags,
          Lemma17Node.peelObservation, hn, Option.map_none] using ht
      exact (ih ht').succ_of_noPeel (by simp [hn])
    | some d =>
      obtain ⟨q, hq, hd⟩ := A.mem_hole T _ _ hn
      obtain ⟨L, R, hh⟩ := List.append_of_mem hq
      obtain ⟨P, Q, z, -, -, hbefore, hafter⟩ :=
        chronologicalTaggedCycles_step (cutoff := cutoff) hh hd hn
      have hp := pairwise_holes reachableRegions A T n
      rw [hh, List.pairwise_append, List.pairwise_cons] at hp
      rw [hafter, List.mem_append, List.mem_append] at ht
      rcases ht with (hl | hc) | hr
      · have ht' : (c, some t) ∈ chronologicalTaggedCycles A cutoff T n := by
          rw [hbefore]
          exact List.mem_append_left _ hl
        have hdis := hp.2.2 c (List.of_mem_zip hl).1 q (by simp)
        exact (ih ht').succ_of_noPeel (fun e he hne => by
          obtain rfl := Option.some.inj (hne.symm.trans hn)
          exact List.disjoint_left.mp hdis he hd)
      · apply taggedCareer_of_child hA hn hd hE _ hc
        intro s hs
        apply ih
        rw [hbefore, hs]
        simp
      · have ht' : (c, some t) ∈ chronologicalTaggedCycles A cutoff T n := by
          rw [hbefore]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ hr)
        have hdis := hp.2.1.1 c (List.of_mem_zip hr).1
        exact (ih ht').succ_of_noPeel (fun e he hne => by
          obtain rfl := Option.some.inj (hne.symm.trans hn)
          exact List.disjoint_left.mp hdis hd he)

/-- A chronological peel event determines its specific recorded cycle and that cycle's
first peel. -/
theorem chronologicalPeelEvent_identifies {u : Ulam} {i n : ℕ}
    (hA : A.IsLayers) (hE : Ends A T)
    (ht : T ∈ chronologicalPeelEvent A cutoff u i n) :
    ∃ x y d, chronologicalTwigStart A T cutoff u = some x ∧ A.twigFrom T x i = some y ∧
      AliveAt A y n ∧ d ∈ y.2 ∧ A.next T (A.explore T n) = some d := by
  obtain ⟨t, htag, hword, hage⟩ := ht
  cases hn : A.next T (A.explore T n) with
  | none => simp [selectedChronologicalTag, selectedHoleIndex, hn] at htag
  | some d =>
    obtain ⟨c, hc, hd⟩ := A.mem_hole T _ _ hn
    obtain ⟨L, R, hh⟩ := List.append_of_mem hc
    obtain ⟨P, Q, z, -, hs, hbefore, -⟩ := chronologicalTaggedCycles_step (cutoff := cutoff)
      hh hd hn
    have hc' : (c, some t) ∈ chronologicalTaggedCycles A cutoff T n := by
      rw [hbefore, ← hs, htag]
      simp
    obtain ⟨x, y, hx, hy, rfl, ha⟩ := chronologicalTaggedCycle_identifies hA hE hc'
    exact ⟨x, y, d, hword ▸ hx, hage ▸ hy, ha, hd, rfl⟩

/-- Each career age of a chronological word is selected at most once in the full exploration. -/
theorem chronologicalPeelEvent_unique {u : Ulam} {i n m : ℕ}
    (hA : A.IsLayers) (hE : Ends A T)
    (hn : T ∈ chronologicalPeelEvent A cutoff u i n)
    (hm : T ∈ chronologicalPeelEvent A cutoff u i m) : n = m := by
  obtain ⟨x, y, d, hx, hy, hna, hnd, hnext⟩ := chronologicalPeelEvent_identifies hA hE hn
  obtain ⟨x', y', e, hx', hy', hma, hmd, hmnext⟩ := chronologicalPeelEvent_identifies hA hE hm
  obtain rfl : x = x' := Option.some.inj (hx.symm.trans hx')
  obtain rfl : y = y' := Option.some.inj (hy.symm.trans hy')
  rcases lt_trichotomy n m with h | h | h
  · exact (hma.2 n h ⟨hna.1, d, hnd, hnext⟩).elim
  · exact h
  · exact (hna.2 m h ⟨hma.1, e, hmd, hmnext⟩).elim

/-- Since the chronological peel event is unique, its exploration time equals the
stopping time used in the conditional moment estimates. -/
theorem chronologicalPeelTime_eq {u : Ulam} {i n : ℕ}
    (hA : A.IsLayers) (hE : Ends A T)
    (hn : T ∈ chronologicalPeelEvent A cutoff u i n) :
    chronologicalPeelTime A cutoff u i T = (n : WithTop ℕ) := by
  obtain ⟨m, hm, ht, -⟩ := firstTime_spec
    (P := fun k => T ∈ chronologicalPeelEvent A cutoff u i k) ⟨n, hn⟩
  exact hm.trans (congrArg (fun k : ℕ => (k : WithTop ℕ))
    (chronologicalPeelEvent_unique hA hE ht hn))

/-- At each live chronological cycle, the stopping time selects precisely that physical
hole. If it has a continuing child, the selected increment is the career increment. -/
theorem chronologicalPeelTime_cycle_increment {u : Ulam} {i : ℕ}
    {x y z : ℕ × List T.Dart} (hA : A.IsLayers) (hE : Ends A T)
    (hx : chronologicalTwigStart A T cutoff u = some x)
    (hy : A.twigFrom T x i = some y) (hz : A.twigFrom T x (i + 1) = some z) :
    ∃ n : ℕ, chronologicalPeelTime A cutoff u i T = (n : WithTop ℕ) ∧
      selectedCycle A T n = y.2 ∧ z.1 = n + 1 ∧
      selectedIncrement A T n = meanHeight z.2 - meanHeight y.2 := by
  have ht := chronologicalTwigStart_tagged hA hx
  obtain ⟨n, he, d, hd, hn, ha⟩ := exists_chronologicalPeelEvent_of_twigFrom hA ht hy
  simp only [Nat.zero_add] at he
  have hcy := ha.mem_holes (twigFrom_recorded (List.of_mem_zip ht).1 hy)
  obtain ⟨L, R, hh⟩ := List.append_of_mem hcy
  have hsc := selectedCycle_eq hh hd hn
  have hchild := (twigFrom_succ_of hy).symm.trans hz
  rw [children_of_peel ha hd hn, List.getElem?_map] at hchild
  cases hq : (newCycles d y.2)[0]? with
  | none => simp [hq] at hchild
  | some q =>
    have hzy : (n + 1, q) = z := by simpa [hq] using hchild
    subst z
    exact ⟨n, chronologicalPeelTime_eq hA hE he, hsc, rfl,
      by simp [selectedIncrement, hn, hsc, hq]⟩

/-- If a ranked twig has a chronological representative, its live peels are the selected
cycles of the chronological stopping times, with the same oriented height increments. -/
theorem chronologicalPeelTime_ranked_increment {u v : Ulam} {i : ℕ}
    (hA : A.IsLayers) (hE : Ends A T)
    (hrep : chronologicalTwigStart A T cutoff v = A.twigStart T u)
    (hy : A.cycle T u i ≠ []) (hz : A.cycle T u (i + 1) ≠ []) :
    ∃ n : ℕ, chronologicalPeelTime A cutoff v i T = (n : WithTop ℕ) ∧
      selectedCycle A T n = A.cycle T u i ∧
      selectedIncrement A T n =
        meanHeight (A.cycle T u (i + 1)) - meanHeight (A.cycle T u i) := by
  cases hstart : A.twigStart T u with
  | none => simp [PeelingAlgorithm.cycle, hstart] at hy
  | some x =>
    cases hcy : A.twigFrom T x i with
    | none => simp [PeelingAlgorithm.cycle, hstart, hcy] at hy
    | some y =>
      cases hcz : A.twigFrom T x (i + 1) with
      | none => simp [PeelingAlgorithm.cycle, hstart, hcz] at hz
      | some z =>
        obtain ⟨n, hn, hsc, -, hinc⟩ :=
          chronologicalPeelTime_cycle_increment hA hE (hrep.trans hstart) hcy hcz
        refine ⟨n, hn, ?_, ?_⟩
        · simpa only [PeelingAlgorithm.cycle, hstart, hcy, Option.bind_some, Option.map_some,
            Option.getD_some] using hsc
        · simpa only [PeelingAlgorithm.cycle, hstart, hcy, hcz, Option.bind_some, Option.map_some,
            Option.getD_some] using hinc

/-- The selected cycle exists at the stopping time of each live ranked cycle represented
by a chronological word, even if the peel has no continuing child. -/
theorem chronologicalPeelTime_ranked_cycle {u v : Ulam} {i : ℕ}
    (hA : A.IsLayers) (hE : Ends A T)
    (hrep : chronologicalTwigStart A T cutoff v = A.twigStart T u)
    (hy : A.cycle T u i ≠ []) :
    ∃ n : ℕ, chronologicalPeelTime A cutoff v i T = (n : WithTop ℕ) ∧
      selectedCycle A T n = A.cycle T u i := by
  cases hstart : A.twigStart T u with
  | none => simp [PeelingAlgorithm.cycle, hstart] at hy
  | some x =>
    cases hcy : A.twigFrom T x i with
    | none => simp [PeelingAlgorithm.cycle, hstart, hcy] at hy
    | some y =>
      have ht := chronologicalTwigStart_tagged hA (hrep.trans hstart)
      obtain ⟨n, he, d, hd, hn, ha⟩ := exists_chronologicalPeelEvent_of_twigFrom hA ht hcy
      simp only [Nat.zero_add] at he
      have hcy' := ha.mem_holes (twigFrom_recorded (List.of_mem_zip ht).1 hcy)
      obtain ⟨L, R, hh⟩ := List.append_of_mem hcy'
      exact ⟨n, chronologicalPeelTime_eq hA hE he, by
        simpa only [PeelingAlgorithm.cycle, hstart, hcy, Option.bind_some, Option.map_some,
          Option.getD_some] using selectedCycle_eq hh hd hn⟩

/-- A finite value of the chronological stopping time witnesses the corresponding
chronological peel event. -/
theorem chronologicalPeelEvent_of_time_eq {u : Ulam} {i n : ℕ}
    (h : chronologicalPeelTime A cutoff u i T = (n : WithTop ℕ)) :
    T ∈ chronologicalPeelEvent A cutoff u i n := by
  have hex : ∃ k, T ∈ chronologicalPeelEvent A cutoff u i k := by
    by_contra hh
    simp [chronologicalPeelTime, firstTime, hh] at h
  obtain ⟨m, hm, ht, -⟩ := firstTime_spec hex
  have he : m = n := WithTop.coe_injective (hm.symm.trans h)
  exact he ▸ ht

/-- The finite stopping times of a chronological twig are strictly ordered by career age. -/
theorem chronologicalPeelTime_lt {u : Ulam} {i j n m : ℕ}
    (hA : A.IsLayers) (hE : Ends A T) (hij : i < j)
    (hn : chronologicalPeelTime A cutoff u i T = (n : WithTop ℕ))
    (hm : chronologicalPeelTime A cutoff u j T = (m : WithTop ℕ)) : n < m := by
  obtain ⟨x, y, d, hx, hy, ha, hd, hnext⟩ :=
    chronologicalPeelEvent_identifies hA hE (chronologicalPeelEvent_of_time_eq hn)
  obtain ⟨x', z, e, hx', hz, hb, he, hnext'⟩ :=
    chronologicalPeelEvent_identifies hA hE (chronologicalPeelEvent_of_time_eq hm)
  obtain rfl : x = x' := Option.some.inj (hx.symm.trans hx')
  obtain ⟨w, hw⟩ := twigFrom_exists_of_le hz hij
  have hchild := (twigFrom_succ_of hy).symm.trans hw
  rw [children_of_peel ha hd hnext, List.getElem?_map] at hchild
  cases hq : (newCycles d y.2)[0]? with
  | none => simp [hq] at hchild
  | some q =>
    have hw' : (n + 1, q) = w := by simpa [hq] using hchild
    subst w
    have hle : n + 1 ≤ z.1 := twigFrom_time_le hw hz hij
    exact hle.trans hb.1

/-- Before any perimeter cutoff of the ranked career, its live peels are retained by
the chronological predictable mask. -/
theorem mem_chronologicalCutoffPeel_of_ranked {u v : Ulam} {i N : ℕ} {b : ℝ}
    (hA : A.IsLayers) (hE : Ends A T)
    (hrep : chronologicalTwigStart A T cutoff v = A.twigStart T u)
    (hbi : i < N) (hb : 0 ≤ b) (hpre : ∀ k ≤ i, b < (A.cycle T u k).length) :
    ∃ n : ℕ, chronologicalPeelTime A cutoff v i T = (n : WithTop ℕ) ∧
      selectedCycle A T n = A.cycle T u i ∧ T ∈ chronologicalCutoffPeel A cutoff b v N n := by
  have hne (k : ℕ) (hk : k ≤ i) : A.cycle T u k ≠ [] := by
    intro he
    simpa [he, hb.not_gt] using hpre k hk
  obtain ⟨n, hn, hc⟩ := chronologicalPeelTime_ranked_cycle hA hE hrep (hne i le_rfl)
  refine ⟨n, hn, hc, i, hbi, hn, ?_, ?_⟩
  · rw [hc]
    exact hpre i le_rfl
  · intro k hk
    obtain ⟨l, hl, hcl⟩ := chronologicalPeelTime_ranked_cycle hA hE hrep (hne k hk.le)
    exact ⟨l, chronologicalPeelTime_lt hA hE hk hl hn, hl, hcl.symm ▸ hpre k hk.le⟩

end PlanarMapsGrowthFragmentations.Corollary18Node
