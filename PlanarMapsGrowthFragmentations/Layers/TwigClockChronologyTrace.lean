/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.TwigClockChronology
public import PlanarMapsGrowthFragmentations.Twigs.Activation

/-!
# Chronological tags on actual hole cycles

The exploration order aligns each tag with its hole, including the continuing child and
the chronological daughter at a split.
-/

@[expose] public section

open scoped Classical

namespace PlanarMapsGrowthFragmentations.Corollary18Node

open WithHoles PeelingD2 Twigs LocallyLargestChainNode Proposition3Finite

theorem chronologicalReplacement_length (cutoff : ℝ) (t : Option ChronologicalTag)
    (qs : List ℕ) (hqs : qs.length ≤ 2) :
    (chronologicalReplacement cutoff t qs).length = qs.length := by
  rcases qs with _ | ⟨a, _ | ⟨b, _ | ⟨c, qs⟩⟩⟩
  · rfl
  · rfl
  · simp only [chronologicalReplacement]
    split <;> rfl
  · simp at hqs

theorem peelHole_length_le_two {T : RootedMap} {c : List T.Dart} {d : T.Dart}
    (hd : d ∈ c) : (peelHole d (after d c)).length ≤ 2 := by
  have he := (newCycles_perm d c).length_eq
  rw [← he]
  rcases newCycles_cases hd with ⟨h, -, -⟩ | ⟨q, h, -⟩ | ⟨q, r, h, -⟩ <;> simp [h]

private theorem split_tags_of_length {α : Type*} (P : List α) (i : ℕ) (hi : i < P.length) :
    ∃ (L R : List α) (z : α), P = L ++ z :: R ∧ L.length = i := by
  refine ⟨P.take i, P.drop (i + 1), P[i], ?_, List.length_take_of_le hi.le⟩
  have he := List.drop_eq_getElem?_toList_append (l := P) (i := i)
  simp only [getElem?_pos P i hi] at he
  calc
    P = P.take i ++ P.drop i := (List.take_append_drop i P).symm
    _ = _ := by rw [he]; rfl

/-- The tag list follows the ordered hole list at every exploration time. -/
theorem chronologicalTags_length (A : PeelingAlgorithm) (cutoff : ℝ) (T : Triangulation)
    (n : ℕ) : (chronologicalTags A cutoff T n).length = (A.explore T n).holes.length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases hn : A.next T (A.explore T n) with
    | none => simpa only [chronologicalTags, Lemma17Node.peelObservation, hn, Option.map_none,
        explore_succ_none hn] using ih
    | some d =>
      obtain ⟨c, hc, hd⟩ := A.mem_hole T _ _ hn
      obtain ⟨L, R, hh⟩ := List.append_of_mem hc
      have hi : L.length < (chronologicalTags A cutoff T n).length := by simp [ih, hh]
      obtain ⟨P, Q, z, ht, hP⟩ := split_tags_of_length _ _ hi
      obtain ⟨S, hS⟩ := reachableRegions T _ (explore_reachable A T n)
      have hd' := peelHole_length_le_two hd
      rw [chronologicalTags_step hh hd hn ht hP, explore_succ_some hn, peel_holes_append hS hh hd]
      have hlen := chronologicalReplacement_length cutoff z
        ((peelHole d (after d c)).map List.length) (by simpa using hd')
      simp only [List.length_map] at hlen
      simp only [List.length_append, hlen]
      rw [ht, hh] at ih
      simp only [List.length_append, List.length_cons] at ih
      omega

/-- The chronological tags paired with the current ordered hole list. -/
noncomputable def chronologicalTaggedCycles (A : PeelingAlgorithm) (cutoff : ℝ)
    (T : Triangulation) (n : ℕ) : List (List T.Dart × Option ChronologicalTag) :=
  (A.explore T n).holes.zip (chronologicalTags A cutoff T n)

/-- Pairing the replacement cycles with their tags is consistent with sorting the children
by perimeter. The first child continues at a tie. -/
theorem chronologicalReplacement_zip_pair {T : RootedMap} (cutoff : ℝ)
    (t : ChronologicalTag) (q r : List T.Dart) :
    let pair := splitChronologicalTag cutoff t (min q.length r.length)
    List.Perm
      ([q, r].zip (chronologicalReplacement cutoff (some t) [q.length, r.length]))
      (([q, r].mergeSort fun c c' => decide (c'.length ≤ c.length)).zip [pair.1, pair.2]) := by
  by_cases h : r.length ≤ q.length
  · simp [chronologicalReplacement, h]
  · simpa [chronologicalReplacement, h] using
      List.Perm.swap (r, (splitChronologicalTag cutoff t (min q.length r.length)).1)
        (q, (splitChronologicalTag cutoff t (min q.length r.length)).2) []

/-- At the peeled hole the replacement cycles and their tags are spliced together.
All other paired cycles keep their tags. -/
theorem chronologicalTaggedCycles_step {A : PeelingAlgorithm} {cutoff : ℝ} {T : Triangulation}
    {n : ℕ} {L R : List (List T.Dart)} {c : List T.Dart} {d : T.Dart}
    (hh : (A.explore T n).holes = L ++ c :: R) (hd : d ∈ c)
    (hn : A.next T (A.explore T n) = some d) :
    ∃ (P Q : List (Option ChronologicalTag)) (z : Option ChronologicalTag),
      P.length = L.length ∧ (selectedChronologicalTag A cutoff T n = z) ∧
      chronologicalTaggedCycles A cutoff T n = L.zip P ++ (c, z) :: R.zip Q ∧
      chronologicalTaggedCycles A cutoff T (n + 1) =
        L.zip P ++
        (peelHole d (after d c)).zip
          (chronologicalReplacement cutoff z ((peelHole d (after d c)).map List.length)) ++
        R.zip Q := by
  have hi : L.length < (chronologicalTags A cutoff T n).length := by
    simp [chronologicalTags_length, hh]
  obtain ⟨P, Q, z, ht, hP⟩ := split_tags_of_length _ _ hi
  refine ⟨P, Q, z, hP, ?_, ?_, ?_⟩
  · simp [selectedChronologicalTag, selectedHoleIndex_eq hh hd hn, ht, ← hP]
  · simp [chronologicalTaggedCycles, hh, ht, List.zip_append hP.symm]
  · obtain ⟨S, hS⟩ := reachableRegions T _ (explore_reachable A T n)
    have hlen := chronologicalReplacement_length cutoff z
      ((peelHole d (after d c)).map List.length) (by simpa using peelHole_length_le_two hd)
    simp only [List.length_map] at hlen
    rw [chronologicalTaggedCycles, chronologicalTags_step hh hd hn ht hP,
      explore_succ_some hn, peel_holes_append hS hh hd,
      List.append_assoc, List.append_assoc, List.zip_append hP.symm,
      List.zip_append hlen.symm, List.append_assoc]

/-- If the current peel is outside a tagged hole, the tag persists on that hole. -/
theorem chronologicalTaggedCycle_persist {A : PeelingAlgorithm} {cutoff : ℝ} {T : Triangulation}
    {n : ℕ} {c : List T.Dart} {z : Option ChronologicalTag}
    (hc : (c, z) ∈ chronologicalTaggedCycles A cutoff T n)
    (hnot : ∀ d ∈ c, A.next T (A.explore T n) ≠ some d) :
    (c, z) ∈ chronologicalTaggedCycles A cutoff T (n + 1) := by
  cases hn : A.next T (A.explore T n) with
  | none =>
    simpa only [chronologicalTaggedCycles, explore_succ_none hn, chronologicalTags,
      Lemma17Node.peelObservation, hn, Option.map_none] using hc
  | some d =>
    obtain ⟨q, hq, hd⟩ := A.mem_hole T _ _ hn
    obtain ⟨L, R, hh⟩ := List.append_of_mem hq
    obtain ⟨P, Q, z', -, -, hbefore, hafter⟩ := chronologicalTaggedCycles_step
      (cutoff := cutoff) hh hd hn
    rw [hbefore, List.mem_append, List.mem_cons] at hc
    rw [hafter, List.mem_append, List.mem_append]
    rcases hc with h | h | h
    · exact Or.inl (Or.inl h)
    · have hq : c = q := congrArg Prod.fst h
      exact (hnot d (by rwa [hq]) hn).elim
    · exact Or.inr h

/-- At the peel of a tagged cycle, the selected tag is precisely the one attached to it. -/
theorem selectedChronologicalTag_of_taggedCycle {A : PeelingAlgorithm} {cutoff : ℝ}
    {T : Triangulation} {n : ℕ} {c : List T.Dart} {d : T.Dart} {z : Option ChronologicalTag}
    (hc : (c, z) ∈ chronologicalTaggedCycles A cutoff T n)
    (hd : d ∈ c) (hn : A.next T (A.explore T n) = some d) :
    selectedChronologicalTag A cutoff T n = z := by
  have hm := (List.of_mem_zip hc).1
  obtain ⟨L, R, hh⟩ := List.append_of_mem hm
  obtain ⟨P, Q, z', -, hz', hbefore, -⟩ := chronologicalTaggedCycles_step
    (cutoff := cutoff) hh hd hn
  have hp := pairwise_holes reachableRegions A T n
  rw [hh, List.pairwise_append, List.pairwise_cons] at hp
  rw [hbefore, List.mem_append, List.mem_cons] at hc
  rcases hc with h | h | h
  · have hdis := hp.2.2 c (List.of_mem_zip h).1 c (by simp)
    exact (List.disjoint_left.mp hdis hd hd).elim
  · exact hz'.trans (congrArg Prod.snd h).symm
  · have hdis := hp.2.1.1 c (List.of_mem_zip h).1
    exact (List.disjoint_left.mp hdis hd hd).elim

/-- A tagged cycle keeps its tag while it is alive. -/
theorem chronologicalTaggedCycle_of_alive {A : PeelingAlgorithm} {cutoff : ℝ}
    {T : Triangulation} {x : ℕ × List T.Dart} {m : ℕ}
    {z : Option ChronologicalTag} (hx : (x.2, z) ∈ chronologicalTaggedCycles A cutoff T x.1)
    (ha : AliveAt A x m) :
    (x.2, z) ∈ chronologicalTaggedCycles A cutoff T m := by
  induction m, ha.1 using Nat.le_induction with
  | base => exact hx
  | succ n hxn ih =>
    apply chronologicalTaggedCycle_persist (ih (ha.mono hxn (Nat.le_succ n)))
    intro e he hne
    exact ha.2 n (Nat.lt_succ_self n) ⟨hxn, e, he, hne⟩

/-- At the first peel of a recorded cycle its tag can be read from the selected hole. -/
theorem selectedChronologicalTag_of_alive {A : PeelingAlgorithm} {cutoff : ℝ}
    {T : Triangulation} {x : ℕ × List T.Dart} {m : ℕ} {d : T.Dart}
    {z : Option ChronologicalTag} (hx : (x.2, z) ∈ chronologicalTaggedCycles A cutoff T x.1)
    (ha : AliveAt A x m) (hd : d ∈ x.2) (hn : A.next T (A.explore T m) = some d) :
    selectedChronologicalTag A cutoff T m = z :=
  selectedChronologicalTag_of_taggedCycle (chronologicalTaggedCycle_of_alive hx ha) hd hn

/-- Peeling a tagged hole increments the continuing twig's age and attaches the next
chronological word to the smaller child when its perimeter meets the cutoff. -/
theorem chronologicalTaggedCycle_children {A : PeelingAlgorithm} {cutoff : ℝ} {T : Triangulation}
    {n : ℕ} {c : List T.Dart} {d : T.Dart} {t : ChronologicalTag}
    (hc : (c, some t) ∈ chronologicalTaggedCycles A cutoff T n)
    (hd : d ∈ c) (hn : A.next T (A.explore T n) = some d) :
    (∀ q, (newCycles d c)[0]? = some q →
      ∃ s, (q, some s) ∈ chronologicalTaggedCycles A cutoff T (n + 1) ∧
        s.word = t.word ∧ s.age = t.age + 1 ∧
        s.daughters = t.daughters +
          if ∃ r, (newCycles d c)[1]? = some r ∧ cutoff ≤ (r.length : ℝ) then 1 else 0) ∧
    (∀ r, (newCycles d c)[1]? = some r → cutoff ≤ (r.length : ℝ) →
      (r, some ⟨t.daughters :: t.word, 0, 0⟩) ∈
        chronologicalTaggedCycles A cutoff T (n + 1)) := by
  obtain ⟨L, R, hh⟩ := List.append_of_mem (List.of_mem_zip hc).1
  obtain ⟨P, Q, z, -, hz, -, hafter⟩ := chronologicalTaggedCycles_step (cutoff := cutoff)
    hh hd hn
  rw [selectedChronologicalTag_of_taggedCycle hc hd hn] at hz
  subst z
  have hl := peelHole_length_le_two hd
  have hin {q : List T.Dart} {s : Option ChronologicalTag}
      (h : (q, s) ∈ (peelHole d (after d c)).zip
        (chronologicalReplacement cutoff (some t) ((peelHole d (after d c)).map List.length))) :
      (q, s) ∈ chronologicalTaggedCycles A cutoff T (n + 1) := by
    rw [hafter, List.mem_append, List.mem_append]
    exact Or.inl (Or.inr h)
  unfold newCycles
  generalize peelHole d (after d c) = C at hl hin ⊢
  rcases C with _ | ⟨a, _ | ⟨b, _ | ⟨e, C⟩⟩⟩
  · simp
  · refine ⟨?_, by simp⟩
    intro q hq
    have hqa : a = q := by simpa using hq
    subst q
    refine ⟨advanceTag t, hin (by simp [chronologicalReplacement]), rfl, rfl, ?_⟩
    simp [advanceTag]
  · have hs := chronologicalReplacement_zip_pair cutoff t a b
    by_cases hab : b.length ≤ a.length
    · simp only [List.mergeSort_pair, decide_eq_true_eq, ite_eq_left hab, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.some.injEq, Nat.min_eq_right hab] at *
      constructor
      · intro q hq
        subst q
        by_cases hcut : cutoff ≤ (b.length : ℝ)
        · refine ⟨{advanceTag t with daughters := t.daughters + 1}, hin (hs.mem_iff.mpr ?_),
            rfl, rfl, ?_⟩
          · simp [splitChronologicalTag, hcut]
          · simp [hcut]
        · refine ⟨advanceTag t, hin (hs.mem_iff.mpr ?_), rfl, rfl, ?_⟩
          · simp [splitChronologicalTag, hcut]
          · simp [advanceTag, hcut]
      · intro r hr hcut
        subst r
        exact hin (hs.mem_iff.mpr (by simp [splitChronologicalTag, hcut]))
    · have hba := (Nat.le_of_lt (Nat.lt_of_not_ge hab))
      simp only [List.mergeSort_pair, decide_eq_true_eq, ite_eq_right hab, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.some.injEq, Nat.min_eq_left hba] at *
      constructor
      · intro q hq
        subst q
        by_cases hcut : cutoff ≤ (a.length : ℝ)
        · refine ⟨{advanceTag t with daughters := t.daughters + 1}, hin (hs.mem_iff.mpr ?_),
            rfl, rfl, ?_⟩
          · simp [splitChronologicalTag, hcut]
          · simp [hcut]
        · refine ⟨advanceTag t, hin (hs.mem_iff.mpr ?_), rfl, rfl, ?_⟩
          · simp [splitChronologicalTag, hcut]
          · simp [advanceTag, hcut]
      · intro r hr hcut
        subst r
        exact hin (hs.mem_iff.mpr (by simp [splitChronologicalTag, hcut]))
  · simp at hl

/-- A tagged initial cycle passes its chronological word to every continuing cycle.
The recorded age increases by one at each peel of the twig. -/
theorem chronologicalTaggedCycle_twigFrom {A : PeelingAlgorithm} (hA : A.IsLayers)
    {cutoff : ℝ} {T : Triangulation} {x y : ℕ × List T.Dart} {i : ℕ} {t : ChronologicalTag}
    (hx : (x.2, some t) ∈ chronologicalTaggedCycles A cutoff T x.1)
    (hy : A.twigFrom T x i = some y) :
    ∃ s, (y.2, some s) ∈ chronologicalTaggedCycles A cutoff T y.1 ∧
      s.word = t.word ∧ s.age = t.age + i := by
  induction i generalizing y with
  | zero =>
    have hxy : x = y := Option.some.inj hy
    exact ⟨t, hxy ▸ hx, rfl, by simp⟩
  | succ i ih =>
    obtain ⟨z, hz, hchild⟩ := twigFrom_succ_eq_some hy
    obtain ⟨s, hs, hword, hage⟩ := ih hz
    have hr : Recorded A z := (List.of_mem_zip hs).1
    rcases children_cases A z with ⟨n, d, hd, halive, hn, hcs⟩ | ⟨hnever, -⟩
    · have htag := chronologicalTaggedCycle_of_alive hs halive
      rw [hcs, List.getElem?_map] at hchild
      cases hq : (newCycles d z.2)[0]? with
      | none => simp [hq] at hchild
      | some q =>
        have hy' : (n + 1, q) = y := by simpa [hq] using hchild
        subst y
        obtain ⟨s', hq', hw', ha', -⟩ :=
          (chronologicalTaggedCycle_children htag hd hn).1 q hq
        exact ⟨s', hq', hw'.trans hword, by omega⟩
    · obtain ⟨n, hn⟩ := peeled_of_isLayers reachableRegions hA hr
      exact (hnever n hn).elim

/-- Each living cycle of a tagged twig is selected at the corresponding chronological
age at the step that peels it. -/
theorem exists_chronologicalPeelEvent_of_twigFrom {A : PeelingAlgorithm} (hA : A.IsLayers)
    {cutoff : ℝ} {T : Triangulation} {x y : ℕ × List T.Dart} {i : ℕ} {t : ChronologicalTag}
    (hx : (x.2, some t) ∈ chronologicalTaggedCycles A cutoff T x.1)
    (hy : A.twigFrom T x i = some y) :
    ∃ n, (T ∈ chronologicalPeelEvent A cutoff t.word (t.age + i) n) ∧
      ∃ (d : T.Dart), d ∈ y.2 ∧ A.next T (A.explore T n) = some d ∧ AliveAt A y n := by
  obtain ⟨s, hs, hword, hage⟩ := chronologicalTaggedCycle_twigFrom hA hx hy
  have hr : Recorded A y := (List.of_mem_zip hs).1
  obtain ⟨n, ha, d, hd, hn⟩ := exists_first_peel (peeled_of_isLayers reachableRegions hA hr)
  exact ⟨n, ⟨s, selectedChronologicalTag_of_alive hs ha hd hn, hword, hage⟩, d, hd, hn, ha⟩

/-- After sorting, the tagged replacements have the continuing tag first and the daughter
tag second. The tags retain their original cycles. -/
theorem chronologicalReplacement_perm_sorted {T : RootedMap} (cutoff : ℝ)
    (z : Option ChronologicalTag) {C : List (List T.Dart)} (hC : C.length ≤ 2) :
    (C.zip (chronologicalReplacement cutoff z (C.map List.length))).Perm
      (match C.mergeSort (fun q r => decide (r.length ≤ q.length)) with
        | [] => []
        | [q] => [(q, z.map advanceTag)]
        | q :: r :: _ =>
          let pair := (z.map fun t => splitChronologicalTag cutoff t r.length).getD (none, none)
          [(q, pair.1), (r, pair.2)]) := by
  rcases C with _ | ⟨a, _ | ⟨b, _ | ⟨c, C⟩⟩⟩
  · simp [chronologicalReplacement]
  · simp [chronologicalReplacement]
  · by_cases hab : b.length ≤ a.length
    · simp [chronologicalReplacement, hab]
    · have hba := Nat.le_of_lt (Nat.lt_of_not_ge hab)
      simpa [chronologicalReplacement, hab, Nat.min_eq_left hba] using
        List.Perm.swap
          (b, ((z.map fun t => splitChronologicalTag cutoff t a.length).getD (none, none)).1)
          (a, ((z.map fun t => splitChronologicalTag cutoff t a.length).getD (none, none)).2) []
  · simp at hC

end PlanarMapsGrowthFragmentations.Corollary18Node
