/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.BadTwigsSuperKernel

/-!
# Agreement of the explored tags with the ranked twig genealogy
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations
namespace BadTwigs
namespace Super

open WithHoles PeelingD2 Twigs

private theorem badHole_iff_of_alive {A : PeelingAlgorithm} {ε : ℝ} {p : ℕ} {T : Triangulation}
    {u : Ulam} {k n : ℕ} {x : ℕ × List T.Dart} (hx : twig A T u k = some x)
    (ha : AliveAt A x n) : BadHole A ε p T n x.2 ↔ u ∉ good A ε p T := by
  have he := cycleAt_of_alive hx ha
  have hne := (twig_recorded hx).ne_nil
  refine ⟨?_, fun hu => ⟨u, he, hu⟩⟩
  rintro ⟨v, hv, hbad⟩
  by_cases huv : u = v
  · subst v
    exact hbad
  · have hdis := cycleAt_disjoint reachableRegions A T n huv
    rw [he, hv] at hdis
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hne
    exact (List.disjoint_left.mp hdis hd hd).elim

private theorem badHole_iff_wait {A : PeelingAlgorithm} {ε : ℝ} {p : ℕ} {T : Triangulation}
    (hE : Ends A T) {n : ℕ} {c : List T.Dart} (hc : c ∈ (A.explore T n).holes)
    (hn : ∀ d ∈ c, A.next T (A.explore T n) ≠ some d) :
    BadHole A ε p T (n + 1) c ↔ BadHole A ε p T n c := by
  obtain ⟨u, k, x, hx, ha, rfl⟩ := exists_twig_of_hole hE hc
  have ha' : AliveAt A x (n + 1) :=
    ⟨ha.1.trans (Nat.le_succ n), fun m hm => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
      · exact ha.2 m hm
      · rintro ⟨_, d, hd, he⟩
        exact hn d hd he⟩
  rw [badHole_iff_of_alive hx ha', badHole_iff_of_alive hx ha]

private theorem childTags {A : PeelingAlgorithm} {ε : ℝ} {p : ℕ} {T : Triangulation}
    (hE : Ends A T) {n : ℕ} {c : List T.Dart} {d : T.Dart}
    (hc : c ∈ (A.explore T n).holes) (hd : d ∈ c)
    (hn : A.next T (A.explore T n) = some d) {tag : Bool}
    (ht : tag = true ↔ BadHole A ε p T n c) :
    (∀ q, (newCycles d c)[0]? = some q → (tag = true ↔ BadHole A ε p T (n + 1) q)) ∧
    (∀ q, (newCycles d c)[1]? = some q →
      ((tag || decide ((q.length : ℝ) ≤ ε * p)) = true ↔ BadHole A ε p T (n + 1) q)) := by
  classical
  obtain ⟨u, k, x, hx, ha, rfl⟩ := exists_twig_of_hole hE hc
  have htag := ht.trans (badHole_iff_of_alive hx ha)
  have hchildren := children_of_peel ha hd hn
  constructor
  · intro q hq
    have hq' : (A.children T x)[0]? = some (n + 1, q) := by
      rw [hchildren, List.getElem?_map, hq]
      rfl
    have hw : twig A T u (k + 1) = some (n + 1, q) := by rw [twig_succ_of hx, hq']
    exact htag.trans (badHole_iff_of_alive hw (aliveAt_self A (n + 1, q))).symm
  · intro q hq
    have hq' : (A.children T x)[1]? = some (n + 1, q) := by
      rw [hchildren, List.getElem?_map, hq]
      rfl
    obtain ⟨j, hj⟩ := exists_daughter_start hE hx hq'
    have hw : twig A T (j :: u) 0 = some (n + 1, q) := (twig_zero A T _).trans hj
    rw [badHole_iff_of_alive hw (aliveAt_self A (n + 1, q))]
    change _ ↔ ¬ good A ε p T (j :: u)
    rw [good_cons_iff, cycle_of_twig hw, not_and_or, not_lt, or_comm]
    simp only [Bool.or_eq_true, decide_eq_true_eq, htag]
    rfl

private def Matches (A : PeelingAlgorithm) (ε : ℝ) (p : ℕ) (T : Triangulation) (n : ℕ)
    (c : List T.Dart) (z : ℕ × Bool) : Prop :=
  z.1 = c.length ∧ (z.2 = true ↔ BadHole A ε p T n c)

private theorem match_replacement {A : PeelingAlgorithm} {ε : ℝ} {p : ℕ} {T : Triangulation}
    (hE : Ends A T) {n : ℕ} {c : List T.Dart} {d : T.Dart}
    (hc : c ∈ (A.explore T n).holes) (hd : d ∈ c)
    (hn : A.next T (A.explore T n) = some d) {tag : Bool}
    (ht : tag = true ↔ BadHole A ε p T n c) :
    List.Forall₂ (Matches A ε p T (n + 1)) (peelHole d (after d c))
      (replacement (ε * p) tag ((peelHole d (after d c)).map List.length)) := by
  classical
  obtain ⟨hfirst, hsecond⟩ := childTags hE hc hd hn ht
  have hlen : (peelHole d (after d c)).length ≤ 2 := by
    rw [← List.length_map (f := List.length), peelHole_perimeters]
    cases event d (after d c) <;> simp
  rcases hs : peelHole d (after d c) with _ | ⟨a, _ | ⟨q, _ | ⟨e, l⟩⟩⟩
  · exact .nil
  · have h := hfirst a (by simp [newCycles, hs])
    exact .cons ⟨rfl, h⟩ .nil
  · by_cases hqa : q.length ≤ a.length
    · have h₁ := hfirst a (by simp [newCycles, hs, hqa])
      have h₂ := hsecond q (by simp [newCycles, hs, hqa])
      rw [List.map_cons, List.map_cons, List.map_nil, replacement, ite_eq_left hqa]
      exact .cons ⟨rfl, h₁⟩ (.cons ⟨rfl, h₂⟩ .nil)
    · have h₁ := hfirst q (by simp [newCycles, hs, hqa])
      have h₂ := hsecond a (by simp [newCycles, hs, hqa])
      rw [List.map_cons, List.map_cons, List.map_nil, replacement, ite_eq_right hqa]
      exact .cons ⟨rfl, h₂⟩ (.cons ⟨rfl, h₁⟩ .nil)
  · rw [hs] at hlen
    simp at hlen

private theorem matches_wait {A : PeelingAlgorithm} {ε : ℝ} {p : ℕ} {T : Triangulation}
    (hE : Ends A T) {n : ℕ} {L : List (List T.Dart)} {P : List (ℕ × Bool)}
    (h : List.Forall₂ (Matches A ε p T n) L P)
    (hL : ∀ c ∈ L, c ∈ (A.explore T n).holes ∧
      ∀ d ∈ c, A.next T (A.explore T n) ≠ some d) :
    List.Forall₂ (Matches A ε p T (n + 1)) L P := by
  induction h with
  | nil => exact .nil
  | cons h ht ih =>
    rename_i c z L P
    have hc := hL c (by simp)
    exact .cons ⟨h.1, h.2.trans (badHole_iff_wait hE hc.1 hc.2).symm⟩
      (ih fun c hc => hL c (List.mem_cons_of_mem _ hc))

private theorem taggedHoles_matches (A : PeelingAlgorithm) (ε : ℝ) (p : ℕ) (T : Triangulation)
    (hE : Ends A T) (n : ℕ) :
    List.Forall₂ (Matches A ε p T n) (A.explore T n).holes (taggedHoles A (ε * p) T n) := by
  classical
  induction n with
  | zero =>
    have hx : twig A T [] 0 = some (0, T.boundary) := by rw [twig_zero]; rfl
    have he := badHole_iff_of_alive (ε := ε) (p := p) hx (aliveAt_self A (0, T.boundary))
    have hg : [] ∈ good A ε p T ↔ ε * p < T.perimeter := by
      constructor
      · intro h
        simpa [cycle_of_twig hx, length_boundary] using h [] (by rfl)
      · intro h u hu
        have hnil := List.suffix_nil.mp hu
        simpa [hnil, cycle_of_twig hx, length_boundary] using h
    exact .cons ⟨(length_boundary T.toRootedMap).symm, by simp [he, hg, not_lt]⟩ .nil
  | succ n ih =>
    cases hn : A.next T (A.explore T n) with
    | none =>
      rw [taggedHoles_stop hn, explore_succ_none hn]
      exact matches_wait hE ih (fun c hc => ⟨hc, by simp [hn]⟩)
    | some d =>
      obtain ⟨c, hc, hd⟩ := A.mem_hole T _ _ hn
      obtain ⟨L, R, hh⟩ := List.append_of_mem hc
      have hp := taggedHoles_fst A (ε * p) T n
      rw [hh, List.map_append, List.map_cons] at hp
      obtain ⟨P, Q, tag, ht, hP, hQ⟩ := split_tagged hp
      have hl := congrArg List.length hP
      simp only [List.length_map] at hl
      rw [hh, ht] at ih
      have hleft := List.forall₂_take L.length ih
      rw [List.take_left, ← hl, List.take_left] at hleft
      have hrest := List.forall₂_drop L.length ih
      rw [List.drop_left, ← hl, List.drop_left] at hrest
      obtain ⟨hmid, hright⟩ := List.forall₂_cons.mp hrest
      have hpair := pairwise_holes reachableRegions A T n
      rw [hh, List.pairwise_append] at hpair
      have hL : ∀ a ∈ L, a ∈ (A.explore T n).holes ∧
          ∀ e ∈ a, A.next T (A.explore T n) ≠ some e := by
        intro a ha
        refine ⟨hh ▸ List.mem_append_left _ ha, ?_⟩
        intro e he hne
        have hdis := hpair.2.2 a ha c (List.mem_cons_self ..)
        exact List.disjoint_left.mp hdis ((Option.some.inj (hne.symm.trans hn)) ▸ he) hd
      have hR : ∀ a ∈ R, a ∈ (A.explore T n).holes ∧
          ∀ e ∈ a, A.next T (A.explore T n) ≠ some e := by
        intro a ha
        refine ⟨hh ▸ List.mem_append_right _ (List.mem_cons_of_mem _ ha), ?_⟩
        intro e he hne
        have hdis := (List.pairwise_cons.mp hpair.2.1).1 a ha
        exact List.disjoint_left.mp hdis hd ((Option.some.inj (hne.symm.trans hn)) ▸ he)
      obtain ⟨S, hS⟩ := reachableRegions T _ (explore_reachable A T n)
      rw [taggedHoles_step hh hd hn ht hl, explore_succ_some hn, peel_holes_append hS hh hd]
      exact List.rel_append (List.rel_append (matches_wait hE hleft hL)
        (match_replacement hE hc hd hn hmid.2)) (matches_wait hE hright hR)

private theorem total_eq_of_matches {A : PeelingAlgorithm} {ε : ℝ} {p : ℕ}
    {T : Triangulation} {n : ℕ} {L : List (List T.Dart)} {P : List (ℕ × Bool)}
    (h : List.Forall₂ (Matches A ε p T n) L P) :
    total (ε * p) P = (L.map (holeWeight A ε p T n)).sum := by
  classical
  unfold total
  induction h with
  | nil => rfl
  | cons h ht ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    congr 1
    unfold taggedWeight holeWeight
    rw [h.1]
    exact if_congr h.2 rfl rfl

/-- On an exploration that ends, the adapted weights agree with the ranked-twig weights. -/
theorem total_taggedHoles_eq_weightProcess (A : PeelingAlgorithm) (ε : ℝ) (p : ℕ)
    (T : Triangulation) (hE : Ends A T) (n : ℕ) :
    total (ε * p) (taggedHoles A (ε * p) T n) = weightProcess A ε p n T :=
  total_eq_of_matches (taggedHoles_matches A ε p T hE n)

end Super
end BadTwigs
end PlanarMapsGrowthFragmentations
