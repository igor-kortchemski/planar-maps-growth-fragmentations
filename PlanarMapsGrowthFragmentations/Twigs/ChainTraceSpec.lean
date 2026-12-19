/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Twigs.ChainTrace
public import PlanarMapsGrowthFragmentations.Proofs.MartingaleStopping

/-!
# The finite trace agrees with the children and daughters of the root twig
-/

@[expose] public section

open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace LocallyLargestChainNode

open WithHoles PeelingD2 Proposition3Finite Twigs

/-- The transition out of the given root twig cycle, with zero padding after death. -/
noncomputable def rootMark (A : PeelingAlgorithm) (T : Triangulation) (i : ℕ) : ℕ × ℕ :=
  ((A.cycle T [] (i + 1)).length, A.daughterSize T [] i)

private theorem sort_mark {α : Type*} (size : α → ℕ) (l : List α) (hl : l.length ≤ 2) :
    let s := l.mergeSort (fun a b => size b ≤ size a)
    (((s[0]?).map size).getD 0, ((s[1]?).map size).getD 0) = mark (l.map size) := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · simp [mark]
  · simp [mark]
  · simp only [List.mergeSort_pair, List.map_cons, List.map_nil, mark, decide_eq_true_eq]
    by_cases h : size b ≤ size a
    · simp [h]
    · have h' : size a ≤ size b := le_of_lt (Nat.lt_of_not_ge h)
      simp [h, max_eq_right h', min_eq_left h']
  · simp only [List.length_cons] at hl
    omega

private theorem rootMark_eq (A : PeelingAlgorithm) (T : Triangulation) (i : ℕ) :
    rootMark A T i =
      ((((A.twigFrom T (0, T.boundary) (i + 1)).map fun x => x.2.length).getD 0),
        (((A.daughterAt T (0, T.boundary) i).map fun x => x.2.length).getD 0)) := by
  unfold rootMark PeelingAlgorithm.cycle PeelingAlgorithm.daughterSize
  simp only [PeelingAlgorithm.twigStart, Option.bind_some]
  cases A.twigFrom T (0, T.boundary) (i + 1) <;> rfl

private theorem rootMark_dead {A : PeelingAlgorithm} {T : Triangulation} {i : ℕ}
    (h : A.twigFrom T (0, T.boundary) i = none) : rootMark A T i = (0, 0) := by
  rw [rootMark_eq, twigFrom_none_of_le h (Nat.le_succ i)]
  simp [PeelingAlgorithm.daughterAt, h]

private theorem rootMark_step {A : PeelingAlgorithm} {T : Triangulation} {i n : ℕ}
    {x : ℕ × List T.Dart} {d : T.Dart}
    (h : A.twigFrom T (0, T.boundary) i = some x) (ha : AliveAt A x n)
    (hd : d ∈ x.2) (hn : A.next T (A.explore T n) = some d) :
    rootMark A T i = mark ((peelHole d (after d x.2)).map List.length) := by
  have hlen : (peelHole d (after d x.2)).length ≤ 2 := by
    rw [← List.length_map (f := List.length),
      replacement_perimeters T.toRootedMap hd _ rfl]
    cases event d (after d x.2) <;> simp [replacementPerimeters]
  rw [rootMark_eq, twigFrom_succ_of h]
  simp only [PeelingAlgorithm.daughterAt, h, Option.bind_some, children_of_peel ha hd hn,
    List.getElem?_map, Option.map_map, Function.comp_def]
  exact sort_mark List.length _ hlen

private theorem snoc_marks {w : List (ℕ × ℕ)} {A : PeelingAlgorithm} {T : Triangulation}
    (hw : ∀ i < w.length, w[i]? = some (rootMark A T i)) :
    ∀ i < (w ++ [rootMark A T w.length]).length,
      (w ++ [rootMark A T w.length])[i]? = some (rootMark A T i) := by
  intro i hi
  by_cases h : i < w.length
  · rw [List.getElem?_append_left h, hw i h]
  · have he : i = w.length := by simpa using Nat.le_antisymm (by simpa using hi) (by omega)
    subst i
    rw [List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl

/-- At each peeling time the trace agrees with the root twig up to its recorded marks. -/
theorem trace_spec (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ) :
    let s := trace A T n
    s.1 = A.twigFrom T (0, T.boundary) s.2.length ∧
      (∀ x, s.1 = some x → AliveAt A x n) ∧
      ∀ i < s.2.length, s.2[i]? = some (rootMark A T i) := by
  induction n with
  | zero =>
    simp only [trace, List.length_nil, PeelingAlgorithm.twigFrom, Option.some.injEq,
      true_and, Nat.not_lt_zero, IsEmpty.forall_iff]
    exact ⟨fun x h => h ▸ aliveAt_self A (0, T.boundary), fun _ => trivial⟩
  | succ n ih =>
    cases ht : trace A T n with
    | mk a w =>
      simp only [ht] at ih
      obtain ⟨htwig, halive, hword⟩ := ih
      cases a with
      | none =>
        have hm := rootMark_dead htwig.symm
        simp only [trace, ht, ← hm, List.length_append, List.length_singleton]
        refine ⟨(twigFrom_none_of_le htwig.symm (Nat.le_succ _)).symm,
          ?_, ?_⟩
        · intro x h
          cases h
        · simpa using snoc_marks hword
      | some x =>
        have ha := halive x rfl
        have stay (hn : ¬ PeeledAt A x n) : AliveAt A x (n + 1) :=
          ⟨ha.1.trans (Nat.le_succ _), fun m hm =>
            (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm)).elim (ha.2 m) (fun he => he ▸ hn)⟩
        cases hn : A.next T (A.explore T n) with
        | none =>
          simp only [trace, ht, hn]
          refine ⟨htwig, ?_, hword⟩
          rintro s hs
          obtain rfl := Option.some.inj hs
          exact stay (by rintro ⟨-, d, -, h⟩; rw [hn] at h; cases h)
        | some d =>
          by_cases hd : d ∈ x.2
          · have hm := rootMark_step htwig.symm ha hd hn
            have hc := children_of_peel ha hd hn
            simp only [trace, ht, hn, ite_eq_left hd, ← hm]
            refine ⟨?_, ?_, snoc_marks hword⟩
            · rw [List.length_append, List.length_singleton, twigFrom_succ_of htwig.symm,
                hc, List.getElem?_map]
            · intro s hs
              obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.mp hs
              exact aliveAt_self A (n + 1, c)
          · simp only [trace, ht, hn, ite_eq_right hd]
            refine ⟨htwig, ?_, hword⟩
            rintro s hs
            obtain rfl := Option.some.inj hs
            apply stay
            rintro ⟨-, e, he, he'⟩
            rw [hn] at he'
            exact hd (Option.some.inj he' ▸ he)

/-- At and after an exhausted state the finite trace appends a cemetery mark at every step. -/
theorem trace_grows_after_exhaustion (A : PeelingAlgorithm) {T : Triangulation} {k : ℕ}
    (hk : (A.explore T k).holes = []) (hn : A.next T (A.explore T k) = none) (m : ℕ) :
    m ≤ (trace A T (k + m)).2.length := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hnone : (trace A T (k + m)).1 = none := by
      cases ht : (trace A T (k + m)).1 with
      | none => rfl
      | some x =>
        have hm := trace_active_mem A T (k + m) ht
        rw [MartingaleNode.explore_eq_of_next_none A hn (Nat.le_add_right k m), hk] at hm
        exact (List.not_mem_nil hm).elim
    have he : (trace A T (k + (m + 1))).2 =
        (trace A T (k + m)).2 ++ [(0, 0)] := by
      rw [← Nat.add_assoc, trace]
      cases hs : trace A T (k + m) with
      | mk a w =>
        rw [hs] at hnone
        change a = none at hnone
        cases hnone
        rfl
    rw [he, List.length_append, List.length_singleton]
    omega

end LocallyLargestChainNode
end PlanarMapsGrowthFragmentations
