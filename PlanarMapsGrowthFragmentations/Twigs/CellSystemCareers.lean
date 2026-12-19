/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Twigs.CellSystemMapFit

/-!
# Reading twig careers from finite peel trees
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

open Twigs

/-- The continuing twig at the next peel. -/
def PeelTree.next : PeelTree → Option PeelTree
  | .close _ => none
  | .grow _ s | .split _ s _ => some s

/-- The daughter born on this peel. -/
def PeelTree.daughter : PeelTree → Option PeelTree
  | .split _ _ t => some t
  | _ => none

/-- The still unpeeled subtree at the given step within the twig. -/
def PeelTree.atStep (s : Option PeelTree) : ℕ → Option PeelTree
  | 0 => s
  | k + 1 => (atStep s k).bind PeelTree.next

/-- The marked career read from a finite tree, with zeros after its last peel. -/
def PeelTree.career (s : Option PeelTree) (k : ℕ) : ℕ × ℕ :=
  let t := atStep s k
  ((t.map PeelTree.size).getD 0,
    ((t.bind PeelTree.daughter).map PeelTree.size).getD 0)

/-- Length of the twig in peels. -/
def PeelTree.duration : PeelTree → ℕ
  | .close _ => 1
  | .grow _ s | .split _ s _ => s.duration + 1

/-- Daughters of the twig in chronological order. -/
def PeelTree.daughters : PeelTree → List PeelTree
  | .close _ => []
  | .grow _ s => s.daughters
  | .split _ s t => t :: s.daughters

/-- Daughters of the twig, ranked by perimeter and then by chronological order. -/
def PeelTree.ranked : PeelTree → List PeelTree :=
  fun s => s.daughters.mergeSort fun t u => u.size ≤ t.size

private theorem next_fits {A : PeelingAlgorithm} {T : Triangulation}
    {s : PeelTree} {x : ℕ × List T.Dart} (h : s.Fits A T x) :
    Option.Rel (PeelTree.Fits A T) s.next (A.children T x)[0]? := by
  cases s with
  | close p => simp [PeelTree.next, h.2, Option.rel_none_none]
  | grow p t =>
    obtain ⟨_, y, hy, ht⟩ := h
    simpa [PeelTree.next, hy, Option.rel_some_some] using ht
  | split p t d =>
    obtain ⟨_, y, z, hy, ht, _⟩ := h
    simpa [PeelTree.next, hy, Option.rel_some_some] using ht

private theorem daughter_fits {A : PeelingAlgorithm} {T : Triangulation}
    {s : PeelTree} {x : ℕ × List T.Dart} (h : s.Fits A T x) :
    Option.Rel (PeelTree.Fits A T) s.daughter (A.children T x)[1]? := by
  cases s with
  | close p => simp [PeelTree.daughter, h.2, Option.rel_none_none]
  | grow p t =>
    obtain ⟨_, y, hy, _⟩ := h
    simp [PeelTree.daughter, hy, Option.rel_none_none]
  | split p t d =>
    obtain ⟨_, y, z, hy, _, hd⟩ := h
    simpa [PeelTree.daughter, hy, Option.rel_some_some] using hd

private theorem rel_bind {α β γ δ : Type*} {R : α → β → Prop} {S : γ → δ → Prop}
    {x : Option α} {y : Option β} {f : α → Option γ} {g : β → Option δ}
    (h : Option.Rel R x y) (hf : ∀ a b, R a b → Option.Rel S (f a) (g b)) :
    Option.Rel S (x.bind f) (y.bind g) := by
  cases h with
  | none => exact Option.Rel.none
  | some h => exact hf _ _ h

/-- The subtree at a twig step fits the corresponding cycle of a fitting map tree. -/
theorem atStep_fits {A : PeelingAlgorithm} {T : Triangulation} {s : PeelTree}
    {x : ℕ × List T.Dart} (h : s.Fits A T x) (k : ℕ) :
    Option.Rel (PeelTree.Fits A T) (PeelTree.atStep (some s) k) (A.twigFrom T x k) := by
  induction k with
  | zero => exact Option.Rel.some h
  | succ k ih =>
    rw [PeelTree.atStep, twigFrom_succ]
    exact rel_bind ih (fun _ _ => next_fits)

private theorem option_map_size {A : PeelingAlgorithm} {T : Triangulation}
    {w : Option PeelTree} {y : Option (ℕ × List T.Dart)} (h : Option.Rel (PeelTree.Fits A T) w y) :
    (w.map PeelTree.size).getD 0 = (y.map fun z => z.2.length).getD 0 := by
  cases h with
  | none => rfl
  | some h => exact PeelTree.size_eq_of_fits h

/-- The fitted tree reads the marked career of the map twig. -/
theorem career_of_fits {A : PeelingAlgorithm} {T : Triangulation} {s : PeelTree}
    {x : ℕ × List T.Dart} (h : s.Fits A T x) (k : ℕ) :
    PeelTree.career (some s) k =
      (((A.twigFrom T x k).map fun z => z.2.length).getD 0,
       ((A.daughterAt T x k).map fun z => z.2.length).getD 0) := by
  have ht := atStep_fits h k
  refine Prod.ext (option_map_size ht) ?_
  unfold PeelTree.career PeelingAlgorithm.daughterAt
  apply option_map_size (A := A)
  exact rel_bind ht (fun _ _ => daughter_fits)

private theorem twigFrom_shift {A : PeelingAlgorithm} {T : Triangulation}
    {x y : ℕ × List T.Dart} (h : (A.children T x)[0]? = some y) (k : ℕ) :
    A.twigFrom T x (k + 1) = A.twigFrom T y k := by
  induction k with
  | zero => simpa [PeelingAlgorithm.twigFrom] using h
  | succ k ih => rw [twigFrom_succ, ih, twigFrom_succ]

private theorem daughterAt_shift {A : PeelingAlgorithm} {T : Triangulation}
    {x y : ℕ × List T.Dart} (h : (A.children T x)[0]? = some y) (k : ℕ) :
    A.daughterAt T x (k + 1) = A.daughterAt T y k := by
  simp only [PeelingAlgorithm.daughterAt, twigFrom_shift h]

private theorem twigFrom_close {A : PeelingAlgorithm} {T : Triangulation}
    {x : ℕ × List T.Dart} (h : A.children T x = []) (k : ℕ) :
    A.twigFrom T x (k + 1) = none :=
  twigFrom_none_of_le (k := 1) (by simp [PeelingAlgorithm.twigFrom, h]) (by omega)

private theorem twigFrom_none_iff {A : PeelingAlgorithm} {T : Triangulation}
    {s : PeelTree} {x : ℕ × List T.Dart} (h : s.Fits A T x) (k : ℕ) :
    A.twigFrom T x k = none ↔ s.duration ≤ k := by
  induction s generalizing x k with
  | close p =>
    cases k with
    | zero => simp [PeelTree.duration, PeelingAlgorithm.twigFrom]
    | succ k => simp [PeelTree.duration, twigFrom_close h.2]
  | grow p s ih =>
    obtain ⟨_, y, hy, hs⟩ := h
    cases k with
    | zero => simp [PeelTree.duration, PeelingAlgorithm.twigFrom]
    | succ k =>
      rw [twigFrom_shift (y := y) (by simp [hy]), PeelTree.duration, Nat.succ_le_succ_iff]
      exact ih hs k
  | split p s t ih _ =>
    obtain ⟨_, y, z, hy, hs, _⟩ := h
    cases k with
    | zero => simp [PeelTree.duration, PeelingAlgorithm.twigFrom]
    | succ k =>
      rw [twigFrom_shift (y := y) (by simp [hy]), PeelTree.duration, Nat.succ_le_succ_iff]
      exact ih hs k

private theorem daughterChronological_fits {A : PeelingAlgorithm} {T : Triangulation}
    {s : PeelTree} {x : ℕ × List T.Dart} (h : s.Fits A T x) :
    List.Forall₂ (PeelTree.Fits A T) s.daughters
      ((List.range s.duration).filterMap (A.daughterAt T x)) := by
  induction s generalizing x with
  | close p =>
    simp [PeelTree.daughters, PeelTree.duration, List.range_succ_eq_map,
      PeelingAlgorithm.daughterAt, PeelingAlgorithm.twigFrom, h.2]
  | grow p s ih =>
    obtain ⟨_, y, hy, hs⟩ := h
    have hshift := daughterAt_shift (A := A) (T := T) (x := x) (y := y) (by simp [hy])
    simpa [PeelTree.daughters, PeelTree.duration, List.range_succ_eq_map,
      List.filterMap_map, Function.comp_def, hshift,
      show A.daughterAt T x 0 = none by simp [PeelingAlgorithm.daughterAt,
        PeelingAlgorithm.twigFrom, hy]] using ih hs
  | split p s t ih _ =>
    obtain ⟨_, y, z, hy, hs, ht⟩ := h
    have hshift := daughterAt_shift (A := A) (T := T) (x := x) (y := y) (by simp [hy])
    simpa [PeelTree.daughters, PeelTree.duration, List.range_succ_eq_map,
      List.filterMap_map, Function.comp_def, hshift,
      show A.daughterAt T x 0 = some z by simp [PeelingAlgorithm.daughterAt,
        PeelingAlgorithm.twigFrom, hy]] using List.Forall₂.cons ht (ih hs)

private theorem rel_mergeSort {α β : Type*} {R : α → β → Prop}
    {f : α → α → Bool} {g : β → β → Bool}
    (hcmp : ∀ a b a' b', R a b → R a' b' → f a a' = g b b')
    {l : List α} {r : List β} (h : List.Forall₂ R l r) :
    List.Forall₂ R (l.mergeSort f) (r.mergeSort g) := by
  have he : ∃ t : List (α × β), t.map Prod.fst = l ∧ t.map Prod.snd = r ∧
      ∀ p ∈ t, R p.1 p.2 := by
    induction h with
    | nil => exact ⟨[], rfl, rfl, by simp⟩
    | @cons a b _ _ h _ ih =>
      obtain ⟨t, rfl, rfl, ht⟩ := ih
      exact ⟨(a, b) :: t, rfl, rfl, by simpa using And.intro h ht⟩
  obtain ⟨t, rfl, rfl, ht⟩ := he
  let cmp (a b : α × β) := f a.1 b.1
  have hl := List.map_mergeSort (r := cmp) (s := f) (f := Prod.fst) (l := t)
    (fun _ _ _ _ => rfl)
  have hr := List.map_mergeSort (r := cmp) (s := g) (f := Prod.snd) (l := t)
    (fun a ha b hb => hcmp _ _ _ _ (ht a ha) (ht b hb))
  rw [← hl, ← hr]
  simp only [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  generalize he : t.mergeSort cmp = v
  have hv : ∀ p ∈ v, R p.1 p.2 := fun p hp => ht p (List.mem_mergeSort.mp (by rwa [he]))
  clear he hl hr ht h cmp t
  induction v with
  | nil => exact List.Forall₂.nil
  | cons p v ih =>
    exact List.Forall₂.cons (hv p (by simp)) (ih fun q hq => hv q (by simp [hq]))

/-- The ranked daughter trees fit the ranked daughters in the map. -/
theorem daughterRanked_fits {A : PeelingAlgorithm} {T : Triangulation}
    {s : PeelTree} {x : ℕ × List T.Dart} (h : s.Fits A T x) :
    List.Forall₂ (PeelTree.Fits A T) s.ranked (A.daughters T x) := by
  have he : firstTime (fun k => A.twigFrom T x k = none) = s.duration := by
    let P (k : ℕ) := A.twigFrom T x k = none
    let _ : DecidablePred P := Classical.decPred P
    have hp : ∃ k, P k := ⟨s.duration, (twigFrom_none_iff h s.duration).mpr le_rfl⟩
    have hf : Nat.find hp = s.duration :=
      (Nat.find_eq_iff hp).mpr ⟨(twigFrom_none_iff h _).mpr le_rfl, fun k hk hP =>
        (not_le_of_gt hk) ((twigFrom_none_iff h k).mp hP)⟩
    unfold firstTime
    rw [dite_eq_left hp]
    exact congrArg (fun k : ℕ => (k : WithTop ℕ)) hf
  rw [PeelTree.ranked, PeelingAlgorithm.daughters, he]
  exact rel_mergeSort
    (fun a b c d hab hcd => by rw [PeelTree.size_eq_of_fits hab, PeelTree.size_eq_of_fits hcd])
    (daughterChronological_fits h)


/-- Find the twig root with the given ranked Ulam address in a finite peel tree. -/
def PeelTree.twigRoot (s : PeelTree) : Ulam → Option PeelTree
  | [] => some s
  | j :: u => (twigRoot s u).bind fun t => t.ranked[j]?

/-- All marked twig careers decoded from the finite tree. -/
def PeelTree.careers (s : PeelTree) (u : Ulam) (k : ℕ) : ℕ × ℕ :=
  PeelTree.career (s.twigRoot u) k

private theorem rel_getElem? {α β : Type*} {R : α → β → Prop}
    {l : List α} {r : List β} (h : List.Forall₂ R l r) (j : ℕ) :
    Option.Rel R l[j]? r[j]? := by
  induction h generalizing j with
  | nil => simp [Option.rel_none_none]
  | cons h ht ih =>
    cases j with
    | zero => exact Option.Rel.some h
    | succ j => exact ih j

/-- At every ranked address, the decoded twig root fits the map's twig root. -/
theorem twigRoot_fits {A : PeelingAlgorithm} {T : Triangulation} {s : PeelTree}
    (h : s.Fits A T (0, T.boundary)) (u : Ulam) :
    Option.Rel (PeelTree.Fits A T) (s.twigRoot u) (A.twigStart T u) := by
  induction u with
  | nil => exact Option.Rel.some h
  | cons j u ih =>
    rw [PeelTree.twigRoot, PeelingAlgorithm.twigStart]
    exact rel_bind ih (fun _ _ h => rel_getElem? (daughterRanked_fits h) j)

/-- Reading the careers of a fitted tree gives the perimeters and marks of every map twig. -/
theorem careers_of_fits {A : PeelingAlgorithm} {T : Triangulation} {s : PeelTree}
    (h : s.Fits A T (0, T.boundary)) (u : Ulam) (k : ℕ) :
    s.careers u k = ((A.cycle T u k).length, A.daughterSize T u k) := by
  have H (v : Option PeelTree) (x : Option (ℕ × List T.Dart))
      (hv : Option.Rel (PeelTree.Fits A T) v x) :
      PeelTree.career v k =
        ((((x.bind fun y => A.twigFrom T y k).map Prod.snd).getD []).length,
         ((x.bind fun y => A.daughterAt T y k).map fun z => z.2.length).getD 0) := by
    cases hv with
    | none =>
      have he : PeelTree.atStep none k = none := by
        induction k <;> simp_all [PeelTree.atStep]
      simp [PeelTree.career, he]
    | some hv =>
      rw [career_of_fits hv k]
      simp only [Option.bind_some, Prod.mk.injEq, and_true]
      cases A.twigFrom T _ k <;> rfl
  exact H _ _ (twigRoot_fits h u)


end Lemma17Node
end PlanarMapsGrowthFragmentations
