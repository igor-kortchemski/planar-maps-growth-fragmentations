/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Data.Nat.Pairing
public import PlanarMapsGrowthFragmentations.Twigs.CellSystemSupport

/-!
# Complete ranked careers determine the finite peel tree
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

private def code : PeelTree → ℕ
  | .close p => Nat.pair 0 p
  | .grow p s => Nat.pair 1 (Nat.pair p (code s))
  | .split p s t => Nat.pair 2 (Nat.pair p (Nat.pair (code s) (code t)))

private theorem code_injective : Function.Injective code := by
  intro s
  induction s with
  | close p => intro t; cases t <;> simp [code, Nat.pair_eq_pair]
  | grow p s ih =>
    intro t
    have he (v : PeelTree) : code s = code v ↔ s = v := ⟨fun h => ih h, congrArg code⟩
    cases t <;> simp [code, Nat.pair_eq_pair, he]
  | split p s t ih₁ ih₂ =>
    intro q
    have he₁ (v : PeelTree) : code s = code v ↔ s = v := ⟨fun h => ih₁ h, congrArg code⟩
    have he₂ (v : PeelTree) : code t = code v ↔ t = v := ⟨fun h => ih₂ h, congrArg code⟩
    cases q <;> simp [code, Nat.pair_eq_pair, he₁, he₂]

instance : Countable PeelTree := Function.Injective.countable code_injective

private theorem PeelTree.positive_of_mem_ranked {s t : PeelTree} (hs : s.Positive)
    (ht : t ∈ s.ranked) : t.Positive := by
  have hm := List.mem_mergeSort.mp ht
  clear ht
  induction s with
  | close p => simp [PeelTree.daughters] at hm
  | grow p s ih => exact ih hs.2 hm
  | split p s d ih _ =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hs.2.2
    · exact ih hs.2.1 hm

private theorem PeelTree.rootMark_eq_career (s : PeelTree) :
    s.rootMark = ((PeelTree.career (some s) 1).1, (PeelTree.career (some s) 0).2) := by
  cases s <;> rfl

private theorem leftTwig_data {s t : PeelTree} (hs : s.Positive) (ht : t.Positive)
    (h : PeelTree.career (some s) = PeelTree.career (some t)) :
    List.Forall₂ (fun d e : PeelTree => d.size = e.size) s.daughters t.daughters ∧
      (s.daughters = t.daughters → s = t) := by
  induction s generalizing t
  all_goals
    have hsize := congrArg (fun w : ℕ → ℕ × ℕ => (w 0).1) h
    have hmark := congrArg (fun w : ℕ → ℕ × ℕ => ((w 1).1, (w 0).2)) h
    simp only [← PeelTree.rootMark_eq_career] at hmark
    have hsp := PeelTree.positiveChildren_of_positive hs
    have htp := PeelTree.positiveChildren_of_positive ht
  case close p =>
    cases t <;> simp only [PeelTree.rootMark, Prod.mk.injEq, PeelTree.positiveChildren] at hmark htp
    · exact ⟨List.Forall₂.nil, fun _ => congrArg PeelTree.close hsize⟩
    · omega
    · omega
  case grow p s ih =>
    cases t with
    | close q =>
      simp only [PeelTree.rootMark, Prod.mk.injEq] at hmark
      simp only [PeelTree.positiveChildren] at hsp
      omega
    | grow q t =>
      have hc : PeelTree.career (some s) = PeelTree.career (some t) := by
        funext k
        simpa only [PeelTree.career_succ, Option.bind_some, PeelTree.next] using congrFun h (k + 1)
      have hd := ih hs.2 ht.2 hc
      exact ⟨hd.1, fun h => congrArg₂ PeelTree.grow hsize (hd.2 h)⟩
    | split q t d =>
      simp only [PeelTree.rootMark, Prod.mk.injEq] at hmark
      simp only [PeelTree.positiveChildren] at htp
      omega
  case split p s d ih _ =>
    cases t with
    | close q =>
      simp only [PeelTree.rootMark, Prod.mk.injEq] at hmark
      simp only [PeelTree.positiveChildren] at hsp
      omega
    | grow q t =>
      simp only [PeelTree.rootMark, Prod.mk.injEq] at hmark
      simp only [PeelTree.positiveChildren] at hsp
      omega
    | split q t e =>
      have hc : PeelTree.career (some s) = PeelTree.career (some t) := by
        funext k
        simpa only [PeelTree.career_succ, Option.bind_some, PeelTree.next] using congrFun h (k + 1)
      have hd := ih hs.2.1 ht.2.1 hc
      refine ⟨List.Forall₂.cons (congrArg Prod.snd hmark) hd.1, ?_⟩
      intro he
      obtain ⟨he₁, he₂⟩ := List.cons.inj he
      have hst := hd.2 he₂
      change p = q at hsize
      rw [hsize, hst, he₁]

private theorem eq_of_ranked_eq {s t : PeelTree}
    (hk : List.Forall₂ (fun d e : PeelTree => d.size = e.size) s.daughters t.daughters)
    (hr : s.ranked = t.ranked) : s.daughters = t.daughters := by
  have hp : ∃ q : List (PeelTree × PeelTree), q.map Prod.fst = s.daughters ∧
      q.map Prod.snd = t.daughters ∧ ∀ z ∈ q, z.1.size = z.2.size := by
    clear hr
    generalize h₁ : s.daughters = l at hk ⊢
    generalize h₂ : t.daughters = r at hk ⊢
    clear h₁ h₂
    induction hk with
    | nil => exact ⟨[], rfl, rfl, by simp⟩
    | @cons a b l r hab _ ih =>
      obtain ⟨q, rfl, rfl, hq⟩ := ih
      exact ⟨(a, b) :: q, rfl, rfl, by simpa using And.intro hab hq⟩
  obtain ⟨q, hs, ht, hq⟩ := hp
  let cmp (a b : PeelTree × PeelTree) : Bool := decide (b.1.size ≤ a.1.size)
  let cmp' (a b : PeelTree) : Bool := decide (b.size ≤ a.size)
  have hl := List.map_mergeSort (r := cmp) (s := cmp') (f := Prod.fst) (l := q)
    (fun _ _ _ _ => rfl)
  have hg := List.map_mergeSort (r := cmp) (s := cmp') (f := Prod.snd) (l := q)
    (fun a ha b hb => by simp [cmp, cmp', hq a ha, hq b hb])
  rw [← hs, ← ht]
  have hsort : (q.mergeSort cmp).map Prod.fst = (q.mergeSort cmp).map Prod.snd := by
    rw [hl, hg, hs, ht]
    exact hr
  have H (l : List (PeelTree × PeelTree)) :
      l.map Prod.fst = l.map Prod.snd ↔ ∀ z ∈ l, z.1 = z.2 := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]
  exact (H q).mpr fun a ha => (H _).mp hsort a (List.mem_mergeSort.mpr ha)

/-- For positive trees, the full family of marked careers determines the peel tree. -/
theorem PeelTree.careers_injective {s t : PeelTree} (hs : s.Positive) (ht : t.Positive)
    (h : s.careers = t.careers) : s = t := by
  have hleft := leftTwig_data hs ht (congrFun h [])
  apply hleft.2
  apply eq_of_ranked_eq hleft.1
  apply List.ext_getElem?
  intro j
  have H (u : Ulam) : PeelTree.career (s.twigRoot (u ++ [j])) =
      PeelTree.career (t.twigRoot (u ++ [j])) := congrFun h (u ++ [j])
  simp only [twigRoot_append] at H
  cases hsj : s.ranked[j]? with
  | none =>
    cases htj : t.ranked[j]? with
    | none => rfl
    | some b =>
      have hb := t.positive_of_mem_ranked ht (List.mem_of_getElem? htj)
      have hzero := congrArg (fun w : ℕ → ℕ × ℕ => (w 0).1) (H [])
      simp only [hsj, htj, Option.bind_none, Option.bind_some, twigRoot, career_none,
        career_start] at hzero
      exact (hb.size_pos.ne' hzero.symm).elim
  | some a =>
    have hsa := List.mem_of_getElem? hsj
    have ha := s.positive_of_mem_ranked hs hsa
    cases htj : t.ranked[j]? with
    | none =>
      have hzero := congrArg (fun w : ℕ → ℕ × ℕ => (w 0).1) (H [])
      simp only [hsj, htj, Option.bind_none, Option.bind_some, twigRoot, career_none,
        career_start] at hzero
      exact (ha.size_pos.ne' hzero).elim
    | some b =>
      have hb := t.positive_of_mem_ranked ht (List.mem_of_getElem? htj)
      congr 1
      apply careers_injective ha hb
      funext u
      change PeelTree.career (a.twigRoot u) = PeelTree.career (b.twigRoot u)
      simpa only [hsj, htj, Option.bind_some] using H u
termination_by s.peels
decreasing_by exact peels_lt_of_mem_ranked hsa

end Lemma17Node
end PlanarMapsGrowthFragmentations
