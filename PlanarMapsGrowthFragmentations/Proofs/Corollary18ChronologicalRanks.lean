/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Twigs.CellSystemBirth
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Bounding the chronological labels needed to recover ranks

If the ranked birth perimeters at a large rank are below the birth cutoff, the entire
list of qualifying daughters has bounded length, regardless of their chronological order.
-/

@[expose] public section

open Filter Topology
open scoped Classical

namespace PlanarMapsGrowthFragmentations.Corollary18Node

open Twigs

/-- Daughters above the cutoff born during the first i peels of the twig. -/
noncomputable def chronologicalDaughtersBefore (A : PeelingAlgorithm) {T : Triangulation}
    (cutoff : ℝ) (x : ℕ × List T.Dart) (i : ℕ) : List (ℕ × List T.Dart) :=
  ((List.range i).filterMap (A.daughterAt T x)).filter
    fun y => decide (cutoff ≤ (y.2.length : ℝ))

/-- The daughters above the birth perimeter cutoff, listed in the mother's peeling order. -/
noncomputable def chronologicalDaughters (A : PeelingAlgorithm) {T : Triangulation}
    (cutoff : ℝ) (x : ℕ × List T.Dart) : List (ℕ × List T.Dart) :=
  chronologicalDaughtersBefore A cutoff x ((firstTime fun k => A.twigFrom T x k = none).untopD 0)

/-- If a qualifying daughter is born at peeling index i, her chronological index counts
the qualifying daughters born strictly before i. -/
theorem chronologicalDaughtersBefore_succ (A : PeelingAlgorithm) {T : Triangulation}
    (cutoff : ℝ) (x : ℕ × List T.Dart) (i : ℕ) :
    chronologicalDaughtersBefore A cutoff x (i + 1) =
      chronologicalDaughtersBefore A cutoff x i ++
        ((A.daughterAt T x i).filter fun z => decide (cutoff ≤ (z.2.length : ℝ))).toList := by
  unfold chronologicalDaughtersBefore
  rw [List.range_succ, List.filterMap_append, List.filter_append]
  cases h : A.daughterAt T x i <;> simp [h, Option.filter]
  split <;> simp_all

private theorem chronologicalDaughters_perm (A : PeelingAlgorithm) {T : Triangulation}
    (cutoff : ℝ) (x : ℕ × List T.Dart) :
    (chronologicalDaughters A cutoff x).Perm
      ((A.daughters T x).filter fun y => decide (cutoff ≤ (y.2.length : ℝ))) := by
  unfold chronologicalDaughters chronologicalDaughtersBefore PeelingAlgorithm.daughters
  apply List.Perm.filter
  exact (List.mergeSort_perm _ _).symm

/-- Each qualifying ranked daughter occurs in the chronological list with the same birth
cycle, including when several daughters have the same perimeter. -/
theorem mem_chronologicalDaughters_of_rank {A : PeelingAlgorithm} {T : Triangulation}
    {cutoff : ℝ} {x y : ℕ × List T.Dart} {j : ℕ}
    (hy : (A.daughters T x)[j]? = some y) (hlarge : cutoff ≤ (y.2.length : ℝ)) :
    y ∈ chronologicalDaughters A cutoff x :=
  (chronologicalDaughters_perm A cutoff x).mem_iff.mpr
    (List.mem_filter.mpr ⟨List.mem_of_getElem? hy, decide_eq_true hlarge⟩)

/-- A rank below the birth cutoff bounds the number of qualifying chronological labels. -/
theorem length_chronologicalDaughters_le {A : PeelingAlgorithm} {T : Triangulation}
    {cutoff : ℝ} {x : ℕ × List T.Dart} {K : ℕ}
    (hsmall : ∀ y, (A.daughters T x)[K]? = some y → (y.2.length : ℝ) < cutoff) :
    (chronologicalDaughters A cutoff x).length ≤ K := by
  let L := A.daughters T x
  have hp := chronologicalDaughters_perm A cutoff x
  rw [hp.length_eq]
  change (L.filter _).length ≤ K
  by_cases hk : K < L.length
  · have hs : L.Pairwise (fun a b => b.2.length ≤ a.2.length) := by
      unfold L PeelingAlgorithm.daughters
      apply List.Pairwise.imp (fun h => of_decide_eq_true h)
      apply List.pairwise_mergeSort
      · simp only [decide_eq_true_eq]
        exact fun _ _ _ hab hbc => hbc.trans hab
      · simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact fun _ _ => le_total _ _
    have hK := hsmall L[K] (getElem?_pos L K hk)
    have hdrop : ((L.drop K).filter (fun y => decide (cutoff ≤ (y.2.length : ℝ)))) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro y hy
      obtain ⟨i, hi, he⟩ := List.getElem_of_mem hy
      have hin : K + i < L.length := by
        simp only [List.length_drop] at hi
        omega
      have hval : L[K + i] = y := by simpa only [List.getElem_drop, Nat.add_comm] using he
      have hle : y.2.length ≤ L[K].2.length := by
        rw [← hval]
        cases i with
        | zero => simp
        | succ i => exact hs.rel_getElem_of_lt hk hin (by omega)
      exact fun hb => (not_le_of_gt (lt_of_le_of_lt (by exact_mod_cast hle) hK))
        (of_decide_eq_true hb)
    calc
      (L.filter _).length = ((L.take K).filter
          (fun y => decide (cutoff ≤ (y.2.length : ℝ)))).length := by
        have h := congrArg (List.filter (fun y => decide (cutoff ≤ (y.2.length : ℝ))))
          (List.take_append_drop K L)
        rw [List.filter_append, hdrop, List.append_nil] at h
        rw [h]
      _ ≤ (L.take K).length := List.length_filter_le ..
      _ ≤ K := List.length_take_le ..
  · exact (List.length_filter_le ..).trans (not_lt.mp hk)

/-- If the normalized value at a fixed size rank tends to a limit strictly below the
cutoff, the qualifying chronological labels eventually all have indices below that rank. -/
theorem eventually_length_chronologicalDaughters_le {A : PeelingAlgorithm}
    {T : ℕ → Triangulation} {x : (n : ℕ) → ℕ × List (T n).Dart} {p : ℕ → ℕ}
    {ε l : ℝ} {K : ℕ} (hε : l < ε) (hp : ∀ᶠ n in atTop, 0 < p n)
    (h : Tendsto (fun n =>
      ((((A.daughters (T n) (x n))[K]?).map (fun y => y.2.length)).getD 0 : ℝ) / p n)
      atTop (𝓝 l)) :
    ∀ᶠ n in atTop, (chronologicalDaughters A (ε * p n) (x n)).length ≤ K := by
  filter_upwards [hp, h.eventually (Iio_mem_nhds hε)] with n hpn hn
  apply length_chronologicalDaughters_le
  intro y hy
  change _ < ε at hn
  rw [hy, Option.map_some, Option.getD_some] at hn
  exact (div_lt_iff₀ (by exact_mod_cast hpn : (0 : ℝ) < p n)).mp hn

/-- When a ranked daughter qualifies and rank K is below the cutoff, its chronological
index is strictly below K. -/
theorem exists_lt_chronologicalIndex_of_rank {A : PeelingAlgorithm} {T : Triangulation}
    {cutoff : ℝ} {x y : ℕ × List T.Dart} {j K : ℕ}
    (hy : (A.daughters T x)[j]? = some y) (hlarge : cutoff ≤ (y.2.length : ℝ))
    (hsmall : ∀ z, (A.daughters T x)[K]? = some z → (z.2.length : ℝ) < cutoff) :
    ∃ k < K, (chronologicalDaughters A cutoff x)[k]? = some y := by
  obtain ⟨k, hk, hky⟩ := List.getElem_of_mem (mem_chronologicalDaughters_of_rank hy hlarge)
  exact ⟨k, hk.trans_le (length_chronologicalDaughters_le hsmall),
    (getElem?_pos (chronologicalDaughters A cutoff x) k hk).trans (congrArg some hky)⟩

/-- The initial cycle indexed by successive chronological ordinals above the cutoff. -/
noncomputable def chronologicalTwigStart (A : PeelingAlgorithm) (T : Triangulation)
    (cutoff : ℝ) : List ℕ → Option (ℕ × List T.Dart)
  | [] => some (0, T.boundary)
  | k :: w => (chronologicalTwigStart A T cutoff w).bind
      fun x => (chronologicalDaughters A cutoff x)[k]?

/-- A ranked word has a chronological representative with the same initial cycle as soon
as every daughter on its ancestral line qualifies and each mother has at most K qualifying
daughters. The whole word then uses chronological indices below K. -/
theorem exists_chronologicalTwigStart_of_rank {A : PeelingAlgorithm} {T : Triangulation}
    {cutoff : ℝ} {K : ℕ} {u : List ℕ} {y : ℕ × List T.Dart}
    (hy : A.twigStart T u = some y)
    (hlarge : ∀ {w j} {x z : ℕ × List T.Dart}, j :: w <:+ u →
      A.twigStart T w = some x → (A.daughters T x)[j]? = some z →
        cutoff ≤ (z.2.length : ℝ))
    (hsmall : ∀ {w j} {x z : ℕ × List T.Dart}, j :: w <:+ u →
      A.twigStart T w = some x → (A.daughters T x)[K]? = some z →
        (z.2.length : ℝ) < cutoff) :
    ∃ v, v.length = u.length ∧ (∀ k ∈ v, k < K) ∧
      chronologicalTwigStart A T cutoff v = some y := by
  induction u generalizing y with
  | nil => exact ⟨[], rfl, by simp, hy⟩
  | cons j u ih =>
    cases hx : A.twigStart T u with
    | none => simp [PeelingAlgorithm.twigStart, hx] at hy
    | some x =>
      have hj : (A.daughters T x)[j]? = some y := by simpa [PeelingAlgorithm.twigStart, hx]
        using hy
      have hsu : u <:+ j :: u := ⟨[j], rfl⟩
      have hself : j :: u <:+ j :: u := ⟨[], rfl⟩
      obtain ⟨v, hvl, hvK, hv⟩ :=
        ih hx (fun hw => hlarge (hw.trans hsu)) (fun hw => hsmall (hw.trans hsu))
      obtain ⟨k, hk, hky⟩ := exists_lt_chronologicalIndex_of_rank hj
        (hlarge hself hx hj) (fun z hz => hsmall hself hx hz)
      refine ⟨k :: v, by simp [hvl], ?_, by simp [chronologicalTwigStart, hv, hky]⟩
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact hk
      · exact hvK l hl

/-- Two descriptions with the same initial cycle enumerate the same subsequent cycles. -/
theorem cycle_eq_of_chronologicalTwigStart {A : PeelingAlgorithm} {T : Triangulation}
    {cutoff : ℝ} {u v : List ℕ}
    (h : chronologicalTwigStart A T cutoff v = A.twigStart T u) (k : ℕ) :
    (((chronologicalTwigStart A T cutoff v).bind fun x => A.twigFrom T x k).map Prod.snd).getD [] =
      A.cycle T u k := by
  rw [h]
  rfl

end PlanarMapsGrowthFragmentations.Corollary18Node
