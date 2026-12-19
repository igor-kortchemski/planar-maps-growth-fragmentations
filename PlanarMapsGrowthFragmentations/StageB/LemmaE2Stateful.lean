/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaE2
public import PlanarMapsGrowthFragmentations.StageB.StatefulPeelingReplay

/-!
# Finite-horizon replay for stateful peeling

The explored state determines the earlier states of a deterministic replay. The ordered
perimeters and the oriented outcome then determine the policy's memory, allowing a replay
through any finite horizon by an algorithm on exposed maps.
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace StageB
namespace LemmaE2

open PeelingD2 WithHoles MartingaleNode StatefulPeeling PeelingAlgorithm Proposition3Finite

variable {σ : Type*} (P : Policy σ)

private noncomputable def instruction (T : Triangulation) (n : ℕ) : Option Position :=
  P.choose (P.run T n).2 ((P.run T n).1.holes.map List.length)

private lemma selected_eq (T : Triangulation) (n : ℕ) :
    P.selected (P.run T n).1 (P.run T n).2 =
      (instruction P T n).bind (atPosition (P.run T n).1) := rfl

private lemma run_succ_of_none {T : Triangulation} {n : ℕ}
    (h : P.selected (P.run T n).1 (P.run T n).2 = none) :
    P.run T (n + 1) = P.run T n := by
  rw [selected_eq] at h
  rw [Policy.run]
  cases hh : P.run T n with
  | mk H s =>
    simp only [instruction, hh] at h
    cases hp : P.choose s (H.holes.map List.length) with
    | none => simp [hp]
    | some p =>
      have hnone : atPosition H p = none := by simpa [hp] using h
      simp [hp, hnone]

private lemma run_eq_of_none {T : Triangulation} {n t : ℕ} (hnt : n ≤ t)
    (h : P.selected (P.run T n).1 (P.run T n).2 = none) :
    P.run T t = P.run T n := by
  induction t, hnt using Nat.le_induction with
  | base => rfl
  | succ t _ ih =>
    rw [run_succ_of_none P (show P.selected (P.run T t).1 (P.run T t).2 = none by
      rwa [ih]), ih]

private lemma memory_same {T U : Triangulation} {n : ℕ} (h : P.SameHistory T U n) :
    (P.run T n).2 = (P.run U n).2 := by
  induction n with
  | zero =>
    have hp := congrArg List.sum (same_perimeters (h 0 le_rfl))
    have hper : T.perimeter = U.perimeter := by
      simpa [Policy.run, start, length_boundary] using hp
    simp [Policy.run, hper]
  | succ i ih =>
    have hm := ih (fun j hj => h j (hj.trans (Nat.le_succ i)))
    obtain ⟨f, hf⟩ := h i (Nat.le_succ i)
    have hl := same_perimeters ⟨f, hf⟩
    cases hd : P.selected (P.run T i).1 (P.run T i).2 with
    | none =>
      have hu := P.selected_iso hf (P.run T i).2
      rw [hd, hm] at hu
      rw [run_succ_of_none P hd, run_succ_of_none P (by simpa using hu), hm]
    | some a =>
      obtain ⟨c, d⟩ := a
      obtain ⟨hc, hd'⟩ := P.selected_mem hd
      obtain ⟨p, hp, ha⟩ := Option.bind_eq_some_iff.mp ((selected_eq P T i) ▸ hd)
      have hpa : instruction P U i = some p := by simpa [instruction, ← hm, ← hl] using hp
      have hau := atPosition_iso hf p
      rw [ha] at hau
      have hdu : P.selected (P.run U i).1 (P.run U i).2 =
          some (c.map (across f), across f d) := by
        rw [selected_eq, hpa]
        exact hau
      have he := (same_peel_iff_event reachableRegions (P.run_reachable T i)
        (P.run_reachable U i) hf hc hd').mp
        (by rw [← P.run_succ_of_selected hd, ← P.run_succ_of_selected hdu]; exact h _ le_rfl)
      rw [Policy.run, Policy.run]
      unfold instruction at hp hpa
      cases ht : P.run T i with
      | mk H s =>
        cases hu : P.run U i with
        | mk J t =>
          simp only [ht, hu] at hm hl hp hpa ha hau
          simp [hpa, ha, hau, he, hm, hl]

private lemma next_none_of_stopTime_le (A : PeelingAlgorithm) {T : Triangulation} {n : ℕ}
    (h : A.stopTime T ≤ (n : WithTop ℕ)) : A.next T (A.explore T n) = none := by
  classical
  by_cases hex : ∃ j, A.next T (A.explore T j) = none
  · have he : A.stopTime T = (Nat.find hex : WithTop ℕ) := by
      unfold PeelingAlgorithm.stopTime firstTime
      rw [dite_eq_left hex]
      congr 2
    rw [he] at h
    have hh := Nat.find_spec hex
    have hle : Nat.find hex ≤ n := WithTop.coe_le_coe.mp h
    rw [explore_eq_of_next_none A hh hle]
    exact hh
  · simp [PeelingAlgorithm.stopTime, firstTime, hex] at h

private noncomputable def memoryAt (A : PeelingAlgorithm) (n : ℕ) {T : RootedMap}
    (H : WithHoles T) : Option σ := by
  classical
  exact if h : ∃ U : Triangulation, (A.explore U n).Same H then some (P.run h.choose n).2 else none

private noncomputable def extendReplay (A : PeelingAlgorithm) (n : ℕ) : PeelingAlgorithm where
  next T H := match memoryAt P A n H with
    | some s => (P.selected H s).map Prod.snd
    | none => A.next T H
  mem_hole := by
    intro T H d hd
    change (match memoryAt P A n H with
      | some s => (P.selected H s).map Prod.snd
      | none => A.next T H) = some d at hd
    split at hd
    · obtain ⟨⟨c, d'⟩, hs, rfl⟩ := Option.map_eq_some_iff.mp hd
      exact ⟨c, (P.selected_mem hs).1, (P.selected_mem hs).2⟩
    · exact A.mem_hole T H d hd
  next_eq := by
    classical
    intro T U H J f hH hJ hf
    have hs (W : Triangulation) : (A.explore W n).Same H ↔ (A.explore W n).Same J :=
      ⟨fun h => same_trans (valid_of_reachable (explore_reachable A W n)) h ⟨f, hf⟩,
        fun h => same_trans (valid_of_reachable (explore_reachable A W n)) h
          (same_symm (valid_of_reachable hH) (valid_of_reachable hJ) ⟨f, hf⟩)⟩
    have he : memoryAt P A n H = memoryAt P A n J := by
      let select (S : Triangulation → Prop) : Option σ :=
        if h : ∃ U, S U then some (P.run h.choose n).2 else none
      change select (fun W => (A.explore W n).Same H) =
        select (fun W => (A.explore W n).Same J)
      exact congrArg select (funext fun W => propext (hs W))
    change (match memoryAt P A n J with
      | some s => (P.selected J s).map Prod.snd
      | none => A.next U J) = (match memoryAt P A n H with
      | some s => (P.selected H s).map Prod.snd
      | none => A.next T H).map (across f)
    rw [← he]
    cases memoryAt P A n H with
    | none => exact A.next_eq T U H J f hH hJ hf
    | some s =>
      change (P.selected J s).map Prod.snd = ((P.selected H s).map Prod.snd).map (across f)
      rw [P.selected_iso hf]
      cases P.selected H s <;> rfl

private lemma extendReplay_next (A : PeelingAlgorithm) (n : ℕ)
    (hrun : ∀ T j, j ≤ n → A.explore T j = (P.run T j).1)
    (hnext : ∀ T j, j < n → A.next T (A.explore T j) =
      (P.selected (P.run T j).1 (P.run T j).2).map Prod.snd)
    (T : Triangulation) (j : ℕ) (hj : j ≤ n) :
    (extendReplay P A n).next T (A.explore T j) =
      (P.selected (P.run T j).1 (P.run T j).2).map Prod.snd := by
  classical
  change (match memoryAt P A n (A.explore T j) with
    | some s => (P.selected (A.explore T j) s).map Prod.snd
    | none => A.next T (A.explore T j)) = _
  unfold memoryAt
  split_ifs with h
  · let U := h.choose
    have hw : (A.explore U n).Same (A.explore T j) := h.choose_spec
    have hU := explore_eq_of_later_same A hj
      (same_symm (valid_of_reachable (explore_reachable A U n))
        (valid_of_reachable (explore_reachable A T j)) hw)
    have hsame : (A.explore U j).Same (A.explore T j) := by simpa only [hU] using hw
    have hmem : (P.run U j).2 = (P.run T j).2 := by
      apply memory_same P
      intro i hi
      have hh := explore_same_of_le reachableRegions A hsame i hi
      rwa [hrun U i (hi.trans hj), hrun T i (hi.trans hj)] at hh
    have hrunU : P.run U n = P.run U j := by
      rcases hj.eq_or_lt with rfl | hj'
      · rfl
      have heff := effective_time_eq A hw
      have hmin : min (n : WithTop ℕ) (A.stopTime U) ≤ (j : WithTop ℕ) :=
        heff.trans_le (min_le_left _ _)
      have hstop := (min_le_iff.mp hmin).resolve_left (not_le_of_gt (WithTop.coe_lt_coe.mpr hj'))
      have hnone := next_none_of_stopTime_le A hstop
      have hh := hnext U j hj'
      rw [hnone] at hh
      have hs : P.selected (P.run U j).1 (P.run U j).2 = none := by
        cases hh' : P.selected (P.run U j).1 (P.run U j).2 <;> simp_all
      exact run_eq_of_none P hj hs
    rw [hrunU, hmem, hrun T j hj]
  · have hj' : j < n := by
      by_contra!
      have he : n = j := by omega
      exact h ⟨T, by rw [he]; exact same_refl _⟩
    exact hnext T j hj'

/-- A deterministic peeling algorithm can replay every run of a given stateful policy
through a prescribed finite horizon. -/
theorem exists_algorithm_replay (n : ℕ) :
    ∃ A : PeelingAlgorithm, (∀ T j, j ≤ n → A.explore T j = (P.run T j).1) ∧
      ∀ T j, j < n → A.next T (A.explore T j) =
        (P.selected (P.run T j).1 (P.run T j).2).map Prod.snd := by
  induction n with
  | zero =>
    let A : PeelingAlgorithm := {
      next := fun _ _ => none
      mem_hole := by simp
      next_eq := by simp }
    refine ⟨A, ?_, fun _ _ hj => by omega⟩
    intro T j hj
    have he : j = 0 := by omega
    subst j
    rfl
  | succ n ih =>
    obtain ⟨A, hrun, hnext⟩ := ih
    let B := extendReplay P A n
    have he (T : Triangulation) (j : ℕ) (hj : j ≤ n + 1) :
        B.explore T j = (P.run T j).1 := by
      induction j with
      | zero => rfl
      | succ j ih =>
        have hj' : j ≤ n := by omega
        have hprev : B.explore T j = A.explore T j :=
          (ih (by omega)).trans (hrun T j hj').symm
        have hmove := extendReplay_next P A n hrun hnext T j hj'
        change B.next T (A.explore T j) = _ at hmove
        have hnB : B.next T (B.explore T j) =
            (P.selected (P.run T j).1 (P.run T j).2).map Prod.snd := by
          rw [hprev]
          exact hmove
        cases hs : P.selected (P.run T j).1 (P.run T j).2 with
        | none =>
          simp only [hs, Option.map_none] at hnB
          rw [explore_succ_of_stop B T j hnB, run_succ_of_none P hs]
          exact ih (by omega)
        | some a =>
          obtain ⟨c, d⟩ := a
          simp only [hs, Option.map_some] at hnB
          rw [explore_succ_of_next B T j hnB, P.run_succ_of_selected hs, ih (by omega)]
    refine ⟨B, he, fun T j hj => ?_⟩
    have h : B.explore T j = A.explore T j :=
      (he T j (by omega)).trans (hrun T j (by omega)).symm
    rw [h]
    exact extendReplay_next P A n hrun hnext T j (by omega)

/-- The many-small-holes event for the stateful policies used in Proposition 23. -/
def manySmallHolesPolicy (m : ℕ) (L : ℝ) : Set Triangulation :=
  {T | ∃ n : ℕ, (∀ j ≤ n, ∀ c ∈ (P.run T j).1.holes, c.length < m) ∧
      L ≤ LemmaE1.remainingMean (P.run T n).1}

/-- The many-small-holes bound holds uniformly over stateful policies and their memory types. -/
theorem uipt_manySmallHolesPolicy :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {σ : Type*} (P : Policy σ) (μ : Measure Triangulation), IsUIPT 1 μ →
        ∀ (m : ℕ), 1 ≤ m → ∀ L : ℝ,
          μ (manySmallHolesPolicy P m L) ≤
            ENNReal.ofReal (C * Real.exp (-c * L / (m : ℝ) ^ 2)) := by
  obtain ⟨c, C, hc, hC, hbound⟩ := uipt_manySmallHoles
  refine ⟨c, C, hc, hC, fun {σ} P μ hμ m hm L => ?_⟩
  let E (N : ℕ) := {T | ∃ n ≤ N, (∀ j ≤ n, ∀ c ∈ (P.run T j).1.holes, c.length < m) ∧
    L ≤ LemmaE1.remainingMean (P.run T n).1}
  have hE : manySmallHolesPolicy P m L = ⋃ N, E N := by
    ext T
    exact ⟨fun ⟨n, hn⟩ => mem_iUnion.mpr ⟨n, n, le_rfl, hn⟩, fun h => by
      obtain ⟨N, n, _, hn⟩ := mem_iUnion.mp h
      exact ⟨n, hn⟩⟩
  have hmE : Monotone E := by
    rintro n N h T ⟨j, hj, hj'⟩
    exact ⟨j, hj.trans h, hj'⟩
  rw [hE, hmE.measure_iUnion]
  apply iSup_le
  intro N
  obtain ⟨A, hA, _⟩ := exists_algorithm_replay P N
  refine (measure_mono (show E N ⊆ manySmallHoles A m L from ?_)).trans
    (hbound A μ hμ m hm L)
  rintro T ⟨n, hn, hsize, hL⟩
  refine ⟨n, fun j hj => ?_, ?_⟩
  · rw [hA T j (hj.trans hn)]
    exact hsize j hj
  · rw [hA T n hn]
    exact hL

end LemmaE2
end StageB
end PlanarMapsGrowthFragmentations
