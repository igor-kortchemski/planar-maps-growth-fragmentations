/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFPhaseOne

/-!
# Phase-two contour guards and layer accounting
-/

@[expose] public section

open scoped Classical List

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open StatefulPeeling PeelingD2 Proposition3Finite

/-- The active labels and the inactive labels partition the contour. -/
theorem active_add_inactive (l : List Label) :
    l.countP Label.active + l.count .inactive = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.countP_cons, List.count_cons, List.length_cons]
    cases a
    · change t.countP Label.active + 0 + (t.count Label.inactive + 1) = _
      omega
    · change t.countP Label.active + 1 + (t.count Label.inactive + 0) = _
      omega
    · change t.countP Label.active + 1 + (t.count Label.inactive + 0) = _
      omega

/-- The active-count loss is no larger than the perimeter loss on the finite
cycle, including steps crossing the distinguished contour index. -/
theorem finiteCycle_active_displacement {s : IntervalState} {j : ℕ} (hj : j < s.labels.length)
    {e : OrientedJump} (he : e = .grow ∨ 2 * e.loss + 1 < s.labels.length) :
    let t := s.advance (s.hole, j) (finiteIntervalEvent s.labels.length e)
    (s.labels.countP Label.active : ℤ) + jumpIncrement e ≤ t.labels.countP Label.active := by
  have hn : s.labels.rotate j ≠ [] :=
    fun h => (List.rotate_eq_nil_iff.mp h ▸ hj).not_ge (Nat.zero_le _)
  obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hn
  have hh := finiteInterval_length (pos := (s.hole, j)) hl he
  have hi := finiteCycle_inactive_count (pos := (s.hole, j)) hl he
  have h₁ := active_add_inactive s.labels
  have h₂ := active_add_inactive
    (s.advance (s.hole, j) (finiteIntervalEvent s.labels.length e)).labels
  dsimp only
  omega

private theorem active_eq_high_of_no_low {l : List Label} (h : Label.low ∉ l) :
    l.countP Label.active = l.count Label.high := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ht : Label.low ∉ t := fun ht => h (List.mem_cons_of_mem _ ht)
    have ha : a ≠ Label.low := fun he => h (he ▸ List.mem_cons_self)
    rw [List.countP_cons, List.count_cons, ih ht]
    cases a
    · rfl
    · exact False.elim (ha rfl)
    · rfl

private theorem finish_clock_account (s : IntervalState) :
    ((finishLayer s).depth = s.depth ∧
      (finishLayer s).labels.count .high = s.labels.count .high) ∨
    ((finishLayer s).depth = s.depth + 1 ∧ (finishLayer s).labels.count .high = 0 ∧
      (finishLayer s).labels.countP Label.active = s.labels.count .high) := by
  unfold finishLayer
  split
  · exact Or.inl ⟨rfl, rfl⟩
  · rename_i h
    refine Or.inr ⟨rfl, ?_, ?_⟩
    · change (s.labels.map _).count Label.high = 0
      apply List.count_eq_zero_of_not_mem
      rintro hm
      obtain ⟨a, _, ha⟩ := List.mem_map.mp hm
      cases a <;> contradiction
    · change (s.labels.map _).countP Label.active = _
      rw [List.countP_map]
      have he (a : Label) : Label.active (if a = .high then .low else a) = a.active := by
        cases a <;> rfl
      simp only [Function.comp_def, he]
      exact active_eq_high_of_no_low h


private theorem retain_high_le (labels : List Label) (j : ℕ) :
    (retainOrActivate labels j).count .high ≤ labels.count .high + 1 := by
  unfold retainOrActivate
  split
  · omega
  · by_cases h : j < labels.length
    · rw [List.count_set h]
      change _ - _ + 1 ≤ _
      omega
    · rw [List.set_eq_of_length_le (Nat.le_of_not_gt h)]
      omega

private theorem head_take_high (a : Label) (t : List Label) (i : ℕ) :
    ((t.drop i).headD a :: t.take i).count .high ≤ (a :: t).count .high := by
  cases h : t.drop i with
  | nil => exact ((List.take_sublist i t).cons_cons a).count_le _
  | cons b r =>
    have hh := congrArg (List.count Label.high) (List.take_append_drop i t)
    rw [h] at hh
    simp only [List.count_append, List.count_cons, List.headD_cons] at hh ⊢
    omega

private theorem clock_account_of_raw (s raw : IntervalState)
    (hd : raw.depth = s.depth) (hh : raw.labels.count .high ≤ s.labels.count .high + 1) :
    ((finishLayer raw).depth = s.depth ∧
      (finishLayer raw).labels.count .high ≤ s.labels.count .high + 1) ∨
    ((finishLayer raw).depth = s.depth + 1 ∧ (finishLayer raw).labels.count .high = 0 ∧
      (finishLayer raw).labels.countP Label.active ≤ s.labels.count .high + 1) := by
  rcases finish_clock_account raw with ⟨h, hf⟩ | ⟨h, hzero, hf⟩
  · exact Or.inl ⟨h.trans hd, hf.trans_le hh⟩
  · exact Or.inr ⟨by rwa [hd] at h, hzero, hf.trans_le hh⟩

/-- A continuing peel creates at most one high label. At a layer transition
all active labels come from the high labels accumulated before promotion. -/
theorem finiteCycle_clock_account {s : IntervalState} {j : ℕ} (hj : j < s.labels.length)
    (e : OrientedJump) :
    let t := s.advance (s.hole, j) (finiteIntervalEvent s.labels.length e)
    (t.depth = s.depth ∧ t.labels.count .high ≤ s.labels.count .high + 1) ∨
    (t.depth = s.depth + 1 ∧ t.labels.count .high = 0 ∧
      t.labels.countP Label.active ≤ s.labels.count .high + 1) := by
  have hn : s.labels.rotate j ≠ [] :=
    fun h => (List.rotate_eq_nil_iff.mp h ▸ hj).not_ge (Nat.zero_le _)
  obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hn
  have hc := (List.rotate_perm s.labels j).count_eq Label.high
  rw [hl] at hc
  have split_account (k : ℕ) :
      let t := s.advance (s.hole, j) (.split k)
      (t.depth = s.depth ∧ t.labels.count .high ≤ s.labels.count .high + 1) ∨
      (t.depth = s.depth + 1 ∧ t.labels.count .high = 0 ∧
        t.labels.countP Label.active ≤ s.labels.count .high + 1) := by
    unfold IntervalState.advance
    rw [hl]
    dsimp only
    split
    · refine clock_account_of_raw s _ ?_ ?_
      · rfl
      · exact (retain_high_le _ _).trans
          (Nat.add_le_add_right ((head_take_high _ _ _).trans_eq hc) _)
    · refine clock_account_of_raw s _ ?_ ?_
      · rfl
      · exact (retain_high_le _ _).trans (Nat.add_le_add_right
          ((((List.drop_sublist k l).cons_cons a).count_le _).trans_eq hc) _)
  cases e with
  | left k => exact split_account _
  | right k => exact split_account _
  | grow =>
    unfold IntervalState.advance finiteIntervalEvent
    rw [hl]
    dsimp only
    refine clock_account_of_raw s _ ?_ ?_
    · rfl
    · simp only [List.count_cons] at hc ⊢
      have hh : ((Label.high == Label.high) = true) := rfl
      rw [ite_eq_left hh]
      omega

/-- Each peel supplies one unit towards the current layer. Completing a layer
uses at least the lower bound on the retained active length. -/
theorem finiteCycle_clock_progress {s : IntervalState} {j A : ℕ} (hj : j < s.labels.length)
    {e : OrientedJump}
    (hA : A ≤ (s.advance (s.hole, j) (finiteIntervalEvent s.labels.length e)).labels.countP
      Label.active) :
    let t := s.advance (s.hole, j) (finiteIntervalEvent s.labels.length e)
    A * t.depth + t.labels.count .high ≤ A * s.depth + s.labels.count .high + 1 := by
  dsimp only
  rcases finiteCycle_clock_account hj e with ⟨h, hh⟩ | ⟨h, hzero, hh⟩
  · rw [h]
    omega
  · rw [h, hzero, Nat.mul_succ]
    omega

/-- The phase-two orientation rule prefers the forward window when it is wholly
active. Its opposite is used when the forward window is incomplete. -/
def phaseTwoRight (s : IntervalState) (j scale : ℕ) : Bool :=
  (((s.labels.rotate j).drop 1).take (2 * scale ^ 2)).all Label.active

/-- When the active arc is long enough, the orientation prescribed by the finite
contour marks every jump in the target range. -/
theorem activeSideIndex_of_target {s : IntervalState} {flags : List Bool} {j scale : ℕ}
    (hs : 1 ≤ scale) (henc : EncodesInterval s.labels flags)
    (hj : s.labels[j]? = some .low) (hactive : 4 * scale ^ 2 + 1 ≤ flags.length)
    {e : OrientedJump} (he : 2 * e.loss + 1 < s.labels.length)
    (htag : TargetOriented scale (phaseTwoRight s j scale) e) :
    (activeSideIndex s (s.hole, j) scale (finiteIntervalEvent s.labels.length e)).isSome := by
  obtain ⟨l, r, g, hflags, hr⟩ := henc.at_low hj
  rw [hflags, List.length_append, List.length_cons] at hactive
  have ha : 4 * scale ^ 2 ≤ l.length + r.length := by omega
  let t := r.map activeLabel ++ inactiveGap g ++ l.map activeLabel
  have ht : (s.labels.rotate j).drop 1 = t := by rw [hr]; rfl
  have hside := phaseTwo_cycle_orientation (l := l) (r := r) (g := g) ha
  have hfor : phaseTwoRight s j scale = true → ∀ k < 2 * scale ^ 2,
      (t.take (k + 1)).all Label.active = true := by
    intro hh k hk
    rw [phaseTwoRight, ht] at hh
    exact List.all_eq_true.mpr (fun z hz => List.all_eq_true.mp hh z
      ((List.take_sublist_take_left (by omega)).subset hz))
  have hback : phaseTwoRight s j scale = false → ∀ k < 2 * scale ^ 2,
      (t.reverse.take k).all Label.active = true := by
    intro hh k hk
    rcases hside with hf | hb
    · rw [phaseTwoRight, ht] at hh
      have hm : 1 ≤ scale ^ 2 := Nat.one_le_pow _ _ hs
      have htest : (t.take (2 * scale ^ 2 - 1 + 1)).all Label.active = true :=
        List.all_eq_true.mpr (hf (2 * scale ^ 2 - 1) (by omega))
      rw [show 2 * scale ^ 2 - 1 + 1 = 2 * scale ^ 2 by omega, hh] at htest
      contradiction
    · exact List.all_eq_true.mpr (hb k hk)
  cases e with
  | grow => exact False.elim htag
  | right k =>
    obtain ⟨ho, hk⟩ := htag
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hk
    change 2 * k + 1 < s.labels.length at he
    simp [finiteIntervalEvent, activeSideIndex, he, hlo, hhi, ht, hfor ho k hhi]
  | left k =>
    obtain ⟨ho, hk⟩ := htag
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hk
    change 2 * k + 1 < s.labels.length at he
    have h₁ : ¬ 2 * (s.labels.length - 1 - k) + 1 < s.labels.length := by omega
    have h₂ : s.labels.length - 1 - (s.labels.length - 1 - k) = k := by omega
    simp [finiteIntervalEvent, activeSideIndex, h₁, h₂, he, hlo, hhi, ht, hback ho k hhi]

end LemmaF
end PlanarMapsGrowthFragmentations
