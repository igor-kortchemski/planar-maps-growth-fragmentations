/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFTwoPhase

/-!
# Continuing perimeter and ordered perimeters after a finite-cycle peel
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open StatefulPeeling PeelingD2 Proposition3Finite
open scoped ENNReal

/-- At a strict split the continuing hole is the second child exactly when the
forward side is swallowed. -/
theorem finiteCycle_advance_hole {s : IntervalState} {j : ℕ} (hj : j < s.labels.length)
    {e : OrientedJump} (he : e = .grow ∨ 2 * e.loss + 1 < s.labels.length) :
    (s.advance (s.hole, j) (finiteIntervalEvent s.labels.length e)).hole =
      s.hole + (match e with | .right _ => 1 | _ => 0) := by
  have hn : s.labels.rotate j ≠ [] :=
    fun h => (List.rotate_eq_nil_iff.mp h ▸ hj).not_ge (Nat.zero_le _)
  obtain ⟨a, t, ht⟩ := List.exists_cons_of_ne_nil hn
  have hl := congrArg List.length ht
  simp only [List.length_rotate, List.length_cons] at hl
  cases e with
  | grow =>
    unfold IntervalState.advance finiteIntervalEvent
    rw [ht]
    dsimp only
    unfold finishLayer
    split <;> rfl
  | left k =>
    have hk : 2 * k + 1 < s.labels.length := he.resolve_left (by simp)
    have hlen : (t.drop (s.labels.length - 1 - k)).length ≤ s.labels.length - 1 - k := by
      simp only [List.length_drop]
      omega
    unfold IntervalState.advance finiteIntervalEvent
    rw [ht]
    dsimp only
    rw [ite_eq_left hlen]
    unfold finishLayer
    split <;> rfl
  | right k =>
    have hk : 2 * k + 1 < s.labels.length := he.resolve_left (by simp)
    have hlen : ¬ (t.drop k).length ≤ k := by
      simp only [List.length_drop]
      omega
    unfold IntervalState.advance finiteIntervalEvent
    rw [ht]
    dsimp only
    rw [ite_eq_right hlen]
    unfold finishLayer
    split <;> rfl

/-- The selected perimeter in the ordered list after a strict finite-cycle peel
is exactly the size calculated from the continuing contour labels. -/
theorem finiteCycle_config {s : IntervalState} {j : ℕ} {q : List ℕ}
    (hq : q[s.hole]? = some s.labels.length)
    (hj : j < s.labels.length)
    {e : OrientedJump} (he : e = .grow ∨ 2 * e.loss + 1 < s.labels.length) :
    let p := s.labels.length
    let s' := s.advance (s.hole, j) (finiteIntervalEvent p e)
    let q' := Policy.replaceAt q s.hole p (finiteIntervalEvent p e)
    s'.labels.length = nextCyclePerimeter p e ∧ q'[s'.hole]? = some s'.labels.length := by
  have hp := finiteCycle_advance_hole hj he
  have hn : s.labels.rotate j ≠ [] :=
    fun h => (List.rotate_eq_nil_iff.mp h ▸ hj).not_ge (Nat.zero_le _)
  obtain ⟨a, t, ht⟩ := List.exists_cons_of_ne_nil hn
  have hl := finiteInterval_length (pos := (s.hole, j)) ht he
  let p := s.labels.length
  let s' := s.advance (s.hole, j) (finiteIntervalEvent p e)
  have heq : s'.labels.length = nextCyclePerimeter p e := by
    change (s'.labels.length : ℤ) = (p : ℤ) + jumpIncrement e at hl
    cases e with
    | grow =>
      simp only [nextCyclePerimeter, jumpIncrement] at hl ⊢
      omega
    | left k =>
      have hh : k ≤ p := by
        have h := he.resolve_left (by simp)
        change 2 * k + 1 < p at h
        omega
      simp only [nextCyclePerimeter, jumpIncrement] at hl ⊢
      omega
    | right k =>
      have hh : k ≤ p := by
        have h := he.resolve_left (by simp)
        change 2 * k + 1 < p at h
        omega
      simp only [nextCyclePerimeter, jumpIncrement] at hl ⊢
      omega
  have htake : (q.take s.hole).length = s.hole := by
    exact List.length_take_of_le (List.getElem?_eq_some_iff.mp hq).1.le
  change _ ∧ (Policy.replaceAt q s.hole p (finiteIntervalEvent p e))[s'.hole]? = _
  refine ⟨heq, ?_⟩
  rw [hp, heq, Policy.replaceAt, List.append_assoc, List.getElem?_append_right (by
    rw [htake]; exact Nat.le_add_right _ _), htake, Nat.add_sub_cancel_left]
  cases e with
  | grow => rfl
  | right k => rfl
  | left k =>
    have hh : k < p := by
      have h := he.resolve_left (by simp)
      change 2 * k + 1 < p at h
      omega
    change some (p - 1 - k + 1) = some (p - k)
    congr 1
    omega

/-- Every strict finite-cycle event has positive Boltzmann weight. -/
theorem finiteCycle_positive {p : ℕ} (hp : 0 < p) {e : OrientedJump}
    (he : e = .grow ∨ 2 * e.loss + 1 < p) :
    0 < eventWeight p (finiteIntervalEvent p e) := by
  rw [(finiteCycle_event hp he).2.2]
  have hw : 0 < idealJumpWeight e := by
    cases e with
    | grow => unfold idealJumpWeight; positivity
    | left k | right k => exact orientedJumpWeight_pos k
  have hn : 0 < nextCyclePerimeter p e := by
    cases e with
    | grow => simp [nextCyclePerimeter]
    | left k | right k =>
      have hh := he.resolve_left (by simp)
      simp only [OrientedJump.loss] at hh
      simp only [nextCyclePerimeter]
      omega
  exact mul_pos hw (div_pos (perimeterWeight_pos hn) (perimeterWeight_pos hp))

/-- A strict finite-cycle step adds precisely its oriented perimeter increment. -/
theorem nextCyclePerimeter_cast {p : ℕ} {e : OrientedJump}
    (h : e = .grow ∨ 2 * e.loss + 1 < p) :
    (nextCyclePerimeter p e : ℤ) = p + jumpIncrement e := by
  cases e with
  | grow => simp [nextCyclePerimeter, jumpIncrement]
  | left k =>
    have hk : k ≤ p := by
      have hh := h.resolve_left (by simp)
      simp only [OrientedJump.loss] at hh
      omega
    simp [nextCyclePerimeter, jumpIncrement, Int.ofNat_sub hk, sub_eq_add_neg]
  | right k =>
    have hk : k ≤ p := by
      have hh := h.resolve_left (by simp)
      simp only [OrientedJump.loss] at hh
      omega
    simp [nextCyclePerimeter, jumpIncrement, Int.ofNat_sub hk, sub_eq_add_neg]

/-- The ordered observed transcript of a strict continuing-cycle trace. -/
def cycleEvents (p : ℕ) : List OrientedJump → List Event
  | [] => []
  | e :: t => finiteIntervalEvent p e :: cycleEvents (nextCyclePerimeter p e) t

/-- Different admissible continuing-cycle traces give different ordered transcripts. -/
theorem cycleEvents_inj {p : ℕ} {u v : List OrientedJump}
    (hu : FiniteCycleTrace p u) (hv : FiniteCycleTrace p v)
    (h : cycleEvents p u = cycleEvents p v) : u = v := by
  induction u generalizing p v with
  | nil => cases v <;> simp_all [cycleEvents]
  | cons e u ih =>
    cases v with
    | nil => simp [cycleEvents] at h
    | cons f v =>
      obtain ⟨_, he, htu⟩ := hu
      obtain ⟨_, hf, htv⟩ := hv
      have hh := List.cons.inj h
      have heq := finiteCycle_event_inj he hf hh.1
      subst f
      exact congrArg (List.cons e) (ih htu htv hh.2)

/-- A witnessed cycle plan gives the expected cylinder mass on a reference history. -/
theorem boltzmann_cycle_plan {σ : Type*} (P : Policy σ)
    (T : Triangulation) [Finite T.Dart] {n p : ℕ} {trace : List OrientedJump}
    (hsteps : ∀ j < n, (P.selected (P.run T j).1 (P.run T j).2).isSome)
    (hS : boltzmann T.perimeter {U | P.SameHistory T U n} ≠ 0)
    (hplan : P.Plan (P.run T n).2 ((P.run T n).1.holes.map List.length)
      (cycleEvents p trace) (finiteCycleTraceWeight p trace)) :
    boltzmann T.perimeter {U | P.SameHistory T U n ∧ P.observes U n (cycleEvents p trace)} =
      boltzmann T.perimeter {U | P.SameHistory T U n} * finiteCycleTraceWeight p trace :=
  P.boltzmann_plan hplan rfl rfl hsteps hS

end LemmaF
end PlanarMapsGrowthFragmentations
