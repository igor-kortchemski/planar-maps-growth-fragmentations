/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFPhaseTwoPlan

/-!
# Controlled marked paths on the finite contour
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open PeelingD2

/-- The state before a proposed jump, computed from the reversed ideal history. -/
def phaseTwoReplay (s : IntervalState) (past : List OrientedJump) : IntervalState :=
  past.reverse.foldl phaseOneAdvance s

/-- Adapt the orientation to the actual position of the active arc. -/
def phaseTwoOrientation (s : IntervalState) (scale : ℕ) (past : List OrientedJump) : Bool :=
  let t := phaseTwoReplay s past
  phaseTwoRight t ((outgoingLowEdge t.labels).getD 0) scale

private theorem phaseTwoReplay_cons (s : IntervalState) (e : OrientedJump)
    (past : List OrientedJump) :
    phaseTwoReplay s (e :: past) = phaseOneAdvance (phaseTwoReplay s past) e := by
  simp [phaseTwoReplay, List.foldl_append]

private theorem activeSideIndex_small {s : IntervalState} {j scale : ℕ} {e : OrientedJump}
    (hs : e.loss < scale ^ 2)
    (he : e = .grow ∨ 2 * e.loss + 1 < s.labels.length) :
    activeSideIndex s (s.hole, j) scale (finiteIntervalEvent s.labels.length e) = none := by
  cases e with
  | grow => rfl
  | right k =>
    have hk : 2 * k + 1 < s.labels.length := he.resolve_left (by simp)
    have hne : ¬ scale ^ 2 ≤ k := by simpa [OrientedJump.loss] using Nat.not_le_of_lt hs
    simp [activeSideIndex, finiteIntervalEvent, hk, hne]
  | left k =>
    have hk : 2 * k + 1 < s.labels.length := he.resolve_left (by simp)
    have hne : ¬ scale ^ 2 ≤ k := by simpa [OrientedJump.loss] using Nat.not_le_of_lt hs
    have h₁ : ¬ 2 * (s.labels.length - 1 - k) + 1 < s.labels.length := by omega
    have h₂ : s.labels.length - 1 - (s.labels.length - 1 - k) = k := by omega
    simp [activeSideIndex, finiteIntervalEvent, h₁, h₂, hk, hne]

private theorem target_nonpos {scale : ℕ} {right : Bool} {e : OrientedJump}
    (h : TargetOriented scale right e) : (jumpIncrement e : ℝ) ≤ 0 := by
  cases e with
  | grow => exact False.elim h
  | left k | right k => simp [jumpIncrement]

private theorem controlled_nonempty_bound {scale : ℕ} {right : List OrientedJump → Bool}
    {past t : List OrientedJump} {x : ℝ} (h : MarkedControlled scale right past x t) :
    0 < t.length ∧ |x| < (scale ^ 2 : ℕ) := by
  cases t with
  | nil => exact False.elim h
  | cons a t => exact ⟨by simp, h.1⟩

private theorem phaseTwo_ready_aux {limits : TrialLimits} {s₀ : IntervalState}
    {base : ℕ} (hm : 1 ≤ limits.scale ^ 2) (hs : 1 ≤ limits.scale)
    (hbase : 8 * limits.scale ^ 2 ≤ base)
    (hbar : limits.barrier + limits.scale ^ 2 ≤ base)
    {t past : List OrientedJump} {s : IntervalState} {flags : List Bool} {n : ℕ} {x : ℝ}
    (hstate : phaseTwoReplay s₀ past = s) (henc : EncodesInterval s.labels flags)
    (hlo : false ∈ flags)
    (hp : (s.labels.length : ℝ) = base + x)
    (ha : (8 * ((limits.scale ^ 2 : ℕ) : ℝ)) + x ≤ s.labels.countP Label.active)
    (hclock : 4 * limits.scale ^ 2 * s.depth + s.labels.count .high + t.length ≤
      4 * limits.scale ^ 2 * limits.searchDepth)
    (htime : n + t.length ≤ limits.searchSteps)
    (h : MarkedControlled limits.scale (phaseTwoOrientation s₀ limits.scale) past x t) :
    ∃ u, u <+: t ∧ PhaseTwoReady limits n s u ∧
      (endCyclePerimeter s.labels.length u : ℝ) ≤ 2 * base := by
  induction t generalizing past s flags n x with
  | nil => exact False.elim h
  | cons e t ih =>
    let m := limits.scale ^ 2
    have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hbase' : 8 * (m : ℝ) ≤ (base : ℝ) := by exact_mod_cast hbase
    have hbar' : (limits.barrier : ℝ) + (m : ℝ) ≤ (base : ℝ) := by exact_mod_cast hbar
    have hx : |x| < (m : ℝ) := h.1
    have hpx : (m : ℝ) * 7 < s.labels.length := by linarith [(abs_lt.mp hx).1]
    have ha₁ : 4 * m + 1 ≤ flags.length := by
      exact_mod_cast (show 4 * (m : ℝ) + 1 ≤ flags.length by
        rw [← henc.active_count]
        linarith [(abs_lt.mp hx).1])
    have hsize := markedControlled_loss h (e := e) (List.mem_cons_self ..)
    have hsize' : (e.loss : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hsize
    have hstrict : 2 * e.loss + 1 < s.labels.length := by
      exact_mod_cast (show 2 * (e.loss : ℝ) + 1 < s.labels.length by linarith)
    have he : e = .grow ∨ 2 * e.loss + 1 < s.labels.length := Or.inr hstrict
    have hbar₁ : limits.barrier ≤ s.labels.length := by
      exact_mod_cast (show (limits.barrier : ℝ) ≤ s.labels.length by
        linarith [(abs_lt.mp hx).1])
    have htime₁ : n < limits.searchSteps := by simp only [List.length_cons] at htime; omega
    have hd : s.depth < limits.searchDepth := by
      by_contra! hh
      have hh' := Nat.mul_le_mul_left (4 * limits.scale ^ 2) hh
      simp only [List.length_cons] at hclock
      omega
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (henc.outgoingLow_isSome hlo)
    obtain ⟨hj₁, hj₂, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
    have hlow : s.labels[j]? = some .low :=
      List.getElem?_eq_some_iff.mpr ⟨hj₁, by simpa using hj₂⟩
    let s' := s.advance (s.hole, j) (finiteIntervalEvent s.labels.length e)
    have hnext : phaseOneAdvance s e = s' := by simp [phaseOneAdvance, hj, s']
    have hlen : s'.labels.length = nextCyclePerimeter s.labels.length e :=
      (finiteCycle_config (q := List.replicate (s.hole + 1) s.labels.length)
        (by simp) hj₁ he).1
    have hcast : (nextCyclePerimeter s.labels.length e : ℝ) =
        (s.labels.length : ℝ) + (jumpIncrement e : ℝ) := by
      exact_mod_cast nextCyclePerimeter_cast he
    have hh := h.2
    by_cases hsmall : e.loss < m
    · rw [ite_eq_left hsmall] at hh
      have hnx := (controlled_nonempty_bound hh).2
      have ha' : 8 * (m : ℝ) + (x + (jumpIncrement e : ℝ)) ≤
          s'.labels.countP Label.active := by
        have hδ : (s.labels.countP Label.active : ℝ) + (jumpIncrement e : ℝ) ≤
            s'.labels.countP Label.active := by
          exact_mod_cast finiteCycle_active_displacement hj₁ he
        linarith
      have ha'₁ : 4 * m ≤ s'.labels.countP Label.active := by
        exact_mod_cast (show 4 * (m : ℝ) ≤ s'.labels.countP Label.active by
          linarith [(abs_lt.mp hnx).1])
      have hclock' := finiteCycle_clock_progress (A := 4 * m) hj₁ ha'₁
      change 4 * m * s'.depth + s'.labels.count .high ≤
        4 * m * s.depth + s.labels.count .high + 1 at hclock'
      dsimp only [m] at hclock'
      obtain ⟨f, hf, hfl⟩ := finiteCycle_encodes_next henc hlow he
      obtain ⟨u, hpre, hr, hend⟩ := ih
        (show phaseTwoReplay s₀ (e :: past) = s' by rw [phaseTwoReplay_cons, hstate, hnext])
        hf hfl (by rw [hlen, hcast, hp, add_assoc]) ha'
        (by simp only [List.length_cons] at hclock; omega)
        (n := n + 1) (by simp only [List.length_cons] at htime; omega) hh
      obtain ⟨w, hw⟩ := hpre
      refine ⟨e :: u, ⟨w, congrArg (List.cons e) hw⟩, ⟨by simp [hj], hbar₁, htime₁, hd, he, ?_⟩, ?_⟩
      · simpa [hj, activeSideIndex_small hsmall he, hnext] using hr
      · change (endCyclePerimeter (nextCyclePerimeter s.labels.length e) u : ℝ) ≤ 2 * base
        rwa [← hlen]
    · rw [ite_eq_right hsmall] at hh
      have htag : TargetOriented limits.scale (phaseTwoRight s j limits.scale) e := by
        simpa [phaseTwoOrientation, hstate, hj] using hh.1
      have hmark := activeSideIndex_of_target hs henc hlow ha₁ hstrict htag
      refine ⟨[e], ⟨t, rfl⟩, ⟨by simp [hj], hbar₁, htime₁, hd, he, ?_⟩, ?_⟩
      · dsimp only
        rw [hj, Option.getD_some, hmark]
        rfl
      · change (nextCyclePerimeter s.labels.length e : ℝ) ≤ 2 * base
        rw [hcast, hp]
        linarith [(abs_lt.mp hx).2, target_nonpos htag]

/-- Every controlled path supplies a ready search prefix, with its terminal
perimeter bounded for the Boltzmann change of weights. -/
theorem phaseTwo_controlled_has_prefix {limits : TrialLimits} {s : IntervalState}
    {flags : List Bool} {t : List OrientedJump} (hs : 1 ≤ limits.scale)
    (hp : 8 * limits.scale ^ 2 ≤ s.labels.length)
    (hb : limits.barrier + limits.scale ^ 2 ≤ s.labels.length)
    (henc : EncodesInterval s.labels flags) (hlow : false ∈ flags)
    (ha : 8 * limits.scale ^ 2 ≤ s.labels.countP Label.active)
    (hd : 4 * limits.scale ^ 2 * s.depth + s.labels.count .high + t.length ≤
      4 * limits.scale ^ 2 * limits.searchDepth)
    (ht : t.length ≤ limits.searchSteps)
    (h : MarkedControlled limits.scale (phaseTwoOrientation s limits.scale) [] 0 t) :
    ∃ u, u <+: t ∧ PhaseTwoReady limits 0 s u ∧
      (endCyclePerimeter s.labels.length u : ℝ) ≤ 2 * s.labels.length := by
  apply phaseTwo_ready_aux (Nat.one_le_pow _ _ hs) hs hp hb
    (show phaseTwoReplay s [] = s from rfl) henc hlow (by simp)
    _ hd (by simpa only [zero_add] using ht) h
  rw [add_zero]
  exact_mod_cast ha

end LemmaF
end PlanarMapsGrowthFragmentations
