/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFPhaseOne

/-!
# Stopped growth estimates for an adapted edge choice

The auxiliary state may remember the finite contour. The ideal jump law stays
independent of this state.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

/-- An adapted ideal edge rule with auxiliary state. -/
structure IdealGrowthRule (σ : Type*) where
  edge : σ → List Bool → ℕ
  advance : σ → OrientedJump → σ
  valid : ∀ s l, l ≠ [] → edge s l < l.length

/-- Accumulated cost before the length target, on a specified jump trace. -/
noncomputable def IdealGrowthRule.cost {σ : Type*} (P : IdealGrowthRule σ) (B : ℕ)
    (reward : List Bool → ℕ → OrientedJump → ℝ) :
    σ → List Bool → List OrientedJump → ℝ
  | _, _, [] => 0
  | s, l, e :: t => if B ≤ l.length then 0 else
      reward l (P.edge s l) e +
        P.cost B reward (P.advance s e) (idealStep l (P.edge s l) e) t

/-- The state and arc when the target is hit, or at the end of the trace. -/
def IdealGrowthRule.stop {σ : Type*} (P : IdealGrowthRule σ) (B : ℕ) :
    σ → List Bool → List OrientedJump → σ × List Bool
  | s, l, [] => (s, l)
  | s, l, e :: t => if B ≤ l.length then (s, l) else
      P.stop B (P.advance s e) (idealStep l (P.edge s l) e) t

/-- The prefix up to the target, without the unused draws after the target. -/
def IdealGrowthRule.usedTrace {σ : Type*} (P : IdealGrowthRule σ) (B : ℕ) :
    σ → List Bool → List OrientedJump → List OrientedJump
  | _, _, [] => []
  | s, l, e :: t => if B ≤ l.length then [] else
      e :: P.usedTrace B (P.advance s e) (idealStep l (P.edge s l) e) t

/-- Every truncated trace is a prefix of the drawn trace. -/
theorem IdealGrowthRule.usedTrace_prefix {σ : Type*} (P : IdealGrowthRule σ) (B : ℕ)
    (s : σ) (l : List Bool) (t : List OrientedJump) :
    P.usedTrace B s l t <+: t := by
  induction t generalizing s l with
  | nil => exact List.prefix_rfl
  | cons e t ih =>
    rw [IdealGrowthRule.usedTrace]
    split
    · exact List.nil_prefix
    · obtain ⟨suffix, hs⟩ := ih (P.advance s e) (idealStep l (P.edge s l) e)
      exact ⟨suffix, congrArg (List.cons e) hs⟩

/-- The constant-one cost counts the number of used draws. -/
theorem IdealGrowthRule.peel_cost {σ : Type*} (P : IdealGrowthRule σ) (B : ℕ)
    (s : σ) (l : List Bool) (t : List OrientedJump) :
    P.cost B (fun _ _ _ => 1) s l t = (P.usedTrace B s l t).length := by
  induction t generalizing s l with
  | nil => simp [IdealGrowthRule.cost, IdealGrowthRule.usedTrace]
  | cons e t ih =>
    rw [IdealGrowthRule.cost, IdealGrowthRule.usedTrace]
    split
    · simp
    · rw [ih]
      simp [add_comm]

/-- If the target was missed, every draw was used. -/
theorem IdealGrowthRule.usedTrace_eq_of_miss {σ : Type*} (P : IdealGrowthRule σ) (B : ℕ)
    (s : σ) (l : List Bool) (t : List OrientedJump) (h : (P.stop B s l t).2.length < B) :
    P.usedTrace B s l t = t := by
  induction t generalizing s l with
  | nil => rfl
  | cons e t ih =>
    by_cases hB : B ≤ l.length
    · rw [IdealGrowthRule.stop, ite_eq_left hB] at h
      exact False.elim ((Nat.not_lt_of_ge hB) h)
    · rw [IdealGrowthRule.stop, ite_eq_right hB] at h
      rw [IdealGrowthRule.usedTrace, ite_eq_right hB, ih _ _ h]

/-- A nonnegative one-step potential inequality bounds the accumulated adapted
cost under the independent trace law. -/
theorem IdealGrowthRule.expected_cost_le {σ : Type*} (P : IdealGrowthRule σ) {B : ℕ}
    (reward : List Bool → ℕ → OrientedJump → ℝ) (g : List Bool → ℝ) (G : ℝ)
    (hg : ∀ l, l ≠ [] → l.length ≤ B → 0 ≤ g l ∧ g l ≤ G)
    (hr : ∀ l j e, 0 ≤ reward l j e ∧ reward l j e ≤ 1)
    (hstep : ∀ l j, j < l.length → l.length < B →
      jumpMean (fun e => reward l j e + g (idealStep l j e)) ≤ g l)
    (n : ℕ) (s : σ) {l : List Bool} (hl : l ≠ []) (hB : l.length ≤ B) :
    ∫⁻ t, ENNReal.ofReal (P.cost B reward s l t) ∂(idealTraceLaw n).toMeasure ≤
      ENNReal.ofReal (g l) := by
  have hnon (t : List OrientedJump) (s : σ) (l : List Bool) :
      0 ≤ P.cost B reward s l t := by
    induction t generalizing s l with
    | nil => exact le_rfl
    | cons e t ih =>
      rw [IdealGrowthRule.cost]
      split
      · exact le_rfl
      · exact add_nonneg (hr _ _ _).1 (ih _ _)
  induction n generalizing s l with
  | zero =>
    rw [idealTraceLaw, PMF.toMeasure_pure, lintegral_dirac]
    simp [IdealGrowthRule.cost]
  | succ n ih =>
    rw [idealTraceLaw_lintegral_succ]
    by_cases hb : B ≤ l.length
    · simp [IdealGrowthRule.cost, hb]
    have hlt : l.length < B := Nat.lt_of_not_ge hb
    let j := P.edge s l
    have hj : j < l.length := P.valid s l hl
    have hn (e : OrientedJump) :
        0 ≤ g (idealStep l j e) ∧ g (idealStep l j e) ≤ G :=
      hg _ (idealStep_nonempty l j e) (idealStep_no_overshoot hj hlt e)
    have hper (e : OrientedJump) :
        ∫⁻ t, ENNReal.ofReal (P.cost B reward s l (e :: t)) ∂(idealTraceLaw n).toMeasure ≤
          ENNReal.ofReal (reward l j e + g (idealStep l j e)) := by
      have he := ih (P.advance s e) (idealStep_nonempty l j e) (idealStep_no_overshoot hj hlt e)
      simp only [IdealGrowthRule.cost, ite_eq_right hb]
      change (∫⁻ t, ENNReal.ofReal (reward l j e +
        P.cost B reward (P.advance s e) (idealStep l j e) t) ∂(idealTraceLaw n).toMeasure) ≤ _
      simp_rw [ENNReal.ofReal_add (hr l j e).1 (hn e).1,
        ENNReal.ofReal_add (hr l j e).1 (hnon _ _ _)]
      rw [lintegral_add_left Measurable.of_discrete, lintegral_const, measure_univ, mul_one]
      exact add_le_add le_rfl he
    calc
      _ ≤ ∑' e, idealJumpLaw e * ENNReal.ofReal (reward l j e + g (idealStep l j e)) :=
        ENNReal.tsum_le_tsum (fun e => by gcongr; exact hper e)
      _ = ENNReal.ofReal (jumpMean fun e => reward l j e + g (idealStep l j e)) :=
        idealJumpLaw_expect _ (M := 1 + G)
          (fun e => add_nonneg (hr l j e).1 (hn e).1)
          (fun e => add_le_add (hr l j e).2 (hn e).2)
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hstep l j hj hlt)

/-- The controlled phase-one estimate uses these costs under the actual,
history-dependent finite-contour selector. -/
noncomputable def phaseOneRule : IdealGrowthRule IntervalState where
  edge := phaseOneOffset
  advance := phaseOneAdvance
  valid s _ h := phaseOneOffset_lt s h

/-- Uniform stopped peel and depth moments under the adapted phase-one rule,
or under any other adapted rule with legal ideal offsets. -/
theorem idealGrowth_adapted_moments :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℕ), 2 ≤ B →
      ∀ {σ : Type*} (P : IdealGrowthRule σ) (n : ℕ) (s : σ),
        (∫⁻ t, ENNReal.ofReal (P.cost B (fun _ _ _ => 1) s [false] t)
          ∂(idealTraceLaw n).toMeasure) ≤ ENNReal.ofReal (C * (B : ℝ) * Real.sqrt B) ∧
        (∫⁻ t, ENNReal.ofReal (P.cost B idealLayerReward s [false] t)
          ∂(idealTraceLaw n).toMeasure) ≤ ENNReal.ofReal (C * Real.sqrt B) := by
  obtain ⟨C, hC, hpot⟩ := idealGrowth_potentials
  refine ⟨C, hC, fun B hB {σ} P n s => ?_⟩
  obtain ⟨g₁, g₂, hg, hstep⟩ := hpot B hB
  have h₀ : [false] ≠ ([] : List Bool) := by simp
  have hl : ([false] : List Bool).length ≤ B := by simpa using (show 1 ≤ B by omega)
  have hr l j e : 0 ≤ idealLayerReward l j e ∧ idealLayerReward l j e ≤ 1 := by
    unfold idealLayerReward
    split <;> norm_num
  constructor
  · exact (P.expected_cost_le (fun _ _ _ => 1) g₁ _
      (fun l h₁ h₂ => (hg l h₁ h₂).1) (fun _ _ _ => ⟨by norm_num, le_rfl⟩)
      (fun l j hj hlt => (hstep l j hj hlt).1) n s h₀ hl).trans
      (ENNReal.ofReal_le_ofReal (hg _ h₀ hl).1.2)
  · exact (P.expected_cost_le idealLayerReward g₂ _
      (fun l h₁ h₂ => (hg l h₁ h₂).2) hr (fun l j hj hlt => (hstep l j hj hlt).2)
      n s h₀ hl).trans (ENNReal.ofReal_le_ofReal (hg _ h₀ hl).2.2)

end LemmaF
end PlanarMapsGrowthFragmentations
