/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFAdaptedGrowth

/-!
# Displacement and budget guards for the actual phase-one trial
-/

@[expose] public section

open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open StatefulPeeling PeelingD2

/-- The completed ideal step always leaves a low flag. -/
theorem idealStep_has_low (flags : List Bool) (j : ℕ) (e : OrientedJump) :
    false ∈ idealStep flags j e := by
  have hn := idealStep_nonempty flags j e
  unfold idealStep idealFinish at hn ⊢
  split
  · assumption
  · have hne : idealRetain (idealRaw flags j e) ≠ [] := by
      intro h
      rw [h] at hn
      simp at hn
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ hne
    exact List.mem_map.mpr ⟨b, hb, rfl⟩

private theorem layerIncrement_eq_reward (l : List Bool) (j : ℕ) (e : OrientedJump) :
    (layerIncrement (idealRetain (idealRaw l j e)) : ℝ) = idealLayerReward l j e := by
  unfold layerIncrement idealLayerReward idealLayerComplete
  split <;> simp_all

private theorem noBad_prefix_start {X : OrientedJump → ℝ} {M x : ℝ} {t : List OrientedJump}
    (h : BackgroundControlled X (fun _ => False) M x t) : |x| < M := by
  cases t with
  | nil => exact h
  | cons e t => exact h.1

/-- Controlled ideal phase-one paths fit the actual policy's guards up to the
first attainment of the active-length target. -/
theorem phaseOne_ready_of_controlled {limits : TrialLimits} {base M x : ℝ}
    {s : IntervalState} {flags : List Bool} {trace : List OrientedJump} {n : ℕ}
    (henc : EncodesInterval s.labels flags) (hlow : false ∈ flags)
    (hbase : (limits.target : ℝ) + 5 * M + 1 < base)
    (hbar : (limits.barrier : ℝ) ≤ base - M)
    (hper : (s.labels.length : ℝ) = base + x)
    (hcontrol : BackgroundControlled (fun e => (jumpIncrement e : ℝ))
      (fun _ => False) M x trace)
    (hhit : limits.target ≤ (phaseOneRule.stop limits.target s flags trace).2.length)
    (hsteps : n + (phaseOneRule.usedTrace limits.target s flags trace).length ≤
      limits.growthSteps)
    (hdepth : (s.depth : ℝ) + phaseOneRule.cost limits.target idealLayerReward s flags trace <
      limits.growthDepth) :
    PhaseOneReady limits n s flags (phaseOneRule.usedTrace limits.target s flags trace) := by
  induction trace generalizing s flags n x with
  | nil => exact hhit
  | cons e t ih =>
    by_cases hB : limits.target ≤ flags.length
    · simp only [IdealGrowthRule.usedTrace, ite_eq_left hB]
      exact hB
    · let j := phaseOneOffset s flags
      let f' := idealStep flags j e
      let s' := phaseOneAdvance s e
      change limits.target ≤ (phaseOneRule.stop limits.target s flags (e :: t)).2.length at hhit
      rw [IdealGrowthRule.stop, ite_eq_right hB] at hhit
      change |x| < M ∧ ¬ False ∧ _ at hcontrol
      have hnext := noBad_prefix_start hcontrol.2.2
      have hx := abs_lt.mp hcontrol.1
      have hx' := abs_lt.mp hnext
      have hlen : (flags.length : ℝ) < limits.target := by exact_mod_cast not_le.mp hB
      have hgate : limits.barrier ≤ s.labels.length := by
        exact_mod_cast (show (limits.barrier : ℝ) ≤ s.labels.length by linarith [hx.1])
      have hm : e = .grow ∨ e.loss + flags.length < s.labels.length ∧
          2 * e.loss + 1 < s.labels.length := by
        cases e with
        | grow => exact Or.inl rfl
        | left k =>
          have hLoss : (k : ℝ) < 2 * M := by
            simp only [jumpIncrement, Int.cast_neg, Int.cast_natCast] at hx'
            linarith [hx.2, hx'.1]
          apply Or.inr
          constructor
          · exact_mod_cast (show (k : ℝ) + flags.length < s.labels.length by linarith [hx.1])
          · exact_mod_cast (show 2 * (k : ℝ) + 1 < s.labels.length by linarith [hx.1])
        | right k =>
          have hLoss : (k : ℝ) < 2 * M := by
            simp only [jumpIncrement, Int.cast_neg, Int.cast_natCast] at hx'
            linarith [hx.2, hx'.1]
          apply Or.inr
          constructor
          · exact_mod_cast (show (k : ℝ) + flags.length < s.labels.length by linarith [hx.1])
          · exact_mod_cast (show 2 * (k : ℝ) + 1 < s.labels.length by linarith [hx.1])
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (henc.outgoingLow_isSome hlow)
      have hs' := phaseOne_actual_step henc ha e
        (hm.imp_right (fun ⟨hh, hp⟩ => ⟨by simpa only [add_comm] using hh, hp⟩))
      have heq : s' = s.advance (s.hole, a) (finiteIntervalEvent s.labels.length e) := by
        simp [s', phaseOneAdvance, ha]
      rw [← heq] at hs'
      have hsper : (s'.labels.length : ℝ) = base + (x + (jumpIncrement e : ℝ)) := by
        have hcast : (s'.labels.length : ℝ) = (s.labels.length : ℝ) + (jumpIncrement e : ℝ) := by
          exact_mod_cast hs'.2.2
        rw [hcast, hper, add_assoc]
      have hclock : (s'.depth : ℝ) = (s.depth : ℝ) + idealLayerReward flags j e := by
        have hcast := congrArg (fun k : ℕ => (k : ℝ)) hs'.2.1
        simpa only [Nat.cast_add, layerIncrement_eq_reward] using hcast
      simp only [IdealGrowthRule.cost, ite_eq_right hB] at hdepth
      change (s.depth : ℝ) + (idealLayerReward flags j e +
        phaseOneRule.cost limits.target idealLayerReward s' f' t) < limits.growthDepth at hdepth
      have htailDepth : (s'.depth : ℝ) + phaseOneRule.cost limits.target idealLayerReward s' f' t <
          limits.growthDepth := by rwa [hclock, add_assoc]
      have hnneg : 0 ≤ phaseOneRule.cost limits.target idealLayerReward s' f' t := by
        generalize f' = f
        generalize s' = z
        clear * - t
        induction t generalizing z f with
        | nil => exact le_rfl
        | cons a t ih =>
          rw [IdealGrowthRule.cost]
          split
          · exact le_rfl
          · exact add_nonneg (by unfold idealLayerReward; split <;> norm_num) (ih _ _)
      have hdneg : 0 ≤ idealLayerReward flags j e := by
        unfold idealLayerReward
        split <;> norm_num
      have hd : s.depth < limits.growthDepth := by
        exact_mod_cast (show (s.depth : ℝ) < limits.growthDepth by linarith)
      simp only [IdealGrowthRule.usedTrace, ite_eq_right hB, List.length_cons] at hsteps ⊢
      refine ⟨not_le.mp hB, hlow, hgate, by omega, hd,
        hm.imp_right (fun ⟨hh, hp⟩ => ⟨by simpa only [add_comm] using hh, hp⟩), ?_⟩
      have hbudget : n + 1 + (phaseOneRule.usedTrace limits.target s' f' t).length ≤
          limits.growthSteps := by
        change n + ((phaseOneRule.usedTrace limits.target s' f' t).length + 1) ≤
          limits.growthSteps at hsteps
        omega
      exact ih hs'.1 (idealStep_has_low _ _ _) hsper hcontrol.2.2 hhit hbudget htailDepth

end LemmaF
end PlanarMapsGrowthFragmentations
