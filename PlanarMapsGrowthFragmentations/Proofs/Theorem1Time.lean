/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary18Ranks
public import PlanarMapsGrowthFragmentations.Paths.LawBorel

/-!
# Positive linear time changes of cell systems

Changing the speed of a cell system changes all its ages by the reciprocal factor.  The proof uses
the same ranked jumps in the two systems; birth times then scale, and hence so do absolute-time
cells.
-/

@[expose] public section

open Filter Function Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.Theorem1Node

open CellLaw.Measurable Corollary18Node LampertiPath

private noncomputable def timeScaledPath (c : ℝ≥0) (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  f (c * t)

private theorem continuous_timeScale (c : ℝ≥0) : Continuous fun t : ℝ≥0 => c * t :=
  continuous_const.mul continuous_id

private theorem strictMono_timeScale {c : ℝ≥0} (hc : 0 < c) : StrictMono fun t : ℝ≥0 => c * t :=
  fun _ _ h => mul_lt_mul_of_pos_left h hc

private theorem isCadlag_timeScaledPath {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {c : ℝ≥0}
    (hc : 0 < c) : IsCadlag (timeScaledPath c f) :=
  isCadlag_comp_monotone hf (continuous_timeScale c) (strictMono_timeScale hc).monotone

private theorem leftLim_timeScaledPath {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {c : ℝ≥0}
    (hc : 0 < c) (t : ℝ≥0) : leftLim (timeScaledPath c f) t = leftLim f (c * t) := by
  by_cases ht : t = 0
  · subst t
    change leftLim (fun t : ℝ≥0 => f (c * t)) 0 = leftLim f (c * 0)
    simp only [mul_zero]
    rw [leftLim_eq_of_isBot isBot_zero, leftLim_eq_of_isBot isBot_zero, mul_zero]
  · have ht0 : 0 < t := bot_lt_iff_ne_bot.mpr ht
    let _ : (𝓝[<] t).NeBot := nhdsWithin_Iio_neBot' ⟨0, ht0⟩ le_rfl
    apply leftLim_eq_of_tendsto
    apply (hf.tendsto_nhdsLT_leftLim (c * t)).comp
    apply tendsto_nhdsWithin_iff.2
    refine ⟨tendsto_nhdsWithin_of_tendsto_nhds (continuous_timeScale c).continuousAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact strictMono_timeScale hc hs

private theorem drop_timeScaledPath {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {c : ℝ≥0}
    (hc : 0 < c) (t : ℝ≥0) : drop (timeScaledPath c f) t = drop f (c * t) := by
  rw [drop, drop, leftLim_timeScaledPath hf hc]
  rfl

private theorem timeScaled_absorption {f : ℝ≥0 → ℝ} {T : ℝ≥0}
    (habs : ∀ t ≥ T, f t = 0) {c : ℝ≥0} (hc : 0 < c) :
    ∀ t ≥ T / c, timeScaledPath c f t = 0 := by
  intro t ht
  apply habs
  simpa only [mul_comm] using (div_le_iff₀ hc).mp ht

private theorem isRankedJump_timeScaledPath {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {c : ℝ≥0}
    (hc : 0 < c) (j : ℕ) (t : ℝ≥0) :
    IsRankedJump (timeScaledPath c f) j t ↔ IsRankedJump f j (c * t) := by
  have hset : {s : ℝ≥0 | drop f (c * t) < drop f s ∨
      (drop f s = drop f (c * t) ∧ s < c * t)} =
      (fun s : ℝ≥0 => c * s) '' {s : ℝ≥0 | drop (timeScaledPath c f) t <
        drop (timeScaledPath c f) s ∨
        (drop (timeScaledPath c f) s = drop (timeScaledPath c f) t ∧ s < t)} := by
    ext r
    constructor
    · intro hr
      refine ⟨r / c, ?_, mul_div_cancel₀ _ hc.ne'⟩
      change drop (timeScaledPath c f) t < drop (timeScaledPath c f) (r / c) ∨
        (drop (timeScaledPath c f) (r / c) = drop (timeScaledPath c f) t ∧ r / c < t)
      rw [drop_timeScaledPath hf hc, drop_timeScaledPath hf hc, mul_div_cancel₀ _ hc.ne']
      rcases hr with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.1, (div_lt_iff₀ hc).mpr (by simpa only [mul_comm] using h.2)⟩
    · rintro ⟨s, hs, rfl⟩
      change drop f (c * t) < drop f (c * s) ∨
        (drop f (c * s) = drop f (c * t) ∧ c * s < c * t)
      change drop (timeScaledPath c f) t < drop (timeScaledPath c f) s ∨
        (drop (timeScaledPath c f) s = drop (timeScaledPath c f) t ∧ s < t) at hs
      rw [drop_timeScaledPath hf hc, drop_timeScaledPath hf hc] at hs
      rcases hs with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.1, mul_lt_mul_of_pos_left h.2 hc⟩
  have hinj : Injective (fun s : ℝ≥0 => c * s) := fun _ _ h => mul_left_cancel₀ hc.ne' h
  constructor
  · intro h
    refine ⟨by simpa only [drop_timeScaledPath hf hc] using h.1, ?_⟩
    rw [hset, hinj.encard_image]
    exact h.2
  · intro h
    refine ⟨by simpa only [drop_timeScaledPath hf hc] using h.1, ?_⟩
    have hc := h.2
    rw [hset, hinj.encard_image] at hc
    exact hc

private theorem jumpTime_timeScaledPath {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {T : ℝ≥0}
    (habs : ∀ t ≥ T, f t = 0) {c : ℝ≥0} (hc : 0 < c) (j : ℕ) :
    jumpTime (timeScaledPath c f) j = jumpTime f j / (c : ℝ≥0∞) := by
  have hg := isCadlag_timeScaledPath hf hc
  have hgabs := timeScaled_absorption habs hc
  by_cases h : ∃ t, IsRankedJump f j t
  · obtain ⟨t, ht⟩ := h
    have htg : IsRankedJump (timeScaledPath c f) j (t / c) := by
      apply (isRankedJump_timeScaledPath hf hc j (t / c)).mpr
      simpa only [mul_div_cancel₀ _ hc.ne'] using ht
    rw [jumpTime_of_isRankedJump hg hgabs htg, jumpTime_of_isRankedJump hf habs ht]
    exact ENNReal.coe_div hc.ne'
  · have hn : ∀ t, ¬IsRankedJump (timeScaledPath c f) j t := by
      intro t ht
      exact h ⟨c * t, (isRankedJump_timeScaledPath hf hc j t).mp ht⟩
    have htop (g : ℝ≥0 → ℝ) (hg : ∀ t, ¬IsRankedJump g j t) : jumpTime g j = ⊤ := by
      rw [jumpTime, iInf_eq_top]
      intro t
      rw [iInf_eq_top]
      intro ht
      exact (hg t ht).elim
    rw [htop _ hn, htop _ (not_exists.mp h)]
    simp

/-- The relative cell at speed `c` is the cell at unit speed evaluated at time `c * t`. -/
theorem cell_timeChange {γ : ℝ} {c : ℝ≥0} (hc : 0 < c) {y : Ulam → ℝ≥0 → ℝ}
    (hy : RegularCellDrivers γ y) (u : Ulam) (t : ℝ≥0) :
    cell γ c y u t = cell γ 1 y u (c * t) := by
  obtain ⟨x, hx, hxc, hx1⟩ := exists_common_cell_size hc zero_lt_one hy hy u
  rw [hxc, hx1]
  simp only [LampertiPath.scaled, one_mul, mul_assoc]

/-- Jump times scale by the reciprocal cell speed. -/
theorem jumpTime_cell_timeChange {γ : ℝ} {c : ℝ≥0} (hc : 0 < c) {y : Ulam → ℝ≥0 → ℝ}
    (hy : RegularCellDrivers γ y) (u : Ulam) (j : ℕ) :
    jumpTime (cell γ c y u) j = jumpTime (cell γ 1 y u) j / (c : ℝ≥0∞) := by
  have hreg := cell_regularity_of_regular_drivers zero_lt_one hy.cadlag hy.zero hy.decay hy.lifetime
    hy.nonneg hy.infinite hy.ties u
  obtain ⟨T, _, _, hzero, _⟩ := hreg.2.2.2.1
  have heq : cell γ c y u = timeScaledPath c (cell γ 1 y u) := by
    funext t
    exact cell_timeChange hc hy u t
  rw [heq]
  exact jumpTime_timeScaledPath hreg.2.1 hzero hc j

/-- All birth times scale by the reciprocal cell speed. -/
theorem birthTime_timeChange {γ : ℝ} {c : ℝ≥0} (hc : 0 < c) {y : Ulam → ℝ≥0 → ℝ}
    (hy : RegularCellDrivers γ y) (u : Ulam) :
    birthTime γ c y u = birthTime γ 1 y u / (c : ℝ≥0∞) := by
  induction u with
  | nil => simp [birthTime]
  | cons j u ih =>
    rw [birthTime, birthTime, ih, birthAge, birthAge, jumpTime_cell_timeChange hc hy,
      ENNReal.add_div]

/-- Absolute-time cells at speed `c` are unit-speed cells evaluated at time `c * t`. -/
theorem cellAt_timeChange {γ : ℝ} {c : ℝ≥0} (hc : 0 < c) {y : Ulam → ℝ≥0 → ℝ}
    (hy : RegularCellDrivers γ y) (u : Ulam) (t : ℝ≥0) :
    cellAt γ c y u t = cellAt γ 1 y u (c * t) := by
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  have hiff : birthTime γ 1 y u / (c : ℝ≥0∞) ≤ (t : ℝ≥0∞) ↔
      birthTime γ 1 y u ≤ (c * t : ℝ≥0) := by
    rw [ENNReal.div_le_iff hc0 ENNReal.coe_ne_top]
    simp only [ENNReal.coe_mul, mul_comm]
  classical
  simp only [cellAt, birthTime_timeChange hc hy, hiff]
  split_ifs with h
  · rw [cell_timeChange hc hy]
    congr 1
    rw [ENNReal.toNNReal_div]
    simp only [ENNReal.toNNReal_coe, mul_tsub]
    congr 1
    exact mul_div_cancel₀ _ hc.ne'
  · rfl

end PlanarMapsGrowthFragmentations.Theorem1Node
