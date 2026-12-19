/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.ChainLimitCharacteristics
public import PlanarMapsGrowthFragmentations.Limit.ChainLimitCoupling
public import PlanarMapsGrowthFragmentations.Limit.ChainLimitTail

/-!
# Uniform approximation by the stopped perimeter paths
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real
open SelfSimilarMarkovChains

namespace PlanarMapsGrowthFragmentations.D61

/-- Rescale an original trajectory, using the clock of Proposition 9. -/
noncomputable def perimeterPath (p : ℕ) (w : ℕ → ℕ) (t : ℝ≥0) : ℝ :=
  (w ⌊scale p * t⌋₊ : ℝ) / p

/-- The probability of a uniform error between the original and modified paths tends to zero. -/
theorem tendsto_discrepancy (T : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ+ => trajectory n
      {w | ∃ t ≤ T, η < dist (rescaled scale n (fun k w => modified w k) w t)
        (perimeterPath n w t)}) atTop (𝓝 0) := by
  let c : ℝ := √6 / (18 * √Real.pi)
  let C : ℝ := √6 / √Real.pi * 2 ^ 3
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hl : ∀ᶠ n : ℕ+ in atTop, 2 ≤ η * (n : ℝ) :=
    ((tendsto_const_mul_atTop_of_pos hη).2
      (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop)).eventually_ge_atTop _
  have hb (n : ℕ+) : 0 < c * (η * (n : ℝ)) ^ 3 := by positivity
  have hlimit : Tendsto (fun n : ℕ+ => ENNReal.ofReal (C / (c * (η * (n : ℝ)) ^ 3)))
      atTop (𝓝 0) := by
    have hu : Tendsto (fun n : ℕ+ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop)
    have h := (hu.pow 3).const_mul (C / (c * η ^ 3))
    rw [zero_pow (by decide : 3 ≠ 0), mul_zero] at h
    have hreal : Tendsto (fun n : ℕ+ => C / (c * (η * (n : ℝ)) ^ 3)) atTop (𝓝 0) := by
      apply h.congr
      intro n
      rw [mul_pow, inv_pow]
      ring
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimit
  · exact Eventually.of_forall fun _ => zero_le
  · filter_upwards [hl] with n hn
    let B := ENNReal.ofReal (c * (η * (n : ℝ)) ^ 3)
    have hB : ∀ q : ℕ, η * (n : ℝ) ≤ q → B ≤ ENNReal.ofReal (cycleWeight q) := by
      intro q hq
      have hq1 : 1 ≤ q := by
        exact_mod_cast (show (1 : ℝ) ≤ q by linarith)
      apply ENNReal.ofReal_le_ofReal
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq 3) hc.le).trans
        (K1Weights.cycleWeight_comparison partitionFunction hq1).1
    have hsmall : ∀ q ≤ 2, ENNReal.ofReal (cycleWeight q) ≤ ENNReal.ofReal C := by
      intro q hq
      apply ENNReal.ofReal_le_ofReal
      cases q with
      | zero => simpa [cycleWeight, C, PlanarMapsGrowthFragmentations.C] using hC
      | succ q =>
        apply (K1Weights.cycleWeight_comparison partitionFunction (by omega : 1 ≤ q + 1)).2.trans
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hq) _
    have ht := measure_lowThenHigh_le n (η * n) hB hsmall
    have ht' : trajectory n (lowThenHigh (η * n)) ≤ ENNReal.ofReal C / B :=
      (ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr (hb n)).ne')
        (.inl ENNReal.ofReal_ne_top)).mpr (by rw [mul_comm]; exact ht)
    dsimp only [B] at ht'
    rw [← ENNReal.ofReal_div_of_pos (hb n)] at ht'
    apply le_trans _ ht'
    apply measure_mono_ae
    filter_upwards [modified_agrees_or_low n] with w hw
    rintro ⟨t, _, he⟩
    let k := ⌊scale n * t⌋₊
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast n.pos
    have he' : η * (n : ℝ) < |((modified w k : ℕ) : ℝ) - (w k : ℝ)| := by
      apply (lt_div_iff₀ hn0).mp
      simpa only [rescaled, perimeterPath, Real.dist_eq, ← sub_div, abs_div,
        abs_of_pos hn0] using he
    rcases hw k with heq | ⟨j, hj, hj', hk'⟩
    · simp [heq, not_lt.mpr (show 0 ≤ η * (n : ℝ) by positivity)] at he'
    · refine ⟨j, k, hj, hj', ?_⟩
      have hb₀ : (((modified w k : ℕ) : ℝ)) ≤ 2 := by exact_mod_cast hk'
      have hpos : (0 : ℝ) ≤ w k := by positivity
      rw [lt_abs] at he'
      rcases he' with he' | he' <;> linarith

end PlanarMapsGrowthFragmentations.D61
