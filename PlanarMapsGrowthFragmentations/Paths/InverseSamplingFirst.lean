/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.ClockProduct
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# First-entrance sampling of a discrete clock

The first index at which a clock is at least a level, and comparison inequalities which pin that
index between any two levels reached from opposite sides by the limiting continuous clock.
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal

namespace PlanarMapsGrowthFragmentations

namespace K4InverseSampling

/-- The first index at which a discrete clock is at least `r`, when such an index exists. -/
noncomputable def firstGE (b : ℕ → ℝ≥0) (r : ℝ≥0) : ℕ := by
  classical
  exact if h : ∃ i, r ≤ b i then Nat.find h else 0

/-- The defining inequality at first entrance. -/
theorem firstGE_spec {b : ℕ → ℝ≥0} {r : ℝ≥0} (h : ∃ i, r ≤ b i) : r ≤ b (firstGE b r) := by
  simp only [firstGE, dite_eq_left h]
  exact Nat.find_spec h

/-- Every index before first entrance lies strictly below the level. -/
theorem lt_firstGE {b : ℕ → ℝ≥0} {r : ℝ≥0} (h : ∃ i, r ≤ b i) {i : ℕ} (hi : i < firstGE b r) :
    b i < r := by
  simp only [firstGE, dite_eq_left h] at hi
  exact lt_of_not_ge (Nat.find_min h hi)

/-- First entrance precedes every index already above the level. -/
theorem firstGE_le {b : ℕ → ℝ≥0} {r : ℝ≥0} (h : ∃ i, r ≤ b i) {i : ℕ} (hi : r ≤ b i) :
    firstGE b r ≤ i := by
  simp only [firstGE, dite_eq_left h]
  exact Nat.find_min' h hi

/-- Scaled floors converge to the argument when the time mesh tends to zero. -/
theorem tendsto_scaled_floor (a : ℕ → ℝ≥0) (ha : Tendsto a atTop atTop)
    {v : ℝ≥0} (hv : 0 < v) :
    Tendsto (fun n => (⌊(a n : ℝ) * (v : ℝ)⌋₊ : ℝ) / (a n : ℝ)) atTop (𝓝 (v : ℝ)) := by
  have haR : Tendsto (fun n => (a n : ℝ)) atTop atTop := by exact_mod_cast ha
  have hprod : Tendsto (fun n => (a n : ℝ) * (v : ℝ)) atTop atTop :=
    Filter.Tendsto.atTop_mul_const hv haR
  have hfloor := (tendsto_nat_floor_div_atTop (R := ℝ)).comp hprod
  have hmul := hfloor.mul_const (v : ℝ)
  have hmul' : Tendsto (fun n => (⌊(a n : ℝ) * (v : ℝ)⌋₊ : ℝ) /
      ((a n : ℝ) * (v : ℝ)) * (v : ℝ)) atTop (𝓝 (v : ℝ)) := by
    simpa only [one_mul, Function.comp_def] using hmul
  apply hmul'.congr' 
  filter_upwards [hprod.eventually_gt_atTop 0] with n hn
  have hv0 : (0 : ℝ) < (a n : ℝ) * (v : ℝ) := hn
  field_simp

/-- If the floor-step clocks converge at `v`, then the index of first entrance is strictly
larger than the scaled floor of `v` after every sublevel of the clock-limit. -/
theorem eventually_scaled_floor_lt_firstGE {a : ℕ → ℝ≥0} (ha : Tendsto a atTop atTop)
    {b : ℕ → ℕ → ℝ≥0} {B : ℝ≥0 ≃o ℝ≥0} {v r : ℝ≥0}
    (hb : Tendsto (fun n => b n ⌊(a n : ℝ) * (v : ℝ)⌋₊) atTop (𝓝 (B v)))
    (hvr : B v < r) (_hv : 0 < v) (hr : ∀ᶠ n in atTop, ∃ i, r ≤ b n i)
    (hmono : ∀ n, Monotone (b n)) :
    ∀ᶠ n in atTop, (⌊(a n : ℝ) * (v : ℝ)⌋₊ : ℝ) / (a n : ℝ) <
      (firstGE (b n) r : ℝ) / (a n : ℝ) := by
  filter_upwards [hb.eventually (Iio_mem_nhds hvr), hr, ha.eventually_gt_atTop 0] with
    n hbn htime hapos
  have hfirst : ⌊(a n : ℝ) * (v : ℝ)⌋₊ < firstGE (b n) r := by
    by_contra! hnot
    have hspec := firstGE_spec htime
    exact (not_le_of_gt hbn) (calc
      r ≤ b n (firstGE (b n) r) := hspec
      _ ≤ b n ⌊(a n : ℝ) * (v : ℝ)⌋₊ := hmono n hnot)
  exact div_lt_div_of_pos_right (by exact_mod_cast hfirst) hapos



/-- First entrance is no larger than the scaled floor of a level which is already above it. -/
theorem eventually_firstGE_le_scaled_floor {a : ℕ → ℝ≥0} (ha : Tendsto a atTop atTop)
    {b : ℕ → ℕ → ℝ≥0} {B : ℝ≥0 ≃o ℝ≥0} {v r : ℝ≥0}
    (hb : Tendsto (fun n => b n ⌊(a n : ℝ) * (v : ℝ)⌋₊) atTop (𝓝 (B v)))
    (hvr : r < B v) (_hv : 0 < v) (hr : ∀ᶠ n in atTop, ∃ i, r ≤ b n i) :
    ∀ᶠ n in atTop, (firstGE (b n) r) / (a n : ℝ) ≤
      (⌊(a n : ℝ) * (v : ℝ)⌋₊ : ℝ) / (a n : ℝ) := by
  filter_upwards [hb.eventually (Ioi_mem_nhds hvr), hr, ha.eventually_gt_atTop 0] with
    n hbn htime hapos
  have hle : firstGE (b n) r ≤ ⌊(a n : ℝ) * (v : ℝ)⌋₊ := firstGE_le htime (le_of_lt hbn)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) hapos.le

/-- Midpoints of an ordered pair lie strictly between its endpoints. -/
lemma add_div_two_between {x y : ℝ≥0} (h : x < y) :
    x < (x + y) / 2 ∧ (x + y) / 2 < y := by
  constructor
  · apply (lt_div_iff₀ (by norm_num : (0 : ℝ≥0) < 2)).mpr
    simpa only [add_comm, mul_two] using add_lt_add_right h x
  · apply (div_lt_iff₀ (by norm_num : (0 : ℝ≥0) < 2)).mpr
    simpa only [add_comm, mul_two] using add_lt_add_right h y

/-- At every attained level, first-entrance sampling converges to the inverse of the continuous
strictly increasing limit clock. -/
theorem tendsto_samplingTime {a : ℕ → ℝ≥0} (ha : Tendsto a atTop atTop)
    {b : ℕ → ℕ → ℝ≥0} (B : ℝ≥0 ≃o ℝ≥0)
    (hb : ∀ v : ℝ≥0, Tendsto (fun n => b n ⌊(a n : ℝ) * (v : ℝ)⌋₊) atTop (𝓝 (B v)))
    (hmono : ∀ n, Monotone (b n)) (r : ℝ≥0) (hr : ∀ᶠ n in atTop, ∃ i, r ≤ b n i) :
    Tendsto (fun n => (firstGE (b n) r : ℝ≥0) / a n) atTop (𝓝 (B.symm r)) := by
  let u := B.symm r
  rw [tendsto_order]
  constructor
  · intro x hx
    by_cases hu : u = 0
    · have hx0 : x < (0 : ℝ≥0) := hu ▸ hx
      exact (not_lt_of_ge (zero_le : 0 ≤ x) hx0).elim
    · let v := (x + u) / 2
      obtain ⟨hxv, hvu⟩ := add_div_two_between hx
      have hvr : B v < r := by
        rw [← B.apply_symm_apply r]
        exact B.strictMono hvu
      have hvpos : 0 < v := by
        have hu0 : 0 < u := bot_lt_iff_ne_bot.mpr hu
        dsimp only [v]
        positivity
      have hlo := (eventually_scaled_floor_lt_firstGE ha (hb v) hvr hvpos hr hmono).mono
        fun n hn => hn.le
      have hbt := tendsto_scaled_floor a ha hvpos
      filter_upwards [hlo, hbt.eventually (Ioi_mem_nhds hxv)] with n hn hnv
      calc
        x < (⌊(a n : ℝ) * (v : ℝ)⌋₊ : ℝ) / (a n : ℝ) := hnv
        _ ≤ (firstGE (b n) r : ℝ≥0) / a n := hn
  · intro y hy
    let v := (u + y) / 2
    obtain ⟨huv, hvy⟩ := add_div_two_between hy
    have hvr : r < B v := by
      rw [← B.apply_symm_apply r]
      exact B.strictMono huv
    have hy0 : 0 < y := lt_of_le_of_lt (zero_le : 0 ≤ u) hy
    have hvpos : 0 < v := div_pos (add_pos_of_nonneg_of_pos (zero_le : 0 ≤ u) hy0)
      (by norm_num)
    have hup := eventually_firstGE_le_scaled_floor ha (hb v) hvr hvpos hr
    have hbt := tendsto_scaled_floor a ha hvpos
    filter_upwards [hup, hbt.eventually (Iio_mem_nhds hvy)] with n hn hnv
    exact hn.trans_lt hnv

end K4InverseSampling

end PlanarMapsGrowthFragmentations
