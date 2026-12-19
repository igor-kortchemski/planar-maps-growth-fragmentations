/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import PlanarMapsGrowthFragmentations.Proofs.Lemma13Inputs

/-!
# Integrating the floor-mesh perimeter path

The reciprocal integral is the discrete additive functional plus a single partial interval.
-/

@[expose] public section

open Set MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma13Geometry

private theorem floor_mesh_const {a : ℝ} (ha : 0 < a) {k : ℕ} {u : ℝ}
    (hu : u ∈ Ioo ((k : ℝ) / a) (((k : ℝ) + 1) / a)) :
    ⌊a * u⌋₊ = k := by
  have hlo := (div_lt_iff₀ ha).mp hu.1
  have hhi := (lt_div_iff₀ ha).mp hu.2
  have hu0 : 0 ≤ u := (div_nonneg (Nat.cast_nonneg _) ha.le).trans hu.1.le
  rw [mul_comm] at hlo hhi
  apply le_antisymm
  · have hh : ⌊a * u⌋₊ < k + 1 := (Nat.floor_lt (by positivity)).mpr (by exact_mod_cast hhi)
    omega
  · exact Nat.le_floor hlo.le

private theorem interval_mesh {a : ℝ} (ha : 0 < a) (F : ℕ → ℝ) {k : ℕ} {b : ℝ}
    (hb : (k : ℝ) / a ≤ b) (hb' : b ≤ ((k : ℝ) + 1) / a) :
    IntervalIntegrable (fun u : ℝ => F ⌊a * u⌋₊) volume (k / a) b ∧
    (∫ u in (k : ℝ) / a..b, F ⌊a * u⌋₊) = (b - k / a) * F k := by
  have he : EqOn (fun u : ℝ => F ⌊a * u⌋₊) (fun _ => F k) (Ioo ((k : ℝ) / a) b) :=
    fun u hu => congrArg F (floor_mesh_const ha ⟨hu.1, hu.2.trans_le hb'⟩)
  constructor
  · apply IntervalIntegrable.congr_uIoo intervalIntegrable_const
    rwa [uIoo_of_le hb, eqOn_comm]
  · rw [intervalIntegral.integral_congr_Ioo_of_le hb he, intervalIntegral.integral_const,
      smul_eq_mul]

/-- Integrating a floor-mesh function gives the sum of its complete mesh cells and the final
partial cell. -/
theorem integral_floor_mesh {a : ℝ} (ha : 0 < a) (F : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let n := ⌊a * t⌋₊
    (∫ u in (0 : ℝ)..t, F ⌊a * u⌋₊) =
      (∑ i ∈ Finset.range n, F i) / a + (t - n / a) * F n := by
  dsimp only
  set n := ⌊a * t⌋₊ with hn
  have hab (k : ℕ) : (k : ℝ) / a ≤ (((k : ℝ) + 1) / a) :=
    div_le_div_of_nonneg_right (by linarith) ha.le
  have h₁ (k : ℕ) : IntervalIntegrable (fun u : ℝ => F ⌊a * u⌋₊)
      volume (k / a) ((↑(k + 1) : ℝ) / a) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (interval_mesh ha F (hab k) le_rfl).1
  have h₂ : (n : ℝ) / a ≤ t := (div_le_iff₀ ha).mpr (by
    rw [mul_comm]
    exact Nat.floor_le (mul_nonneg ha.le ht))
  have h₃ : t ≤ ((n : ℝ) + 1) / a := (le_div_iff₀ ha).mpr (by
    rw [mul_comm]
    exact (Nat.lt_floor_add_one (a * t)).le)
  have he := interval_mesh ha F h₂ h₃
  have hin : IntervalIntegrable (fun u : ℝ => F ⌊a * u⌋₊) volume 0 (n / a) := by
    simpa only [Nat.cast_zero, zero_div] using
      IntervalIntegrable.trans_iterate_Ico (a := fun k : ℕ => (k : ℝ) / a) (Nat.zero_le n)
        (fun k _ => h₁ k)
  have hs : (∫ u in (0 : ℝ)..(n : ℝ) / a, F ⌊a * u⌋₊) =
      (∑ i ∈ Finset.range n, F i) / a := by
    have H := intervalIntegral.sum_integral_adjacent_intervals_Ico
      (a := fun k : ℕ => (k : ℝ) / a) (Nat.zero_le n) (fun k _ => h₁ k)
    rw [Nat.cast_zero, zero_div, Nat.Ico_zero_eq_range] at H
    rw [← H, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.cast_add, Nat.cast_one, (interval_mesh ha F (hab k) le_rfl).2]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals hin he.1, hs, he.2]

/-- The incomplete mesh cell contributes at most one mesh width times the bound on its
integrand. -/
theorem abs_integral_floor_mesh_sub_le {a B : ℝ} (ha : 0 < a) (F : ℕ → ℝ) {t : ℝ}
    (ht : 0 ≤ t) (hB : 0 ≤ B)
    (hF : t ≠ (⌊a * t⌋₊ : ℝ) / a → |F ⌊a * t⌋₊| ≤ B) :
    |(∫ u in (0 : ℝ)..t, F ⌊a * u⌋₊) - (∑ i ∈ Finset.range ⌊a * t⌋₊, F i) / a| ≤ B / a := by
  rw [integral_floor_mesh ha F ht, add_sub_cancel_left]
  by_cases h : t = (⌊a * t⌋₊ : ℝ) / a
  · have he : t - (⌊a * t⌋₊ : ℝ) / a = 0 := sub_eq_zero.mpr h
    rw [he, zero_mul, abs_zero]
    positivity
  · have hp : (⌊a * t⌋₊ : ℝ) / a ≤ t := (div_le_iff₀ ha).mpr (by
      rw [mul_comm]
      exact Nat.floor_le (mul_nonneg ht ha.le))
    have hu : t - (⌊a * t⌋₊ : ℝ) / a ≤ 1 / a := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ ha, mul_comm t]
      exact (Nat.lt_floor_add_one (a * t)).le.trans (by linarith)
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hp)]
    exact (mul_le_mul hu (hF h) (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- Stopping a floor-mesh path at a grid point stops the discrete index at the corresponding
integer. -/
theorem floor_min_mesh {a : ℝ} (ha : 0 < a) {t : ℝ} (τ : ℕ) :
    ⌊a * min t ((τ : ℝ) / a)⌋₊ = min ⌊a * t⌋₊ τ := by
  have he : a * ((τ : ℝ) / a) = (τ : ℝ) := by field_simp
  by_cases hh : t ≤ (τ : ℝ) / a
  · rw [min_eq_left hh, min_eq_left]
    exact Nat.floor_le_of_le (he ▸ mul_le_mul_of_nonneg_left hh ha.le)
  · have hh' : (τ : ℝ) / a ≤ t := le_of_not_ge hh
    rw [min_eq_right hh', he, Nat.floor_natCast, min_eq_right]
    exact Nat.le_floor (he ▸ mul_le_mul_of_nonneg_left hh' ha.le)

/-- The stopped reciprocal integral differs from the discrete reciprocal sum only by the
last incomplete mesh cell. This uses the perimeter lower bound strictly before entrance. -/
theorem abs_stopped_reciprocal_mesh_sub_le {a p ε : ℝ}
    (ha : 0 < a) (hp : 0 < p) (hε : 0 < ε) (P : ℕ → ℕ) (τ : ℕ)
    (hP : ∀ i < τ, ε * p ≤ (P i : ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    |(∫ u in (0 : ℝ)..min t ((τ : ℝ) / a), 1 / ((P ⌊a * u⌋₊ : ℝ) / p)) -
      (p / a) * (∑ i ∈ Finset.range (min ⌊a * t⌋₊ τ), 1 / (P i : ℝ))| ≤ 1 / ε / a := by
  have hτ : 0 ≤ (τ : ℝ) / a := by positivity
  let u := min t ((τ : ℝ) / a)
  have hu : 0 ≤ u := le_min ht hτ
  have htail : u ≠ (⌊a * u⌋₊ : ℝ) / a → |1 / ((P ⌊a * u⌋₊ : ℝ) / p)| ≤ 1 / ε := by
    intro hne
    have hu' : u < (τ : ℝ) / a := by
      refine lt_of_le_of_ne (min_le_right ..) ?_
      intro he
      apply hne
      conv_rhs => rw [he]
      have hscale : a * ((τ : ℝ) / a) = τ := by field_simp
      rw [hscale, Nat.floor_natCast]
      exact he
    have hidx : ⌊a * u⌋₊ < τ := (Nat.floor_lt (by positivity)).mpr (by
      rw [mul_comm]
      exact (lt_div_iff₀ ha).mp hu')
    have hlow : ε ≤ (P ⌊a * u⌋₊ : ℝ) / p := (le_div_iff₀ hp).mpr (hP _ hidx)
    rw [abs_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le hε hlow
  have he := abs_integral_floor_mesh_sub_le ha (fun i => 1 / ((P i : ℝ) / p)) hu
    (by positivity : 0 ≤ 1 / ε) htail
  rw [show ⌊a * u⌋₊ = min ⌊a * t⌋₊ τ from floor_min_mesh ha τ] at he
  have hsum : (∑ i ∈ Finset.range (min ⌊a * t⌋₊ τ), 1 / ((P i : ℝ) / p)) / a =
      (p / a) * (∑ i ∈ Finset.range (min ⌊a * t⌋₊ τ), 1 / (P i : ℝ)) := by
    simp only [one_div_div, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rwa [hsum] at he

/-- If the sequence first enters at index `k`, the floor-mesh path first enters at
the left endpoint of cell `k`. -/
theorem lowerEntrance_floor_of_first {a ε : ℝ} (ha : 0 < a) {F : ℕ → ℝ} {k : ℕ}
    (hk : F k ≤ ε) (hbefore : ∀ i < k, ε < F i) :
    lowerEntrance ε (fun t => F ⌊a * t⌋₊) = ENNReal.ofReal ((k : ℝ) / a) := by
  let t₀ : ℝ≥0 := ⟨(k : ℝ) / a, by positivity⟩
  have ht₀ : (t₀ : ℝ≥0∞) = ENNReal.ofReal ((k : ℝ) / a) :=
    ENNReal.ofReal_coe_nnreal.symm
  rw [← ht₀]
  apply le_antisymm
  · have hscale : a * (t₀ : ℝ) = k := by
      change a * ((k : ℝ) / a) = k
      field_simp
    exact iInf_le_of_le t₀ (iInf_le _ (by simpa only [hscale, Nat.floor_natCast] using hk))
  · apply le_iInf₂
    intro t ht
    have hh : k ≤ ⌊a * (t : ℝ)⌋₊ := le_of_not_gt fun h => (hbefore _ h).not_ge ht
    have hle := (Nat.le_floor_iff (by positivity : 0 ≤ a * (t : ℝ))).mp hh
    rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    change (k : ℝ) / a ≤ t
    rw [div_le_iff₀ ha, mul_comm]
    exact hle

end Lemma13Geometry
end PlanarMapsGrowthFragmentations
