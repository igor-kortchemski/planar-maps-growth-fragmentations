/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.ChainLimitTrajectory
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# The one-step inequality for the cubic perimeter weight
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal NNReal Real

namespace PlanarMapsGrowthFragmentations.D61

theorem cycleWeight_nonneg (m : ℕ) : 0 ≤ cycleWeight m := by
  cases m with
  | zero => simp [cycleWeight, C]
  | succ m =>
    have h := (K1Weights.cycleWeight_comparison partitionFunction
      (show 1 ≤ m + 1 by omega)).1
    exact (by positivity : 0 ≤ (√6 / (18 * √Real.pi)) * (m + 1 : ℝ) ^ 3).trans
      (by simpa using h)

private theorem cycleWeight_zero : cycleWeight 0 = 0 := by simp [cycleWeight, C]

private theorem weighted_atom {m a b : ℕ} (ha : a < m + 2) (hb : b < m + 2) (r : ℝ) :
    (∑ q ∈ range (m + 2), ∑ d ∈ range (m + 2),
      (if (q, d) = (a, b) then r else 0) * cycleWeight q) = r * cycleWeight a := by
  calc
    _ = ∑ q ∈ range (m + 2), if q = a then r * cycleWeight q else 0 := by
      apply sum_congr rfl
      intro q _
      by_cases h : q = a
      · subst q
        simp [Prod.ext_iff, hb, ite_mul]
      · simp [Prod.ext_iff, h]
    _ = _ := by simp [sum_ite_eq', ha]

private theorem weighted_row {m : ℕ} (hm : 1 ≤ m) :
    (∑ q ∈ range (m + 2), kernel m q * cycleWeight q) ≤ cycleWeight m := by
  have hc : ∀ q d : ℕ,
      (if m = 2 ∧ (q, d) = (0, 0) then bClose else 0) * cycleWeight q = 0 := by
    intro q d
    split_ifs with h
    · have hq : q = 0 := congrArg Prod.fst h.2
      rw [hq, cycleWeight_zero, mul_zero]
    · rw [zero_mul]
  have hs : (∑ q ∈ range (m + 2), ∑ d ∈ range (m + 2), ∑ k ∈ range m,
        (if (q, d) = (max (k + 1) (m - k), min (k + 1) (m - k)) then bSplit m k else 0) *
          cycleWeight q) =
      ∑ k ∈ range m, bSplit m k * cycleWeight (max (k + 1) (m - k)) := by
    calc
      _ = ∑ q ∈ range (m + 2), ∑ k ∈ range m, ∑ d ∈ range (m + 2),
          (if (q, d) = (max (k + 1) (m - k), min (k + 1) (m - k)) then bSplit m k else 0) *
            cycleWeight q := by
        apply sum_congr rfl
        intro q _
        exact sum_comm
      _ = ∑ k ∈ range m, ∑ q ∈ range (m + 2), ∑ d ∈ range (m + 2),
          (if (q, d) = (max (k + 1) (m - k), min (k + 1) (m - k)) then bSplit m k else 0) *
            cycleWeight q := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro k hk
        have hkm := mem_range.mp hk
        exact weighted_atom (max_lt (by omega) (by omega))
          ((min_le_left (k + 1) (m - k)).trans_lt (by omega)) (bSplit m k)
  simp only [kernel, markedKernel, show m ≠ 0 by omega, ite_false, sum_mul, add_mul, hc,
    sum_add_distrib, sum_const_zero, add_zero]
  rw [hs, weighted_atom (by omega : m + 1 < m + 2) (by omega : 0 < m + 2) (bNew m),
    ← K1Weights.cycleWeight_mean partitionFunction hm]
  refine add_le_add le_rfl ?_
  apply sum_le_sum
  intro k hk
  apply mul_le_mul_of_nonneg_left _ (K1Weights.bSplit_nonneg partitionFunction hm (mem_range.mp hk))
  rcases le_total (k + 1) (m - k) with h | h
  · rw [max_eq_right h]
    linarith [cycleWeight_nonneg (k + 1)]
  · rw [max_eq_left h]
    linarith [cycleWeight_nonneg (m - k)]

private theorem kernel_eq_zero_of_large {m q : ℕ} (hq : m + 2 ≤ q) : kernel m q = 0 := by
  unfold kernel
  apply sum_eq_zero
  intro d hd
  have hn : (q, d) ≠ (m + 1, 0) := by
    intro h
    have := congrArg Prod.fst h
    omega
  have hc : (q, d) ≠ (0, 0) := by
    intro h
    have := congrArg Prod.fst h
    omega
  simp only [markedKernel, hn, hc, ite_false, and_false, zero_add]
  split
  · rfl
  · apply sum_eq_zero
    intro k hk
    apply ite_eq_right
    intro he
    have h := congrArg Prod.fst he
    have hkm := mem_range.mp hk
    have hu : max (k + 1) (m - k) ≤ m := max_le (by omega) (by omega)
    omega

/-- Keeping the larger child makes the cubic perimeter weight superharmonic. -/
theorem weight_row_bound (m : ℕ) :
    (∑' q, perimeterKernel m {q} * ENNReal.ofReal (cycleWeight q)) ≤
      ENNReal.ofReal (cycleWeight m) := by
  have hz (q : ℕ) (hq : q ∉ range (m + 2)) :
      perimeterKernel m {q} * ENNReal.ofReal (cycleWeight q) = 0 := by
    rw [perimeterKernel_singleton, kernel_eq_zero_of_large (by
      simpa only [mem_range, not_lt] using hq), ENNReal.ofReal_zero, zero_mul]
  rw [tsum_eq_sum hz]
  simp_rw [perimeterKernel_singleton, ← ENNReal.ofReal_mul
    (K1Weights.kernel_nonneg partitionFunction _ _)]
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun q _ => mul_nonneg (K1Weights.kernel_nonneg partitionFunction _ _) (cycleWeight_nonneg q))]
  apply ENNReal.ofReal_le_ofReal
  cases m with
  | zero =>
    simp [Finset.sum_range_succ, kernel, markedKernel, cycleWeight_zero]
  | succ m => exact weighted_row (by omega)

end PlanarMapsGrowthFragmentations.D61
