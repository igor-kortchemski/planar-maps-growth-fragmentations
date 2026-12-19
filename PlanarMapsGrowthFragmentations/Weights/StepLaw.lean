/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Weights.DriftBounds

/-!
# Logarithmic step integrals as sums over peeling outcomes
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations
namespace K1Weights

open Finset MeasureTheory
open scoped ENNReal

private lemma weighted_atom {p a b : ℕ} (ha : a ∈ Icc 1 (p + 1)) (hb : b < p + 2)
    (F : ℕ → ℝ) (r : ℝ) :
    (∑ q ∈ Icc 1 (p + 1), ∑ d ∈ range (p + 2),
      (if (q, d) = (a, b) then r else 0) * F q) = r * F a := by
  calc
    _ = ∑ q ∈ Icc 1 (p + 1), if q = a then r * F q else 0 := by
      apply sum_congr rfl
      intro q _
      by_cases h : q = a
      · subst q
        simp [Prod.ext_iff, hb, ite_mul]
      · simp [Prod.ext_iff, h]
    _ = _ := by simp [sum_ite_eq', ha]

private lemma weighted_kernel_sum {p : ℕ} (hp : 3 ≤ p) (F : ℕ → ℝ) :
    (∑ q ∈ Icc 1 (p + 1), kernel p q * F q) =
      bNew p * F (p + 1) + ∑ k ∈ range p, bSplit p k * F (max (k + 1) (p - k)) := by
  have hp0 : p ≠ 0 := by omega
  have hp2 : p ≠ 2 := by omega
  have hsplit (k : ℕ) (hk : k ∈ range p) :
      max (k + 1) (p - k) ∈ Icc 1 (p + 1) ∧ min (k + 1) (p - k) < p + 2 := by
    have hk' := mem_range.mp hk
    have hlo := le_max_left (k + 1) (p - k)
    have hhi : max (k + 1) (p - k) ≤ p + 1 := max_le (by omega) (by omega)
    have hmin := min_le_left (k + 1) (p - k)
    exact ⟨mem_Icc.mpr ⟨by omega, hhi⟩, by omega⟩
  have hsum :
      (∑ q ∈ Icc 1 (p + 1), ∑ d ∈ range (p + 2), ∑ k ∈ range p,
        (if (q, d) = (max (k + 1) (p - k), min (k + 1) (p - k))
          then bSplit p k else 0) * F q) =
      ∑ k ∈ range p, bSplit p k * F (max (k + 1) (p - k)) := by
    calc
      _ = ∑ q ∈ Icc 1 (p + 1), ∑ k ∈ range p, ∑ d ∈ range (p + 2),
          (if (q, d) = (max (k + 1) (p - k), min (k + 1) (p - k))
            then bSplit p k else 0) * F q := by
        apply sum_congr rfl
        intro q _
        rw [sum_comm]
      _ = ∑ k ∈ range p, ∑ q ∈ Icc 1 (p + 1), ∑ d ∈ range (p + 2),
          (if (q, d) = (max (k + 1) (p - k), min (k + 1) (p - k))
            then bSplit p k else 0) * F q := sum_comm
      _ = _ := sum_congr rfl fun k hk =>
        weighted_atom (hsplit k hk).1 (hsplit k hk).2 F (bSplit p k)
  simp only [kernel, markedKernel, hp0, hp2, false_and, ite_false, add_zero, sum_mul,
    add_mul, sum_add_distrib]
  rw [hsum, weighted_atom (mem_Icc.mpr ⟨by omega, le_rfl⟩) (by omega) F (bNew p)]

/-- Integrating the logarithmic step law gives a finite sum over ordered peeling outcomes. -/
theorem integral_logStepLaw (hZ : PartitionFunction) {p : ℕ} (hp : 3 ≤ p) (F : ℝ → ℝ) :
    (∫ x, F x ∂logStepLaw p) =
      bNew p * F (Real.log ((p + 1 : ℝ) / p)) +
        ∑ k ∈ range p, bSplit p k * F (Real.log ((max (k + 1) (p - k) : ℕ) / (p : ℝ))) := by
  unfold logStepLaw
  rw [integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal (kernel_nonneg hZ p _)]
    simpa only [Nat.cast_add, Nat.cast_one] using
      weighted_kernel_sum hp (fun q => F (Real.log ((q : ℝ) / p)))
  · intro q _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private lemma log_mem_unit {p q : ℕ} (hp : 1 ≤ p) (hlo : p ≤ 2 * q) (hhi : q ≤ p + 1) :
    Real.log ((q : ℝ) / p) ∈ Set.Icc (-1 : ℝ) 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hlo' : (p : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hlo
  have hhi' : (q : ℝ) ≤ 2 * (p : ℝ) := by
    exact_mod_cast (show q ≤ 2 * p by omega)
  have ha : (1 / 2 : ℝ) ≤ (q : ℝ) / p := (le_div_iff₀ hp0).mpr (by linarith)
  have hb : (q : ℝ) / p ≤ 2 := (div_le_iff₀ hp0).mpr hhi'
  have hc : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  refine ⟨?_, (Real.log_le_log (by linarith) hb).trans hc⟩
  have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) ha
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at hh
  exact (neg_le_neg hc).trans hh

/-- For perimeters at least three, the logarithmic step lies in the interval `[-1,1]`. -/
theorem integral_logStepLaw_restrict (hZ : PartitionFunction) {p : ℕ} (hp : 3 ≤ p)
    (F : ℝ → ℝ) :
    (∫ x in Set.Icc (-1 : ℝ) 1, F x ∂logStepLaw p) = ∫ x, F x ∂logStepLaw p := by
  rw [← integral_indicator measurableSet_Icc, integral_logStepLaw hZ hp,
    integral_logStepLaw hZ hp]
  have hnew := log_mem_unit (q := p + 1) (by omega) (by omega) le_rfl
  rw [Nat.cast_add, Nat.cast_one] at hnew
  rw [Set.indicator_of_mem hnew]
  congr 1
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  have hlo := le_max_left (k + 1) (p - k)
  have hhi := le_max_right (k + 1) (p - k)
  have hall := log_mem_unit (p := p) (q := max (k + 1) (p - k)) (by omega) (by omega)
    (max_le (by omega) (by omega))
  rw [Set.indicator_of_mem hall]

end K1Weights
end PlanarMapsGrowthFragmentations
