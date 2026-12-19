/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma10Cubic
public import PlanarMapsGrowthFragmentations.Results.PartitionFunction

/-!
# An inverse-perimeter estimate from the logarithmic step law
-/

@[expose] public section

open Filter MeasureTheory Asymptotics
open scoped BigOperators Topology

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open Lemma10Proof K1Weights

private theorem exp_compensated_bigO (b : ℝ) :
    (fun x : ℝ => Real.exp (-b * x) - 1 + b * x) =O[𝓝 0] (fun x => x ^ 2) := by
  have hc : Tendsto (fun x : ℝ => -b * x) (𝓝 0) (𝓝 0) :=
    (continuous_const.mul continuous_id).tendsto' 0 0 (by simp)
  have he := (Real.exp_sub_sum_range_isBigO_pow 2).comp_tendsto hc
  have hscale : (fun x : ℝ => (-b * x) ^ 2) =O[𝓝 0] (fun x => x ^ 2) := by
    simpa only [mul_pow] using (isBigO_refl (fun x : ℝ => x ^ 2) (𝓝 0)).const_mul_left ((-b) ^ 2)
  exact (he.congr_left fun x => by
    simp [Finset.sum_range_succ]
    ring).trans hscale

private theorem inverseRatio_compensation (b : ℝ) {p : ℕ} (hp : 3 ≤ p) :
    (∫ x, Real.exp (-b * x) - 1 + b * x ∂logStepLaw p) -
      b * (∫ x in Set.Icc (-1 : ℝ) 1, x ∂logStepLaw p) =
      (∫ x, Real.exp (-b * x) ∂logStepLaw p) - 1 := by
  rw [integral_logStepLaw_restrict partitionFunction hp]
  simp only [integral_logStepLaw partitionFunction hp]
  have hmass := peeling_probabilities partitionFunction (show 1 ≤ p by omega)
  simp only [show p ≠ 2 by omega, ite_false, add_zero] at hmass
  simp only [mul_add, mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.mul_sum]
  have hsum : (∑ k ∈ Finset.range p,
      bSplit p k * (b * Real.log (↑(max (k + 1) (p - k)) / ↑p))) =
      ∑ k ∈ Finset.range p, b * (bSplit p k * Real.log (↑(max (k + 1) (p - k)) / ↑p)) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum]
  linear_combination -hmass

/-- The locally largest Boltzmann chain has normalized inverse-power moment at most
`1 + C p^(-3/2)` for every perimeter at least three. In the logarithmic step law,
`exp (-b*x)` is the ratio of the successor and current inverse powers. -/
theorem inverseRatio_bound (b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, 3 ≤ p →
      (∫ x, Real.exp (-b * x) ∂logStepLaw p) ≤ 1 + C * (p : ℝ) ^ (-(3 / 2) : ℝ) := by
  let f (p : ℕ) := (p : ℝ) ^ (3 / 2 : ℝ) *
    ((∫ x, Real.exp (-b * x) ∂logStepLaw p) - 1)
  have h₁ := tendsto_log_test partitionFunction
    (by fun_prop : Continuous (fun x : ℝ => Real.exp (-b * x) - 1 + b * x))
    (exp_compensated_bigO b)
  have h₂ := (tendsto_truncated_log partitionFunction).const_mul b
  have hlim : Tendsto f atTop (𝓝 _) := (h₁.sub h₂).congr' (by
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with p hp
    dsimp [f]
    rw [← inverseRatio_compensation b hp]
    ring)
  obtain ⟨l, hl⟩ : ∃ l : ℝ, Tendsto f atTop (𝓝 l) := ⟨_, hlim⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hl.eventually_lt_const (lt_add_one l))
  let C := 1 + max (l + 1) 0 + ∑ j ∈ Finset.range N, |f j|
  have hsum : 0 ≤ ∑ j ∈ Finset.range N, |f j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hmax : 0 ≤ max (l + 1) 0 := le_max_right _ _
  refine ⟨C, by dsimp [C]; linarith, fun p hp => ?_⟩
  have hf : f p ≤ C := by
    by_cases hn : N ≤ p
    · have h := hN p hn
      dsimp [C]
      linarith [le_max_left (l + 1) 0]
    · have h := Finset.single_le_sum (f := fun j => |f j|) (fun j _ => abs_nonneg (f j))
        (Finset.mem_range.mpr (lt_of_not_ge hn))
      dsimp [C]
      linarith [le_abs_self (f p)]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hh : (∫ x, Real.exp (-b * x) ∂logStepLaw p) - 1 ≤ C / (p : ℝ) ^ (3 / 2 : ℝ) := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hp0 _)).mpr
    simpa only [f, mul_comm] using hf
  rw [Real.rpow_neg hp0.le, ← div_eq_mul_inv]
  linarith

/-- The expected inverse power after one locally largest peel obeys the inverse
perimeter barrier estimate. At perimeter at least three, closure has zero probability. -/
theorem largest_inverse_power_step (b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, 3 ≤ p →
      bNew p * (p + 1 : ℝ) ^ (-b) +
        (∑ k ∈ Finset.range p, bSplit p k * ((max (k + 1) (p - k) : ℕ) : ℝ) ^ (-b)) ≤
        (p : ℝ) ^ (-b) * (1 + C * (p : ℝ) ^ (-(3 / 2) : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := inverseRatio_bound b
  refine ⟨C, hC, fun p hp => ?_⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have he (q : ℝ) (hq : 0 < q) :
      Real.exp (-b * Real.log (q / p)) = q ^ (-b) / (p : ℝ) ^ (-b) := by
    rw [← Real.div_rpow hq.le hp0.le, Real.rpow_def_of_pos (div_pos hq hp0), mul_comm]
  have h := hbound p hp
  rw [integral_logStepLaw partitionFunction hp, he _ (by positivity)] at h
  have hsum : (∑ k ∈ Finset.range p,
        bSplit p k * Real.exp (-b * Real.log (↑(max (k + 1) (p - k)) / ↑p))) =
      (∑ k ∈ Finset.range p, bSplit p k * (↑(max (k + 1) (p - k)) : ℝ) ^ (-b)) /
        (p : ℝ) ^ (-b) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    rw [he _ (by positivity), mul_div_assoc]
  rw [hsum, ← mul_div_assoc, ← add_div] at h
  rw [mul_comm ((p : ℝ) ^ (-b))]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hp0 _)).mp h

end LemmaF
end PlanarMapsGrowthFragmentations
