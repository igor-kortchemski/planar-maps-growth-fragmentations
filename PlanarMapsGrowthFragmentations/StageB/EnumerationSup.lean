/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.EnumerationProducts

/-!
# Uniform positive-volume Boltzmann masses

The exponential perimeter loss and polynomial exponential bounds give the positive-volume part of
estimate (2.2). Zero volume has a separate Catalan enumeration, and is not treated in this file.
-/

@[expose] public section

open scoped Real Nat BigOperators

namespace PlanarMapsGrowthFragmentations
namespace StageB
namespace EnumerationSup

private lemma exp_neg_le_factorial_div_pow {x : ℝ} (hx : 0 < x) (m : ℕ) :
    Real.exp (-x) ≤ (m ! : ℝ) / x ^ m := by
  have h := Real.pow_div_factorial_le_exp x hx.le m
  have hf : (0 : ℝ) < m ! := by positivity
  have hm : x ^ m ≤ (m ! : ℝ) * Real.exp x := by
    simpa only [mul_comm] using (div_le_iff₀ hf).mp h
  apply (le_div_iff₀ (pow_pos hx m)).mpr
  calc
    Real.exp (-x) * x ^ m ≤ Real.exp (-x) * ((m ! : ℝ) * Real.exp x) :=
      mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le
    _ = (m ! : ℝ) := by
      calc
        _ = (m ! : ℝ) * (Real.exp (-x) * Real.exp x) := by ring
        _ = _ := by rw [← Real.exp_add]; simp

private lemma pow_neg_five_halves {x : ℝ} (hx : 0 ≤ x) :
    x ^ (-(5 / 2) : ℝ) = 1 / (x ^ 2 * √x) := by
  rw [Real.rpow_neg hx, one_div, show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num,
    Real.rpow_add' hx (by norm_num), Real.sqrt_eq_rpow, Real.rpow_two]

private lemma volumeProbability_cubic_exp_le : ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ n p : ℕ, 1 ≤ n → 1 ≤ p → volumeProbability n p ≤
      K * (p : ℝ) ^ 3 * (n : ℝ) ^ (-(5 / 2 : ℝ)) *
        Real.exp (-c * (p : ℝ) ^ 2 / ((n : ℝ) + 3 * p)) := by
  obtain ⟨K, c, hK, hc, h⟩ := EnumerationProducts.volumeProbability_exp_le
  let a : ℝ := √6 / √Real.pi
  have ha : 0 < a := by positivity
  refine ⟨K * a, c, mul_pos hK ha, hc, fun n p hn hp => ?_⟩
  have hf := (K1Weights.cycleWeight_comparison partitionFunction hp).2
  calc
    volumeProbability n p ≤ K * cycleWeight p * (n : ℝ) ^ (-(5 / 2 : ℝ)) *
        Real.exp (-c * (p : ℝ) ^ 2 / ((n : ℝ) + 3 * p)) := h n p hn hp
    _ ≤ K * (a * (p : ℝ) ^ 3) * (n : ℝ) ^ (-(5 / 2 : ℝ)) *
        Real.exp (-c * (p : ℝ) ^ 2 / ((n : ℝ) + 3 * p)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hf hK.le
    _ = (K * a) * (p : ℝ) ^ 3 * (n : ℝ) ^ (-(5 / 2 : ℝ)) *
        Real.exp (-c * (p : ℝ) ^ 2 / ((n : ℝ) + 3 * p)) := by ring

private lemma small_volume_bound {K c : ℝ} (hK : 0 < K) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ n p : ℕ, 1 ≤ n → n ≤ p → volumeProbability n p ≤
      K * (p : ℝ) ^ 3 * (n : ℝ) ^ (-(5 / 2 : ℝ)) *
        Real.exp (-c * (p : ℝ) ^ 2 / ((n : ℝ) + 3 * p)) →
        volumeProbability n p ≤ C / (p : ℝ) ^ 2 := by
  refine ⟨K * 120 * (4 / c) ^ 5, by positivity, fun n p hn hnp h => ?_⟩
  have hp : 1 ≤ p := hn.trans hnp
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hnpR : (n : ℝ) ≤ p := by exact_mod_cast hnp
  have hx : c * (p : ℝ) / 4 ≤ c * (p : ℝ) ^ 2 / ((n : ℝ) + 3 * p) := by
    rw [show c * (p : ℝ) / 4 = c * (p : ℝ) ^ 2 / (4 * p) by field_simp]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  have hx0 : 0 < c * (p : ℝ) / 4 := by positivity
  have hex : Real.exp (-c * (p : ℝ) ^ 2 / ((n : ℝ) + 3 * p)) ≤
      120 / (c * (p : ℝ) / 4) ^ 5 := by
    calc
      _ = Real.exp (-(c * (p : ℝ) ^ 2 / ((n : ℝ) + 3 * p))) := by congr 1; ring
      _ ≤ Real.exp (-(c * (p : ℝ) / 4)) := Real.exp_le_exp.mpr (neg_le_neg hx)
      _ ≤ _ := by
        convert exp_neg_le_factorial_div_pow hx0 5 using 1
        norm_num [Nat.factorial]
  have hnpow : (n : ℝ) ^ (-(5 / 2 : ℝ)) ≤ 1 := by
    have := Real.rpow_le_rpow_of_nonpos (show (0 : ℝ) < 1 by norm_num) hnR
      (show -(5 / 2 : ℝ) ≤ 0 by norm_num)
    simpa using this
  calc
    volumeProbability n p ≤ _ := h
    _ ≤ K * (p : ℝ) ^ 3 * 1 * (120 / (c * (p : ℝ) / 4) ^ 5) := by
      calc
        _ ≤ K * (p : ℝ) ^ 3 * 1 * Real.exp (-c * (p : ℝ) ^ 2 / ((n : ℝ) + 3 * p)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left hnpow (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left hex (by positivity)
    _ = (K * 120 * (4 / c) ^ 5) / (p : ℝ) ^ 2 := by field_simp

private lemma middle_volume_bound {K c : ℝ} (hK : 0 < K) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ n p : ℕ, 1 ≤ p → p < n → n < p ^ 2 →
      volumeProbability n p ≤ K * (p : ℝ) ^ 3 * (n : ℝ) ^ (-(5 / 2 : ℝ)) *
        Real.exp (-c * (p : ℝ) ^ 2 / ((n : ℝ) + 3 * p)) →
        volumeProbability n p ≤ C / (p : ℝ) ^ 2 := by
  refine ⟨K * 6 * (4 / c) ^ 3, by positivity, fun n p hp hpn hnp h => ?_⟩
  have hn : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hpnR : (p : ℝ) < n := by exact_mod_cast hpn
  have hnpR : (n : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast hnp.le
  have hx : c * (p : ℝ) ^ 2 / (4 * n) ≤ c * (p : ℝ) ^ 2 / ((n : ℝ) + 3 * p) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  have hx0 : 0 < c * (p : ℝ) ^ 2 / (4 * n) := by positivity
  have hex : Real.exp (-c * (p : ℝ) ^ 2 / ((n : ℝ) + 3 * p)) ≤
      6 / (c * (p : ℝ) ^ 2 / (4 * n)) ^ 3 := by
    calc
      _ = Real.exp (-(c * (p : ℝ) ^ 2 / ((n : ℝ) + 3 * p))) := by congr 1; ring
      _ ≤ Real.exp (-(c * (p : ℝ) ^ 2 / (4 * n))) := Real.exp_le_exp.mpr (neg_le_neg hx)
      _ ≤ _ := by
        convert exp_neg_le_factorial_div_pow hx0 3 using 1
        norm_num [Nat.factorial]
  have hsqrt : √(n : ℝ) ≤ p := by
    calc
      _ ≤ √((p : ℝ) ^ 2) := Real.sqrt_le_sqrt hnpR
      _ = p := Real.sqrt_sq (by positivity)
  calc
    volumeProbability n p ≤ _ := h
    _ ≤ K * (p : ℝ) ^ 3 * (n : ℝ) ^ (-(5 / 2 : ℝ)) *
        (6 / (c * (p : ℝ) ^ 2 / (4 * n)) ^ 3) := by
      apply mul_le_mul_of_nonneg_left hex (by positivity)
    _ = (K * 6 * (4 / c) ^ 3) * √(n : ℝ) / (p : ℝ) ^ 3 := by
      rw [pow_neg_five_halves (Nat.cast_nonneg _)]
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hs : √(n : ℝ) ≠ 0 := by positivity
      field_simp
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg n)]
    _ ≤ (K * 6 * (4 / c) ^ 3) / (p : ℝ) ^ 2 := by
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < (p : ℝ) ^ 3)).mpr
      have hmul := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ K * 6 * (4 / c) ^ 3 by positivity)
      calc
        _ ≤ (K * 6 * (4 / c) ^ 3) * p := hmul
        _ = ((K * 6 * (4 / c) ^ 3) / (p : ℝ) ^ 2) * (p : ℝ) ^ 3 := by field_simp

private lemma large_volume_bound {K c : ℝ} (hK : 0 < K) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ n p : ℕ, 1 ≤ p → p ^ 2 ≤ n → volumeProbability n p ≤
      K * (p : ℝ) ^ 3 * (n : ℝ) ^ (-(5 / 2 : ℝ)) *
        Real.exp (-c * (p : ℝ) ^ 2 / ((n : ℝ) + 3 * p)) →
        volumeProbability n p ≤ C / (p : ℝ) ^ 2 := by
  refine ⟨K, hK, fun n p hp hnp h => ?_⟩
  have hn : 1 ≤ n := by have : 0 < p ^ 2 := pow_pos hp 2; omega
  have hpR : (0 : ℝ) < p := by positivity
  have hnpR : ((p ^ 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hnp
  have hnpow : (n : ℝ) ^ (-(5 / 2 : ℝ)) ≤ (p : ℝ) ^ (-5 : ℝ) := by
    calc
      _ ≤ (((p ^ 2 : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hnpR (by norm_num)
      _ = (p : ℝ) ^ (-5 : ℝ) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast_mul hpR.le]
        norm_num
  have hex : Real.exp (-c * (p : ℝ) ^ 2 / ((n : ℝ) + 3 * p)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have hnum : -c * (p : ℝ) ^ 2 ≤ 0 := by
      nlinarith [mul_nonneg hc.le (sq_nonneg (p : ℝ))]
    have hden : 0 ≤ (n : ℝ) + 3 * p := by positivity
    exact div_nonpos_of_nonpos_of_nonneg hnum hden
  calc
    volumeProbability n p ≤ _ := h
    _ ≤ K * (p : ℝ) ^ 3 * (p : ℝ) ^ (-5 : ℝ) * 1 := by
      calc
        _ ≤ K * (p : ℝ) ^ 3 * (p : ℝ) ^ (-5 : ℝ) *
            Real.exp (-c * (p : ℝ) ^ 2 / ((n : ℝ) + 3 * p)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left hnpow (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left hex (by positivity)
    _ = K / (p : ℝ) ^ 2 := by
      rw [show (-5 : ℝ) = -(5 : ℕ) by norm_num, Real.rpow_neg hpR.le, Real.rpow_natCast]
      field_simp

/-- Uniform `p⁻²` bound at every positive volume. This is the `n ≥ 1` part of estimate (2.2). -/
theorem volumeProbability_le_const_div_sq_of_pos : ∃ C : ℝ, 0 < C ∧ ∀ n p : ℕ,
    1 ≤ n → 1 ≤ p → volumeProbability n p ≤ C / (p : ℝ) ^ 2 := by
  obtain ⟨K, c, hK, hc, h⟩ := volumeProbability_cubic_exp_le
  obtain ⟨C₁, hC₁, hs⟩ := small_volume_bound hK hc
  obtain ⟨C₂, hC₂, hm⟩ := middle_volume_bound hK hc
  obtain ⟨C₃, hC₃, hl⟩ := large_volume_bound hK hc
  refine ⟨max C₁ (max C₂ C₃), lt_max_of_lt_left hC₁, fun n p hn hp => ?_⟩
  have hC1 : C₁ ≤ max C₁ (max C₂ C₃) := le_max_left _ _
  have hC2 : C₂ ≤ max C₁ (max C₂ C₃) := (le_max_left _ _).trans (le_max_right _ _)
  have hC3 : C₃ ≤ max C₁ (max C₂ C₃) := (le_max_right _ _).trans (le_max_right _ _)
  rcases lt_trichotomy n p with hnp | rfl | hpn
  · exact (hs n p hn hnp.le (h n p hn hp)).trans
      (div_le_div_of_nonneg_right hC1 (by positivity))
  · exact (hs n n hn le_rfl (h n n hn hp)).trans
      (div_le_div_of_nonneg_right hC1 (by positivity))
  · by_cases hnp : n < p ^ 2
    · exact (hm n p hp hpn hnp (h n p hn hp)).trans
        (div_le_div_of_nonneg_right hC2 (by positivity))
    · exact (hl n p hp (le_of_not_gt hnp) (h n p hn hp)).trans
        (div_le_div_of_nonneg_right hC3 (by positivity))

end EnumerationSup
end StageB
end PlanarMapsGrowthFragmentations
