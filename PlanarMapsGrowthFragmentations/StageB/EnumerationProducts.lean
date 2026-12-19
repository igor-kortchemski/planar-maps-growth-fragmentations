/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.EnumerationBasic

/-!
# Exponential perimeter products for the normalized census

The exact perimeter ratios are bounded above by exponentials. The resulting estimate is the
exponential estimate (2.6), with fully explicit (but unoptimized) constants.
-/

@[expose] public section

open scoped Real Nat BigOperators

namespace PlanarMapsGrowthFragmentations
namespace StageB
namespace EnumerationProducts

private lemma criticalWeight_pos : 0 < criticalWeight := by
  unfold criticalWeight
  positivity

private lemma ncard_pos {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    0 < (triangulations n p).ncard := by
  have he := enumeration n p hp (by intro h; cases h; omega)
  have hr : 0 < 4 ^ n * p * (2 * p)! * (2 * p + 3 * n - 5)‼ := by positivity
  have hne : 4 * p ! ^ 2 * n ! * (2 * p + n - 1)‼ * (triangulations n p).ncard ≠ 0 := by
    rw [he]
    exact hr.ne'
  exact Nat.pos_of_ne_zero fun hz => hne (by simp [hz])

private lemma normalizedCount_pos' {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    0 < normalizedCount n p := by
  unfold normalizedCount
  exact div_pos (mul_pos (pow_pos criticalWeight_pos _) (by exact_mod_cast ncard_pos hn hp))
    (K1Weights.C_pos hp)

private lemma ratio_eq (n p : ℕ) :
    (3 * (n : ℝ) + 2 * p - 3) / (3 * ((n : ℝ) + 2 * p + 1)) =
      1 - perimeterLoss n p := by
  unfold perimeterLoss
  have hd : 3 * ((n : ℝ) + 2 * p + 1) ≠ 0 := by positivity
  field_simp
  ring

private lemma normalizedCount_eq_prod' {n : ℕ} (hn : 1 ≤ n) (p : ℕ) (hp : 1 ≤ p) :
    normalizedCount n p = normalizedCount n 1 *
      ∏ j ∈ Finset.range (p - 1), (1 - perimeterLoss n (j + 1)) := by
  induction p, hp using Nat.le_induction with
  | base => simp
  | succ p hp ih =>
    rw [Nat.add_sub_cancel]
    conv_rhs => rw [show p = (p - 1) + 1 by omega, Finset.prod_range_succ]
    have hsu : normalizedCount n (p + 1) =
        ((3 * (n : ℝ) + 2 * p - 3) / (3 * ((n : ℝ) + 2 * p + 1))) *
          normalizedCount n p :=
      (div_eq_iff (normalizedCount_pos' hn hp).ne').mp (normalizedCount_succ_div hn hp)
    rw [← mul_assoc, ← ih, hsu, ratio_eq]
    have hidx : p - 1 + 1 = p := by omega
    rw [hidx]
    ring

/-- Positivity of every normalized positive-volume census. -/
theorem normalizedCount_pos {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    0 < normalizedCount n p := normalizedCount_pos' hn hp

/-- Telescoped perimeter product for the normalized census. -/
theorem normalizedCount_eq_product {n : ℕ} (hn : 1 ≤ n) (p : ℕ) (hp : 1 ≤ p) :
    normalizedCount n p = normalizedCount n 1 *
      ∏ j ∈ Finset.range (p - 1), (1 - perimeterLoss n (j + 1)) :=
  normalizedCount_eq_prod' hn p hp

private lemma normalizedCount_le_exp {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    normalizedCount n p ≤ normalizedCount n 1 *
      Real.exp (-∑ j ∈ Finset.range (p - 1), perimeterLoss n (j + 1)) := by
  rw [normalizedCount_eq_prod' hn p hp]
  calc
    _ ≤ normalizedCount n 1 *
        ∏ j ∈ Finset.range (p - 1), Real.exp (-perimeterLoss n (j + 1)) := by
      apply mul_le_mul_of_nonneg_left _ (normalizedCount_pos' hn le_rfl).le
      apply Finset.prod_le_prod₀
      · intro j hj
        rw [← ratio_eq]
        have hr : 0 < (3 * (n : ℝ) + 2 * (j + 1) - 3) /
            (3 * ((n : ℝ) + 2 * (j + 1) + 1)) := by
          apply div_pos _ (by positivity)
          have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith
        simpa only [Nat.cast_add, Nat.cast_one] using hr.le
      · intro j hj
        exact Real.one_sub_le_exp_neg _
    _ = _ := by rw [← Real.exp_sum, ← Finset.sum_neg_distrib]

private lemma volumeProbability_eq_cycleWeight {n p : ℕ} (hp : 1 ≤ p) :
    volumeProbability n p = cycleWeight p * normalizedCount n p := by
  unfold volumeProbability cycleWeight normalizedCount
  have hC : C p ≠ 0 := (K1Weights.C_pos hp).ne'
  field_simp

private lemma normalizedCount_one_upper : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
    normalizedCount n 1 ≤ K * (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
  obtain ⟨K, hK, h⟩ := volumeProbability_le
  refine ⟨K, hK, fun n hn => ?_⟩
  have hf : 0 < cycleWeight 1 :=
    div_pos (K1Weights.C_pos le_rfl) (K1Weights.Z_pos partitionFunction le_rfl)
  have hh := h n 1 hn le_rfl
  rw [volumeProbability_eq_cycleWeight le_rfl] at hh
  exact (mul_le_mul_iff_left₀ hf).mp (by
    convert hh using 1 <;> ring)

private lemma perimeterLoss_lower {n p q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) (hqp : q ≤ p) :
    4 * (q : ℝ) / (3 * ((n : ℝ) + 3 * p)) ≤ perimeterLoss n q := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpR : (q : ℝ) ≤ p := by exact_mod_cast hqp
  unfold perimeterLoss
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

private lemma sum_range_add_one_two_mul (p : ℕ) :
    2 * ∑ j ∈ Finset.range p, (j + 1) = p * (p + 1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    ring

private lemma sum_perimeterLoss_lower {n p : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p) :
    (p : ℝ) ^ 2 / (24 * ((n : ℝ) + 3 * p)) ≤
      ∑ j ∈ Finset.range (p - 1), perimeterLoss n (j + 1) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  let S : ℝ := ∑ j ∈ Finset.range (p - 1), (((j + 1 : ℕ) : ℝ))
  have hS : 2 * S = ((p - 1 : ℕ) : ℝ) * p := by
    have hNat := sum_range_add_one_two_mul (p - 1)
    rw [show p - 1 + 1 = p by omega] at hNat
    dsimp [S]
    exact_mod_cast hNat
  calc
    _ ≤ ∑ j ∈ Finset.range (p - 1), 4 * ((j + 1 : ℕ) : ℝ) / (3 * (n + 3 * p)) := by
      apply (div_le_iff₀ (by positivity)).mpr
      have hsum := Finset.sum_nonneg (s := Finset.range (p - 1))
        (fun j _ => show 0 ≤ 4 * (((j + 1 : ℕ) : ℝ)) / (3 * (n + 3 * p)) by positivity)
      have heq : ∑ j ∈ Finset.range (p - 1),
          4 * (((j + 1 : ℕ) : ℝ)) / (3 * (n + 3 * p)) =
          (4 / (3 * ((n : ℝ) + 3 * p))) * S := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      rw [heq]
      have hpc : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
      rw [hpc] at hS
      field_simp
      nlinarith [sq_nonneg ((p : ℝ) - 2)]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      apply perimeterLoss_lower hn (by omega)
      simp only [Finset.mem_range] at hj
      omega

/-- Exponential upper estimate for the normalized census (the product estimate (2.6)). -/
theorem normalizedCount_exp_le : ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ n p : ℕ, 1 ≤ n → 1 ≤ p →
    normalizedCount n p ≤ K * (n : ℝ) ^ (-(5 / 2 : ℝ)) *
      Real.exp (-c * (p : ℝ) ^ 2 / ((n : ℝ) + 3 * p)) := by
  obtain ⟨K, hK, h⟩ := normalizedCount_one_upper
  refine ⟨K * Real.exp 1, 1 / 24, mul_pos hK (Real.exp_pos _), by norm_num,
    fun n p hn hp => ?_⟩
  have hbase : normalizedCount n p ≤ normalizedCount n 1 *
      Real.exp (-∑ j ∈ Finset.range (p - 1), perimeterLoss n (j + 1)) :=
    normalizedCount_le_exp hn hp
  by_cases hp2 : 2 ≤ p
  · calc
      normalizedCount n p ≤ normalizedCount n 1 *
          Real.exp (-∑ j ∈ Finset.range (p - 1), perimeterLoss n (j + 1)) := hbase
      _ ≤ (K * (n : ℝ) ^ (-(5 / 2 : ℝ))) *
          Real.exp (-∑ j ∈ Finset.range (p - 1), perimeterLoss n (j + 1)) :=
        mul_le_mul_of_nonneg_right (h n hn) (Real.exp_pos _).le
      _ ≤ K * (n : ℝ) ^ (-(5 / 2 : ℝ)) *
          Real.exp (-(1 / 24 : ℝ) * (p : ℝ) ^ 2 / ((n : ℝ) + 3 * p)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        have hs : (1 / 24 : ℝ) * (p : ℝ) ^ 2 / ((n : ℝ) + 3 * p) ≤
            ∑ j ∈ Finset.range (p - 1), perimeterLoss n (j + 1) := by
          convert sum_perimeterLoss_lower hn hp2 using 1
          field_simp
        convert neg_le_neg hs using 1
        ring
      _ ≤ (K * Real.exp 1) * (n : ℝ) ^ (-(5 / 2 : ℝ)) *
          Real.exp (-(1 / 24 : ℝ) * (p : ℝ) ^ 2 / ((n : ℝ) + 3 * p)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        have hnPow : 0 ≤ (n : ℝ) ^ (-(5 / 2 : ℝ)) := by positivity
        apply mul_le_mul_of_nonneg_right _ hnPow
        have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left he hK.le
  · have hp1 : p = 1 := by omega
    subst p
    norm_num only [Nat.cast_one, one_pow, mul_one]
    calc
      normalizedCount n 1 ≤ K * (n : ℝ) ^ (-(5 / 2 : ℝ)) := h n hn
      _ = K * (n : ℝ) ^ (-(5 / 2 : ℝ)) * (Real.exp 1 * Real.exp (-1)) := by
        rw [← Real.exp_add]
        simp
      _ = (K * Real.exp 1) * (n : ℝ) ^ (-(5 / 2 : ℝ)) * Real.exp (-1) := by ring
      _ ≤ (K * Real.exp 1) * (n : ℝ) ^ (-(5 / 2 : ℝ)) *
          Real.exp (-(1 / 24 : ℝ) / ((n : ℝ) + 3)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hd : (1 / 24 : ℝ) / ((n : ℝ) + 3) ≤ 1 := by
          apply (div_le_iff₀ (by positivity)).mpr
          linarith
        simpa only [neg_div] using neg_le_neg hd


/-- Exponential form of the upper volume estimate, combining (2.1) and (2.6). -/
theorem volumeProbability_exp_le : ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ n p : ℕ, 1 ≤ n → 1 ≤ p →
    volumeProbability n p ≤ K * cycleWeight p * (n : ℝ) ^ (-(5 / 2 : ℝ)) *
      Real.exp (-c * (p : ℝ) ^ 2 / ((n : ℝ) + 3 * p)) := by
  obtain ⟨K, c, hK, hc, h⟩ := normalizedCount_exp_le
  refine ⟨K, c, hK, hc, fun n p hn hp => ?_⟩
  rw [volumeProbability_eq_cycleWeight hp]
  have hf : 0 ≤ cycleWeight p :=
    (div_nonneg (K1Weights.C_pos hp).le (K1Weights.Z_pos partitionFunction hp).le)
  convert mul_le_mul_of_nonneg_left (h n p hn hp) hf using 1
  ring

end EnumerationProducts
end StageB
end PlanarMapsGrowthFragmentations
