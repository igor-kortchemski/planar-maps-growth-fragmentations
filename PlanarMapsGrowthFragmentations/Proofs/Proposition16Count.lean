/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Results.Enumeration
public import PlanarMapsGrowthFragmentations.Results.PartitionFunction
public import PlanarMapsGrowthFragmentations.Uipt.CountAsymptotics
public import PlanarMapsGrowthFragmentations.Weights.Bounds

/-!
# Uniform bounds on Boltzmann masses at a fixed volume
-/

@[expose] public section

open Filter Asymptotics
open scoped Real Nat BigOperators

namespace PlanarMapsGrowthFragmentations
namespace T2b

private noncomputable def mass (n p : ℕ) : ℝ :=
  criticalWeight ^ n * (triangulations n p).ncard

private theorem mass_nonneg (n p : ℕ) : 0 ≤ mass n p := by
  unfold mass criticalWeight
  positivity

private theorem mass_eq {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    mass n p = criticalWeight ^ n *
      (4 ^ n * p * ((2 * p)! : ℕ) * ((2 * p + 3 * n - 5)‼ : ℕ) /
        (4 * (p ! : ℝ) ^ 2 * n ! * ((2 * p + n - 1)‼ : ℕ))) := by
  have he := enumeration n p hp (by intro h; cases h; omega)
  unfold mass
  congr 1
  apply (eq_div_iff (by positivity)).mpr
  rw [mul_comm]
  exact_mod_cast he

private theorem mass_succ_ratio {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    mass n (p + 1) =
      (2 * (2 * p + 1) / (p : ℝ)) *
        (((2 * p + 3 * n - 5 : ℕ) : ℝ) + 2) / (((2 * p + n - 1 : ℕ) : ℝ) + 2) *
          mass n p := by
  have hnum : 2 * (p + 1) + 3 * n - 5 = (2 * p + 3 * n - 5) + 2 := by omega
  have hden : 2 * (p + 1) + n - 1 = (2 * p + n - 1) + 2 := by omega
  rw [mass_eq hn (by omega : 1 ≤ p + 1), mass_eq hn hp, hnum, hden,
    Nat.doubleFactorial_add_two, Nat.doubleFactorial_add_two,
    show 2 * (p + 1) = (2 * p + 1) + 1 by omega, Nat.factorial_succ,
    show (2 * p + 1)! = (2 * p + 1) * (2 * p)! by rw [Nat.factorial_succ],
    Nat.factorial_succ p]
  push_cast
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp
  field_simp
  ring

private theorem mass_succ_le {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    mass n (p + 1) ≤ (6 * (2 * p + 1) / (p : ℝ)) * mass n p := by
  rw [mass_succ_ratio hn hp]
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp
  have h : ((2 * p + 3 * n - 5 : ℕ) : ℝ) + 2 ≤
      3 * (((2 * p + n - 1 : ℕ) : ℝ) + 2) := by
    exact_mod_cast (show (2 * p + 3 * n - 5) + 2 ≤ 3 * ((2 * p + n - 1) + 2) by omega)
  apply mul_le_mul_of_nonneg_right _ (mass_nonneg _ _)
  rw [div_le_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * (2 * p + 1) / (p : ℝ) by positivity)
  convert he using 1
  ring

private theorem perim_sqrt_step {p : ℕ} (hp : 1 ≤ p) :
    (6 * (2 * p + 1) / (p : ℝ)) * √(2 * p - 1) ≤ 12 * √(2 * (p + 1) - 1) := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hq : (0 : ℝ) ≤ 2 * p - 1 := by linarith
  have hr : (0 : ℝ) ≤ 2 * ((p : ℝ) + 1) - 1 := by linarith
  apply le_of_pow_le_pow_left₀ (n := 2) (by positivity) (by norm_num)
  rw [mul_pow, mul_pow, Real.sq_sqrt hq, Real.sq_sqrt hr, div_pow]
  rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hp0)]
  have : 0 ≤ 2 * (p : ℝ) + 1 := by positivity
  nlinarith only [this]

private theorem mass_le_perim {n : ℕ} (hn : 1 ≤ n) (p : ℕ) (hp : 1 ≤ p) :
    mass n p ≤ mass n 1 * 12 ^ p * √(2 * (p : ℝ) - 1) := by
  induction p, hp using Nat.le_induction with
  | base =>
    norm_num
    linarith [mass_nonneg n 1]
  | succ p hp ih =>
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp
    let r : ℝ := 6 * (2 * p + 1) / (p : ℝ)
    calc
      _ ≤ r * mass n p := mass_succ_le hn hp
      _ ≤ r * (mass n 1 * 12 ^ p * √(2 * (p : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left ih (by dsimp [r]; positivity)
      _ = mass n 1 * 12 ^ p * (r * √(2 * (p : ℝ) - 1)) := by ring
      _ ≤ mass n 1 * 12 ^ p * (12 * √(2 * ((p : ℝ) + 1) - 1)) :=
        mul_le_mul_of_nonneg_left (perim_sqrt_step hp)
          (mul_nonneg (mass_nonneg _ _) (by positivity))
      _ = _ := by push_cast; rw [pow_succ]; ring

private theorem pow_neg_five_halves {x : ℝ} (hx : 0 ≤ x) :
    x ^ (-(5 / 2) : ℝ) = 1 / (x ^ 2 * √x) := by
  rw [Real.rpow_neg hx, one_div, show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num,
    Real.rpow_add' hx (by norm_num), Real.sqrt_eq_rpow, Real.rpow_two]

private theorem mass_one_bound : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
    mass n 1 ≤ K / ((n : ℝ) ^ 2 * √(n : ℝ)) := by
  classical
  obtain ⟨K, hK⟩ := (UIPT.count_isEquivalent 1 (by norm_num)).isBigO.bound
  obtain ⟨N, hN⟩ := eventually_atTop.mp hK
  let L : ℝ := 1 + |K * C 1| + ∑ i ∈ Finset.range N, mass i 1 * (i : ℝ) ^ 2 * √(i : ℝ)
  have hc : 0 ≤ C 1 := by unfold C; positivity
  have hterms (i : ℕ) : 0 ≤ mass i 1 * (i : ℝ) ^ 2 * √(i : ℝ) :=
    mul_nonneg (mul_nonneg (mass_nonneg _ _) (sq_nonneg _)) (Real.sqrt_nonneg _)
  have hsum : 0 ≤ ∑ i ∈ Finset.range N, mass i 1 * (i : ℝ) ^ 2 * √(i : ℝ) :=
    Finset.sum_nonneg fun i _ => hterms i
  have hL : 0 < L := by dsimp [L]; linarith [abs_nonneg (K * C 1)]
  refine ⟨L, hL, fun n hn => ?_⟩
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < (n : ℝ) ^ 2 * √(n : ℝ) := by positivity
  by_cases hnN : N ≤ n
  · have hh := hN n hnN
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity :
      0 ≤ C 1 * (12 * √(3 : ℝ)) ^ n * (n : ℝ) ^ (-(5 / 2 : ℝ)))] at hh
    rw [pow_neg_five_halves hn0.le] at hh
    have hW : 0 < 12 * √(3 : ℝ) := by positivity
    calc
      mass n 1 ≤ criticalWeight ^ n *
          (K * (C 1 * (12 * √(3 : ℝ)) ^ n * (1 / ((n : ℝ) ^ 2 * √(n : ℝ))))) :=
        mul_le_mul_of_nonneg_left hh (by unfold criticalWeight; positivity)
      _ = K * C 1 / ((n : ℝ) ^ 2 * √(n : ℝ)) := by
        unfold criticalWeight
        rw [div_pow, one_pow]
        field_simp [hW.ne', hden.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (by dsimp [L]; linarith [le_abs_self (K * C 1)]) hden.le
  · have hsmall := Finset.single_le_sum (f := fun i =>
        mass i 1 * (i : ℝ) ^ 2 * √(i : ℝ)) (fun i _ => hterms i)
        (Finset.mem_range.mpr (lt_of_not_ge hnN))
    apply (le_div_iff₀ hden).mpr
    dsimp [L]
    linarith [abs_nonneg (K * C 1)]

/-- The probability mass at each positive volume is uniformly bounded by a constant times
the cube of the perimeter divided by the volume to the power `5/2`. -/
theorem boltzmann_mass_le : ∃ K : ℝ, 0 < K ∧ ∀ (n p : ℕ), 1 ≤ n → 1 ≤ p →
    criticalWeight ^ n / Z p * ((triangulations n p).ncard : ℝ) ≤
      K * (p : ℝ) ^ 3 / ((n : ℝ) ^ 2 * √(n : ℝ)) := by
  obtain ⟨L, hL, hmass⟩ := mass_one_bound
  obtain ⟨c, hc, _, _, hZ⟩ := K1Weights.Z_bounds partitionFunction
  refine ⟨2 * L / c, by positivity, fun n p hn hp => ?_⟩
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  let u := (n : ℝ) ^ 2 * √(n : ℝ)
  let v := (p : ℝ) ^ 2 * √(p : ℝ)
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hz := (hZ p hp).1
  rw [pow_neg_five_halves hp0.le] at hz
  have hlo : c * (12 : ℝ) ^ p / v ≤ Z p := by
    dsimp [v]
    simpa only [div_eq_mul_inv, one_mul] using hz
  have hlo0 : 0 < c * (12 : ℝ) ^ p / v := by positivity
  have hpS : √(2 * (p : ℝ) - 1) ≤ 2 * √(p : ℝ) := by
    calc
      _ ≤ √((2 * √(p : ℝ)) ^ 2) := by
        apply Real.sqrt_le_sqrt
        rw [mul_pow, Real.sq_sqrt hp0.le]
        linarith
      _ = _ := Real.sqrt_sq (by positivity)
  have hmass' : mass n p ≤ (L / u) * 12 ^ p * (2 * √(p : ℝ)) := by
    apply (mass_le_perim hn p hp).trans
    gcongr
    exact hmass n hn
  calc
    _ = mass n p / Z p := by unfold mass; ring
    _ ≤ ((L / u) * 12 ^ p * (2 * √(p : ℝ))) / (c * (12 : ℝ) ^ p / v) :=
      (div_le_div_of_nonneg_right hmass' (hlo0.le.trans hlo)).trans
        (div_le_div_of_nonneg_left (by positivity) hlo0 hlo)
    _ = _ := by
      dsimp [v]
      have hsp := Real.sq_sqrt hp0.le
      field_simp [hu.ne', hc.ne']
      linear_combination ((n : ℝ) ^ 2 * √(n : ℝ)) * hsp

end T2b
end PlanarMapsGrowthFragmentations
