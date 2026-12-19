/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition16Count
public import PlanarMapsGrowthFragmentations.Weights.Comparisons

/-!
# Basic volume estimates for Boltzmann triangulations

This file supplies the exact perimeter recurrence for the census normalized by `C p`, and the
uniform upper estimate on the probability of a fixed positive number of internal vertices.
-/

@[expose] public section

open Filter Asymptotics
open scoped Real Nat BigOperators

namespace PlanarMapsGrowthFragmentations
namespace StageB

/-- The real-valued mass of the event that a Boltzmann triangulation of perimeter `p` has `n`
internal vertices. -/
noncomputable def volumeProbability (n p : ℕ) : ℝ :=
  criticalWeight ^ n * ((triangulations n p).ncard : ℝ) / Z p

/-- The critically weighted census, normalized by its fixed-perimeter asymptotic constant. -/
noncomputable def normalizedCount (n p : ℕ) : ℝ :=
  criticalWeight ^ n * ((triangulations n p).ncard : ℝ) / C p

private noncomputable def weightedCount (n p : ℕ) : ℝ :=
  criticalWeight ^ n * ((triangulations n p).ncard : ℝ)

private lemma weightedCount_nonneg (n p : ℕ) : 0 ≤ weightedCount n p := by
  unfold weightedCount criticalWeight
  positivity

private lemma weightedCount_eq {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    weightedCount n p = criticalWeight ^ n *
      (4 ^ n * p * ((2 * p)! : ℕ) * ((2 * p + 3 * n - 5)‼ : ℕ) /
        (4 * (p ! : ℝ) ^ 2 * n ! * ((2 * p + n - 1)‼ : ℕ))) := by
  have he := enumeration n p hp (by intro h; cases h; omega)
  unfold weightedCount
  congr 1
  apply (eq_div_iff (by positivity)).mpr
  rw [mul_comm]
  exact_mod_cast he

private lemma weightedCount_succ {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    weightedCount n (p + 1) =
      (2 * (2 * p + 1) / (p : ℝ)) *
        (((2 * p + 3 * n - 5 : ℕ) : ℝ) + 2) /
          (((2 * p + n - 1 : ℕ) : ℝ) + 2) * weightedCount n p := by
  have hnum : 2 * (p + 1) + 3 * n - 5 = (2 * p + 3 * n - 5) + 2 := by omega
  have hden : 2 * (p + 1) + n - 1 = (2 * p + n - 1) + 2 := by omega
  rw [weightedCount_eq hn (by omega : 1 ≤ p + 1), weightedCount_eq hn hp, hnum, hden,
    Nat.doubleFactorial_add_two, Nat.doubleFactorial_add_two,
    show 2 * (p + 1) = (2 * p + 1) + 1 by omega, Nat.factorial_succ,
    show (2 * p + 1)! = (2 * p + 1) * (2 * p)! by rw [Nat.factorial_succ],
    Nat.factorial_succ p]
  push_cast
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp
  field_simp
  ring

private lemma C_succ_mul_pos {p : ℕ} (hp : 1 ≤ p) :
    C (p + 1) * (p : ℝ) = 6 * (2 * p + 1 : ℝ) * C p := by
  unfold C
  rw [show ((p + 1 : ℕ) : ℤ) - 2 = ((p : ℤ) - 2) + 1 by push_cast; ring,
    zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)]
  rw [show 2 * (p + 1) = (2 * p + 1) + 1 by omega, Nat.factorial, Nat.factorial,
    Nat.factorial_succ p]
  push_cast
  have hf : (p ! : ℝ) ≠ 0 := by positivity
  have hpi : √(2 * Real.pi) ≠ 0 := by positivity
  field_simp [hf, hpi]
  ring

private lemma normalizedCount_pos {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    0 < normalizedCount n p := by
  change 0 < weightedCount n p / C p
  rw [weightedCount_eq hn hp]
  have hc : 0 < C p := K1Weights.C_pos hp
  have hw : 0 < criticalWeight ^ n := by unfold criticalWeight; positivity
  apply div_pos (mul_pos hw ?_) hc
  positivity

private lemma normalizedCount_succ {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    normalizedCount n (p + 1) =
      ((3 * (n : ℝ) + 2 * p - 3) / (3 * ((n : ℝ) + 2 * p + 1))) *
        normalizedCount n p := by
  have hCp : C p ≠ 0 := (K1Weights.C_pos hp).ne'
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hCratio : C (p + 1) = (6 * (2 * p + 1) / (p : ℝ)) * C p := by
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff hp0).mpr (C_succ_mul_pos hp)
  have hnum : ((2 * p + 3 * n - 5 : ℕ) : ℝ) + 2 = 3 * (n : ℝ) + 2 * p - 3 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hden : (((2 * p + n - 1 : ℕ) : ℝ) + 2) = (n : ℝ) + 2 * p + 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  change weightedCount n (p + 1) / C (p + 1) =
    ((3 * (n : ℝ) + 2 * p - 3) / (3 * ((n : ℝ) + 2 * p + 1))) *
      (weightedCount n p / C p)
  rw [weightedCount_succ hn hp, hCratio, hnum, hden]
  field_simp [hCp, hp0]
  ring

/-- Exact ratio (2.5): normalization by `C p` turns the perimeter recurrence into a ratio at most
one, for every positive volume and perimeter. -/
theorem normalizedCount_succ_div {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    normalizedCount n (p + 1) / normalizedCount n p =
      (3 * (n : ℝ) + 2 * p - 3) / (3 * ((n : ℝ) + 2 * p + 1)) := by
  rw [normalizedCount_succ hn hp]
  exact mul_div_cancel_right₀ _ (normalizedCount_pos hn hp).ne'

/-- The normalized census is nonincreasing in the perimeter. -/
theorem normalizedCount_succ_le {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    normalizedCount n (p + 1) ≤ normalizedCount n p := by
  rw [normalizedCount_succ hn hp]
  have hu := normalizedCount_pos hn hp
  have hr : (3 * (n : ℝ) + 2 * p - 3) / (3 * ((n : ℝ) + 2 * p + 1)) ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
    nlinarith
  nlinarith

private lemma rpow_neg_five_halves {x : ℝ} (hx : 0 ≤ x) :
    x ^ (-(5 / 2) : ℝ) = 1 / (x ^ 2 * √x) := by
  rw [Real.rpow_neg hx, one_div, show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num,
    Real.rpow_add' hx (by norm_num), Real.sqrt_eq_rpow, Real.rpow_two]

private lemma normalizedCount_isEquivalent {p : ℕ} (hp : 1 ≤ p) :
    IsEquivalent atTop (fun n => normalizedCount n p)
      (fun n : ℕ => (n : ℝ) ^ (-(5 / 2 : ℝ))) := by
  have h := (IsEquivalent.refl (u := fun n : ℕ => criticalWeight ^ n / C p)).mul
    (UIPT.count_isEquivalent p hp)
  refine (h.congr_left ?_).congr_right ?_
  · filter_upwards [] with n
    simp only [Pi.mul_apply, normalizedCount]
    ring
  filter_upwards [] with n
  have hC : C p ≠ 0 := (K1Weights.C_pos hp).ne'
  have hw : criticalWeight ^ n * (12 * √3) ^ n = 1 := by
    rw [← mul_pow]
    unfold criticalWeight
    field_simp
    simp
  calc
    criticalWeight ^ n / C p *
        (C p * (12 * √3) ^ n * (n : ℝ) ^ (-(5 / 2 : ℝ))) =
        (criticalWeight ^ n * (12 * √3) ^ n) * (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
      field_simp
    _ = (n : ℝ) ^ (-(5 / 2 : ℝ)) := by rw [hw, one_mul]

private lemma exists_pos_mul_le_of_isEquivalent {u v : ℕ → ℝ}
    (hu : ∀ n, 1 ≤ n → 0 < u n) (hv : ∀ n, 1 ≤ n → 0 < v n)
    (h : IsEquivalent atTop u v) : ∃ c : ℝ, 0 < c ∧ ∀ n, 1 ≤ n → c * v n ≤ u n := by
  obtain ⟨K, hK⟩ := h.isBigO_symm.bound
  obtain ⟨N, hN⟩ := eventually_atTop.mp hK
  let N₀ := max N 2
  let r : ℕ → ℝ := fun n => u n / v n
  have hnorm (n : ℕ) (hn : N ≤ n) (hn1 : 1 ≤ n) : v n ≤ K * u n := by
    simpa only [Real.norm_of_nonneg (hv n hn1).le, Real.norm_of_nonneg (hu n hn1).le] using
      hN n hn
  have hK0 : 0 ≤ K := by
    have h := hnorm N₀ (le_max_left _ _) (by dsimp [N₀]; omega)
    have hu0 := hu N₀ (by dsimp [N₀]; omega)
    have hv0 := hv N₀ (by dsimp [N₀]; omega)
    nlinarith
  have hlarge (n : ℕ) (hn : N ≤ n) (hn1 : 1 ≤ n) : 1 / (K + 1) ≤ r n := by
    have h := hnorm n hn hn1
    have hu0 := hu n hn1
    have hv0 := hv n hn1
    apply (le_div_iff₀ hv0).mpr
    have hmul := mul_le_mul_of_nonneg_right (show K ≤ K + 1 by linarith) hu0.le
    have hv' : v n ≤ (K + 1) * u n := h.trans hmul
    have hd : v n / (K + 1) ≤ u n := (div_le_iff₀ (by linarith)).mpr
      (by simpa only [mul_comm] using hv')
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hd
  classical
  let S := Finset.Ico 1 N₀
  obtain ⟨q, hq, hqmin⟩ := Finset.exists_min_image S r
    ⟨1, by simp [S, N₀]⟩
  refine ⟨min (1 / (K + 1)) (r q), lt_min (by positivity)
    (div_pos (hu q (Finset.mem_Ico.mp hq).1) (hv q (Finset.mem_Ico.mp hq).1)), ?_⟩
  intro n hn
  by_cases hnN : n < N₀
  · have hrn : r q ≤ r n := hqmin n (Finset.mem_Ico.mpr ⟨hn, hnN⟩)
    have h := mul_le_mul_of_nonneg_right ((min_le_right (1 / (K + 1)) (r q)).trans hrn) (hv n hn).le
    exact (div_mul_cancel₀ (u n) (hv n hn).ne').subst (by simpa [r] using h)
  · have hrn : 1 / (K + 1) ≤ r n := hlarge n (by dsimp [N₀] at hnN; omega) hn
    have h := mul_le_mul_of_nonneg_right ((min_le_left (1 / (K + 1)) (r q)).trans hrn) (hv n hn).le
    exact (div_mul_cancel₀ (u n) (hv n hn).ne').subst (by simpa [r] using h)

private lemma normalizedCount_one_lower : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    c * (n : ℝ) ^ (-(5 / 2 : ℝ)) ≤ normalizedCount n 1 :=
  exists_pos_mul_le_of_isEquivalent
    (u := fun n => normalizedCount n 1)
    (v := fun n : ℕ => (n : ℝ) ^ (-(5 / 2 : ℝ)))
    (fun n hn => normalizedCount_pos hn le_rfl)
    (fun n hn => Real.rpow_pos_of_pos (by exact_mod_cast hn : (0 : ℝ) < n) _)
    (normalizedCount_isEquivalent le_rfl)

/-- The loss factor in the exact perimeter ratio. -/
noncomputable def perimeterLoss (n p : ℕ) : ℝ :=
  (4 * (p : ℝ) + 6) / (3 * ((n : ℝ) + 2 * p + 1))

private lemma perimeterLoss_nonneg (n p : ℕ) : 0 ≤ perimeterLoss n p := by
  unfold perimeterLoss
  positivity

private lemma perimeterRatio_sub (n p : ℕ) :
    (3 * (n : ℝ) + 2 * p - 3) / (3 * ((n : ℝ) + 2 * p + 1)) =
      1 - perimeterLoss n p := by
  unfold perimeterLoss
  have hd : 3 * ((n : ℝ) + 2 * p + 1) ≠ 0 := by positivity
  field_simp
  ring

private lemma perimeterLoss_le_five_sixths {n p : ℕ} (hp : 1 ≤ p) (hnp : p ^ 2 ≤ n) :
    perimeterLoss n p ≤ 5 / 6 := by
  have hp2 : 0 < p ^ 2 := pow_pos hp 2
  have hn : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hnpR : (p : ℝ) ^ 2 ≤ n := by exact_mod_cast hnp
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (n + 2 * p + 1))).mpr
  nlinarith [sq_nonneg ((p : ℝ) - 1)]

private lemma perimeterLoss_le {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    perimeterLoss n p ≤ 10 * (p : ℝ) / (3 * n) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  unfold perimeterLoss
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

private lemma one_sub_perimeterLoss_exp_le {n p : ℕ} (hp : 1 ≤ p) (hnp : p ^ 2 ≤ n) :
    Real.exp (-6 * perimeterLoss n p) ≤ 1 - perimeterLoss n p := by
  have hp2 : 0 < p ^ 2 := pow_pos hp 2
  have hn : 1 ≤ n := by omega
  let x := perimeterLoss n p
  have hx0 : 0 ≤ x := perimeterLoss_nonneg n p
  have hx : x ≤ 5 / 6 := perimeterLoss_le_five_sixths hp hnp
  have hr : 0 < 1 - x := by linarith
  have hinv : (1 - x)⁻¹ ≤ 1 + 6 * x := by
    apply (inv_le_iff_one_le_mul₀' hr).mpr
    nlinarith [sq_nonneg x]
  have hlog := Real.one_sub_inv_le_log_of_pos hr
  have hl : -6 * x ≤ Real.log (1 - x) := by linarith
  have he := Real.exp_le_exp.mpr hl
  rwa [Real.exp_log hr] at he

private lemma sum_perimeterLoss_le {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    ∑ j ∈ Finset.range (p - 1), perimeterLoss n (j + 1) ≤
      10 * (p : ℝ) ^ 2 / (3 * n) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  calc
    _ ≤ ∑ _j ∈ Finset.range (p - 1), (10 * (p : ℝ) / (3 * n)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjp : j + 1 ≤ p := by simp only [Finset.mem_range] at hj; omega
      have hjpR : ((j + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast hjp
      apply (perimeterLoss_le hn (by omega)).trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hjpR (by norm_num)
    _ = ((p - 1 : ℕ) : ℝ) * (10 * (p : ℝ) / (3 * n)) := by simp
    _ ≤ 10 * (p : ℝ) ^ 2 / (3 * n) := by
      have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
      have hpcast : ((p - 1 : ℕ) : ℝ) ≤ p := by rw [Nat.cast_sub hp]; push_cast; linarith
      calc
        _ ≤ (p : ℝ) * (10 * (p : ℝ) / (3 * n)) :=
          mul_le_mul_of_nonneg_right hpcast (by positivity)
        _ = _ := by ring

private lemma normalizedCount_eq_prod {n : ℕ} (hn : 1 ≤ n) (p : ℕ) (hp : 1 ≤ p) :
    normalizedCount n p = normalizedCount n 1 *
      ∏ j ∈ Finset.range (p - 1), (1 - perimeterLoss n (j + 1)) := by
  induction p, hp using Nat.le_induction with
  | base => simp
  | succ p hp ih =>
    rw [Nat.add_sub_cancel]
    conv_rhs => rw [show p = (p - 1) + 1 by omega, Finset.prod_range_succ]
    rw [← mul_assoc, ← ih, normalizedCount_succ hn hp, perimeterRatio_sub]
    have hidx : p - 1 + 1 = p := by omega
    rw [hidx]
    ring

private lemma normalizedCount_one_mul_exp_le {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hnp : p ^ 2 ≤ n) : Real.exp (-60) * normalizedCount n 1 ≤ normalizedCount n p := by
  rw [normalizedCount_eq_prod hn p hp]
  have hu := normalizedCount_pos hn le_rfl
  rw [mul_comm (Real.exp (-60)) (normalizedCount n 1)]
  apply mul_le_mul_of_nonneg_left _ hu.le
  have hlog : ∀ j ∈ Finset.range (p - 1),
      Real.exp (-6 * perimeterLoss n (j + 1)) ≤ 1 - perimeterLoss n (j + 1) := by
    intro j hj
    apply one_sub_perimeterLoss_exp_le (by omega)
    simp only [Finset.mem_range] at hj
    have hjp : j + 1 ≤ p := by omega
    exact (Nat.pow_le_pow_left hjp 2).trans hnp
  calc
    Real.exp (-60) ≤ Real.exp (-6 * (10 * (p : ℝ) ^ 2 / (3 * n))) := by
      apply Real.exp_le_exp.mpr
      have hnpR : (p : ℝ) ^ 2 ≤ n := by exact_mod_cast hnp
      have hdiv : 10 * (p : ℝ) ^ 2 / (3 * n) ≤ 10 := by
        apply (div_le_iff₀ (by positivity)).mpr
        nlinarith
      linarith
    _ ≤ Real.exp (-6 * ∑ j ∈ Finset.range (p - 1), perimeterLoss n (j + 1)) := by
      apply Real.exp_le_exp.mpr
      have hs := sum_perimeterLoss_le hn hp
      linarith
    _ = ∏ j ∈ Finset.range (p - 1), Real.exp (-6 * perimeterLoss n (j + 1)) := by
      rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ _ := by
      apply Finset.prod_le_prod₀
      · intro j hj
        exact (Real.exp_pos _).le
      · exact hlog

/-- Lower estimate (2.3), uniform over all perimeters `p` with `p² ≤ n`. -/
theorem volumeProbability_lower : ∃ c : ℝ, 0 < c ∧ ∀ (n p : ℕ), 1 ≤ p → p ^ 2 ≤ n →
    c * cycleWeight p * (n : ℝ) ^ (-(5 / 2 : ℝ)) ≤ volumeProbability n p := by
  obtain ⟨c, hc, h⟩ := normalizedCount_one_lower
  refine ⟨c * Real.exp (-60), mul_pos hc (Real.exp_pos _), fun n p hp hnp => ?_⟩
  have hp2 : 0 < p ^ 2 := pow_pos hp 2
  have hn : 1 ≤ n := by omega
  have hbase := h n hn
  have hprod := normalizedCount_one_mul_exp_le hn hp hnp
  have hnorm : (c * Real.exp (-60)) * (n : ℝ) ^ (-(5 / 2 : ℝ)) ≤
      normalizedCount n p := by
    calc
      _ = Real.exp (-60) * (c * (n : ℝ) ^ (-(5 / 2 : ℝ))) := by ring
      _ ≤ Real.exp (-60) * normalizedCount n 1 :=
        mul_le_mul_of_nonneg_left hbase (Real.exp_pos _).le
      _ ≤ normalizedCount n p := hprod
  have hC : C p ≠ 0 := (K1Weights.C_pos hp).ne'
  have hf : 0 ≤ cycleWeight p := by
    exact (div_nonneg (K1Weights.C_pos hp).le (K1Weights.Z_pos partitionFunction hp).le)
  change _ ≤ criticalWeight ^ n * ((triangulations n p).ncard : ℝ) / Z p
  change 0 ≤ C p / Z p at hf
  calc
    _ = cycleWeight p * ((c * Real.exp (-60)) * (n : ℝ) ^ (-(5 / 2 : ℝ))) := by ring
    _ ≤ cycleWeight p * normalizedCount n p := mul_le_mul_of_nonneg_left hnorm hf
    _ = volumeProbability n p := by
      unfold cycleWeight normalizedCount volumeProbability
      field_simp [hC]

/-- Upper estimate (2.1), with `cycleWeight p = C p / Z p`. -/
theorem volumeProbability_le : ∃ K : ℝ, 0 < K ∧ ∀ (n p : ℕ), 1 ≤ n → 1 ≤ p →
    volumeProbability n p ≤ K * cycleWeight p * (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
  obtain ⟨K, hK, h⟩ := T2b.boltzmann_mass_le
  let a : ℝ := √6 / (18 * √Real.pi)
  have ha : 0 < a := by positivity
  refine ⟨K / a, div_pos hK ha, fun n p hn hp => ?_⟩
  have hf : a * (p : ℝ) ^ 3 ≤ cycleWeight p :=
    (K1Weights.cycleWeight_comparison partitionFunction hp).1
  have hmain := h n p hn hp
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  calc
    volumeProbability n p = criticalWeight ^ n / Z p * ((triangulations n p).ncard : ℝ) := by
      unfold volumeProbability
      ring
    _ ≤ K * (p : ℝ) ^ 3 / ((n : ℝ) ^ 2 * √(n : ℝ)) := hmain
    _ = K * (p : ℝ) ^ 3 * (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
      rw [rpow_neg_five_halves hn0]
      ring
    _ ≤ (K / a) * cycleWeight p * (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hf (div_nonneg hK.le ha.le)
      calc
        K * (p : ℝ) ^ 3 = (K / a) * (a * (p : ℝ) ^ 3) := by field_simp
        _ ≤ (K / a) * cycleWeight p := hmul

end StageB
end PlanarMapsGrowthFragmentations
