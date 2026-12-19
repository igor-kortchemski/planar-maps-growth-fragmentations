/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.EnumerationProducts

/-!
# The two-parameter enumeration equivalent

An explicit exponential sandwich gives the uniform equivalent (2.4) when `n / p²` tends to infinity.
-/

@[expose] public section

open Filter Asymptotics Topology
open scoped Real Nat BigOperators

namespace PlanarMapsGrowthFragmentations
namespace StageB
namespace EnumerationUniform

open EnumerationProducts

private lemma normalizedCount_isEquivalent_one :
    IsEquivalent atTop (fun n => normalizedCount n 1)
      (fun n : ℕ => (n : ℝ) ^ (-(5 / 2 : ℝ))) := by
  have h := (IsEquivalent.refl (u := fun n : ℕ => criticalWeight ^ n / C 1)).mul
    (UIPT.count_isEquivalent 1 le_rfl)
  refine (h.congr_left ?_).congr_right ?_
  · filter_upwards [] with n
    simp only [Pi.mul_apply, normalizedCount]
    ring
  filter_upwards [] with n
  have hC : C 1 ≠ 0 := (K1Weights.C_pos le_rfl).ne'
  have hw : criticalWeight ^ n * (12 * √3) ^ n = 1 := by
    rw [← mul_pow]
    unfold criticalWeight
    field_simp
    simp
  calc
    criticalWeight ^ n / C 1 *
        (C 1 * (12 * √3) ^ n * (n : ℝ) ^ (-(5 / 2 : ℝ))) =
        (criticalWeight ^ n * (12 * √3) ^ n) * (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
      field_simp
    _ = (n : ℝ) ^ (-(5 / 2 : ℝ)) := by rw [hw, one_mul]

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
  have hx0 : 0 ≤ x := by unfold x perimeterLoss; positivity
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

private lemma normalizedCount_exp_sandwich {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hnp : p ^ 2 ≤ n) : normalizedCount n 1 *
        Real.exp (-60 * (p : ℝ) ^ 2 / (n : ℝ)) ≤ normalizedCount n p ∧
      normalizedCount n p ≤ normalizedCount n 1 := by
  constructor
  · rw [normalizedCount_eq_product hn p hp]
    have hu := normalizedCount_pos hn le_rfl
    have hlog : ∀ j ∈ Finset.range (p - 1),
        Real.exp (-6 * perimeterLoss n (j + 1)) ≤ 1 - perimeterLoss n (j + 1) := by
      intro j hj
      apply one_sub_perimeterLoss_exp_le (by omega)
      simp only [Finset.mem_range] at hj
      have hjp : j + 1 ≤ p := by omega
      exact (Nat.pow_le_pow_left hjp 2).trans hnp
    calc
      normalizedCount n 1 * Real.exp (-60 * (p : ℝ) ^ 2 / (n : ℝ)) ≤
          normalizedCount n 1 * Real.exp (-6 *
            ∑ j ∈ Finset.range (p - 1), perimeterLoss n (j + 1)) := by
        apply mul_le_mul_of_nonneg_left _ hu.le
        apply Real.exp_le_exp.mpr
        have hs := sum_perimeterLoss_le hn hp
        have hs' : 6 * (∑ j ∈ Finset.range (p - 1), perimeterLoss n (j + 1)) ≤
            60 * (p : ℝ) ^ 2 / (n : ℝ) := by
          calc
            _ ≤ 6 * (10 * (p : ℝ) ^ 2 / (3 * n)) := by nlinarith
            _ = 20 * (p : ℝ) ^ 2 / (n : ℝ) := by field_simp; ring
            _ ≤ 60 * (p : ℝ) ^ 2 / (n : ℝ) := by
              apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
              nlinarith [sq_nonneg (p : ℝ)]
        convert neg_le_neg hs' using 1 <;> ring
      _ = normalizedCount n 1 *
          ∏ j ∈ Finset.range (p - 1), Real.exp (-6 * perimeterLoss n (j + 1)) := by
        rw [Finset.mul_sum, Real.exp_sum]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hu.le
        apply Finset.prod_le_prod₀
        · intro j hj
          exact (Real.exp_pos _).le
        · exact hlog
  · induction p, hp using Nat.le_induction with
    | base => simp
    | succ p hp ih =>
      exact (normalizedCount_succ_le hn hp).trans
        (ih ((Nat.pow_le_pow_left (Nat.le_succ p) 2).trans hnp))

private lemma volumeProbability_ratio {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    volumeProbability n p / (cycleWeight p * (n : ℝ) ^ (-(5 / 2 : ℝ))) =
      normalizedCount n p / (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
  have hC : C p ≠ 0 := (K1Weights.C_pos hp).ne'
  have hZ : Z p ≠ 0 := (K1Weights.Z_pos partitionFunction hp).ne'
  have hf : cycleWeight p ≠ 0 := div_ne_zero hC hZ
  have hn0 : (n : ℝ) ^ (-(5 / 2 : ℝ)) ≠ 0 := by positivity
  unfold volumeProbability normalizedCount cycleWeight
  field_simp

/-- Uniform equivalent (2.4), in epsilon form: once `A` is large, every `n ≥ A p²` has its
Boltzmann volume mass equal to `cycleWeight p * n^(-5/2)` up to a relative error at most `ε`. -/
theorem volumeProbability_uniform_equivalent (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ n p : ℕ, 1 ≤ p → A * (p : ℝ) ^ 2 ≤ n →
      |volumeProbability n p /
          (cycleWeight p * (n : ℝ) ^ (-(5 / 2 : ℝ))) - 1| ≤ ε := by
  let m : ℝ := min (ε / 2) (1 / 2)
  let η : ℝ := -Real.log (1 - m)
  let R : ℕ → ℝ := fun n => normalizedCount n 1 / (n : ℝ) ^ (-(5 / 2 : ℝ))
  have hm : 0 < m := lt_min (by linarith) (by norm_num)
  have hmε : 2 * m ≤ ε := by dsimp [m]; linarith [min_le_left (ε / 2) (1 / 2)]
  have hm1 : m < 1 := (min_le_right (ε / 2) (1 / 2)).trans_lt (by norm_num)
  have hη : 0 < η := by
    dsimp [η]
    apply neg_pos.mpr
    apply Real.log_neg (by linarith) (by linarith)
  have hexp : Real.exp (-η) = 1 - m := by
    dsimp [η]
    rw [neg_neg, Real.exp_log (by linarith)]
  have hRlim : Tendsto R atTop (𝓝 1) := by
    apply (isEquivalent_iff_tendsto_one
      (l := atTop (α := ℕ))
      (eventually_gt_atTop 0 |>.mono fun n hn =>
        (Real.rpow_pos_of_pos (by exact_mod_cast hn : (0 : ℝ) < n) _).ne')).mp
    exact normalizedCount_isEquivalent_one
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hRlim.eventually (Metric.ball_mem_nhds 1 hm))
  let A : ℝ := max (60 / η) (max N 1)
  have hA60 : 60 / η ≤ A := le_max_left _ _
  have hAN : (N : ℝ) ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hA1 : (1 : ℝ) ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨A, by positivity, fun n p hp hnpA => ?_⟩
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp2n : (p : ℝ) ^ 2 ≤ n := by
    calc
      _ = 1 * (p : ℝ) ^ 2 := by ring
      _ ≤ A * (p : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hA1 (sq_nonneg _)
      _ ≤ _ := hnpA
  have hp2nNat : p ^ 2 ≤ n := by exact_mod_cast hp2n
  have hp2pos : 0 < p ^ 2 := pow_pos hp 2
  have hn : 1 ≤ n := by omega
  have hnA : A ≤ (n : ℝ) := by
    calc
      _ = A * 1 := by ring
      _ ≤ A * (p : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (p : ℝ)])
        (by positivity)
      _ ≤ _ := hnpA
  have hnN : N ≤ n := by exact_mod_cast hAN.trans hnA
  have hnpos : (0 : ℝ) < n := by positivity
  have heta : 60 * (p : ℝ) ^ 2 ≤ η * n := by
    have hh := mul_le_mul_of_nonneg_right hA60 (sq_nonneg (p : ℝ))
    have hh' : (60 / η) * (p : ℝ) ^ 2 ≤ n := hh.trans hnpA
    calc
      60 * (p : ℝ) ^ 2 = η * ((60 / η) * (p : ℝ) ^ 2) := by field_simp
      _ ≤ η * n := mul_le_mul_of_nonneg_left hh' hη.le
  have hexp' : 1 - m ≤ Real.exp (-60 * (p : ℝ) ^ 2 / (n : ℝ)) := by
    rw [← hexp]
    apply Real.exp_le_exp.mpr
    have hd : 60 * (p : ℝ) ^ 2 / (n : ℝ) ≤ η := (div_le_iff₀ hnpos).mpr heta
    convert neg_le_neg hd using 1
    ring
  have hs := normalizedCount_exp_sandwich hn hp hp2nNat
  have hnPow : 0 < (n : ℝ) ^ (-(5 / 2 : ℝ)) := by positivity
  have hlower : (1 - m) * R n ≤
      normalizedCount n p / (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
    have hc : (1 - m) * normalizedCount n 1 ≤ normalizedCount n p := by
      calc
        _ ≤ Real.exp (-60 * (p : ℝ) ^ 2 / (n : ℝ)) * normalizedCount n 1 :=
          mul_le_mul_of_nonneg_right hexp' (normalizedCount_pos hn le_rfl).le
        _ = normalizedCount n 1 * Real.exp (-60 * (p : ℝ) ^ 2 / (n : ℝ)) := by ring
        _ ≤ normalizedCount n p := hs.1
    dsimp [R]
    calc
      (1 - m) * (normalizedCount n 1 / (n : ℝ) ^ (-(5 / 2 : ℝ))) =
          ((1 - m) * normalizedCount n 1) / (n : ℝ) ^ (-(5 / 2 : ℝ)) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hc hnPow.le
  have hupper : normalizedCount n p / (n : ℝ) ^ (-(5 / 2 : ℝ)) ≤ R n :=
    div_le_div_of_nonneg_right hs.2 hnPow.le
  have hR : |R n - 1| < m := by simpa [Real.dist_eq] using hN n hnN
  rw [volumeProbability_ratio hn hp]
  have hR0 : 0 < R n := div_pos (normalizedCount_pos hn le_rfl) hnPow
  have hRlo : 1 - m < R n := by linarith [neg_abs_le (R n - 1)]
  have hRhi : R n < 1 + m := by linarith [le_abs_self (R n - 1)]
  have hlo : 1 - ε ≤ normalizedCount n p / (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
    calc
      1 - ε ≤ (1 - m) ^ 2 := by nlinarith [sq_nonneg m]
      _ ≤ (1 - m) * R n := by nlinarith
      _ ≤ _ := hlower
  have hhi : normalizedCount n p / (n : ℝ) ^ (-(5 / 2 : ℝ)) ≤ 1 + ε :=
    hupper.trans (by linarith)
  rw [abs_le]
  constructor <;> linarith

end EnumerationUniform
end StageB
end PlanarMapsGrowthFragmentations
