/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFBarrier

/-!
# Stopped perimeter barrier and trial iteration
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

/-- Finite-horizon hitting mass for the locally largest chain. The barrier is
absorbing, so the kernel is only evaluated above the barrier. -/
noncomputable def largestBarrierHit (m : ℕ) : ℕ → ℕ → ℝ
  | 0, p => if p ≤ m then 1 else 0
  | n + 1, p => if p ≤ m then 1 else
      bNew p * largestBarrierHit m n (p + 1) +
        ∑ k ∈ Finset.range p, bSplit p k * largestBarrierHit m n (max (k + 1) (p - k))

/-- The compensated inverse power dominates the stopped barrier mass. -/
theorem largestBarrierHit_bound {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m p : ℕ}, 2 ≤ m → 1 ≤ p → ∀ n : ℕ,
      largestBarrierHit m n p ≤
        ((m : ℝ) / p) ^ b * Real.exp (C * n * (m : ℝ) ^ (-(3 / 2) : ℝ)) := by
  obtain ⟨C, hC, hstep⟩ := largest_inverse_power_step b
  refine ⟨C, hC, fun {m p} hm hp n => ?_⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let d := C * (m : ℝ) ^ (-(3 / 2) : ℝ)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hK : 1 ≤ 1 + d := by linarith
  have hinside (p : ℕ) (hp : 1 ≤ p) (h : p ≤ m) :
      1 ≤ (m : ℝ) ^ b * (p : ℝ) ^ (-b) := by
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, ← Real.div_rpow hm'.le (by positivity)]
    exact Real.one_le_rpow
      (by apply (one_le_div (by positivity)).mpr; exact_mod_cast h) hb.le
  have hpow (p n : ℕ) (hp : 1 ≤ p) :
      largestBarrierHit m n p ≤ (m : ℝ) ^ b * (p : ℝ) ^ (-b) * (1 + d) ^ n := by
    induction n generalizing p with
    | zero =>
      rw [largestBarrierHit, pow_zero, mul_one]
      split
      · exact hinside p hp (by assumption)
      · positivity
    | succ n ih =>
      rw [largestBarrierHit]
      by_cases h : p ≤ m
      · rw [ite_eq_left h]
        simpa only [one_mul] using mul_le_mul (hinside p hp h) (one_le_pow₀ hK) zero_le_one
          (by positivity : 0 ≤ (m : ℝ) ^ b * (p : ℝ) ^ (-b))
      · rw [ite_eq_right h]
        have hp3 : 3 ≤ p := by omega
        have hsplit (k : ℕ) : 1 ≤ max (k + 1) (p - k) :=
          (Nat.succ_le_succ (Nat.zero_le k)).trans (le_max_left _ _)
        let factor := (m : ℝ) ^ b * (1 + d) ^ n
        have hfactor : 0 ≤ factor := by dsimp [factor]; positivity
        have hterm (q : ℕ) (hq : 1 ≤ q) :
            largestBarrierHit m n q ≤ factor * (q : ℝ) ^ (-b) := by
          simpa only [factor, mul_right_comm] using ih q hq
        have hcomp : 1 + C * (p : ℝ) ^ (-(3 / 2) : ℝ) ≤ 1 + d := by
          apply add_le_add_right
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hm'
              (by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge h))) (by norm_num)) hC.le
        calc
          _ ≤ bNew p * (factor * (↑(p + 1 : ℕ) : ℝ) ^ (-b)) +
                ∑ k ∈ Finset.range p, bSplit p k *
                  (factor * (↑(max (k + 1) (p - k)) : ℝ) ^ (-b)) :=
            add_le_add (mul_le_mul_of_nonneg_left (hterm _ (by omega))
              (K1Weights.bNew_nonneg partitionFunction hp))
              (Finset.sum_le_sum fun k hk =>
                mul_le_mul_of_nonneg_left (hterm _ (hsplit k))
                  (K1Weights.bSplit_nonneg partitionFunction hp (Finset.mem_range.mp hk)))
          _ = factor * (bNew p * (p + 1 : ℝ) ^ (-b) +
                ∑ k ∈ Finset.range p, bSplit p k *
                  (↑(max (k + 1) (p - k)) : ℝ) ^ (-b)) := by
            simp_rw [mul_left_comm _ factor, Nat.cast_add, Nat.cast_one, ← Finset.mul_sum,
              ← mul_add]
          _ ≤ factor * ((p : ℝ) ^ (-b) * (1 + d)) :=
            mul_le_mul_of_nonneg_left ((hstep p hp3).trans
              (mul_le_mul_of_nonneg_left hcomp (by positivity))) hfactor
          _ = (m : ℝ) ^ b * (p : ℝ) ^ (-b) * (1 + d) ^ (n + 1) := by
            rw [pow_succ]
            dsimp [factor]
            ring
  refine (hpow p n hp).trans ?_
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, ← Real.div_rpow hm'.le (by positivity)]
  have he : (1 + d) ^ n ≤ Real.exp (d * n) := by
    rw [mul_comm d (n : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by simpa [add_comm] using Real.add_one_le_exp d) _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh : d * n = C * n * (m : ℝ) ^ (-(3 / 2) : ℝ) := by dsimp [d]; ring
  rwa [hh] at he

/-- A uniform upper bound on the conditional surviving fraction gives a geometric
bound on the surviving mass after any fixed number of trials. -/
theorem surviving_trials_le {q : ℝ} (hq : 0 ≤ q) (mass : ℕ → ℝ)
    (h₀ : mass 0 ≤ 1) (hstep : ∀ j, mass (j + 1) ≤ q * mass j) (n : ℕ) :
    mass n ≤ q ^ n := by
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    rw [pow_succ']
    exact (hstep n).trans (mul_le_mul_of_nonneg_left ih hq)

/-- For the intermediate barrier at scale `t^(3/4) s²`, the stopped hitting mass
decays as `t^(-b/4)` for a horizon bounded by `K t s³`. -/
theorem largestBarrierHit_scaled {b K : ℝ} (hb : 0 < b) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t s : ℝ} {p n : ℕ},
      1 ≤ t → 0 < s → t * s ^ 2 ≤ p → (n : ℝ) ≤ K * t * s ^ 3 →
      let m := ⌊t ^ (3 / 4 : ℝ) * s ^ 2⌋₊
      2 ≤ m → largestBarrierHit m n p ≤ C * t ^ (-b / 4) := by
  obtain ⟨D, hD, hbound⟩ := largestBarrierHit_bound hb
  refine ⟨Real.exp (D * K * 2 ^ (3 / 2 : ℝ)), Real.exp_pos _, ?_⟩
  intro t s p n ht hs hp hn m hm
  have ht' : 0 < t := by linarith
  have hp' : (0 : ℝ) < p := (by positivity : 0 < t * s ^ 2).trans_le hp
  have hp₁ : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; norm_num at hp')
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let x := t ^ (3 / 4 : ℝ) * s ^ 2
  have hx : 0 < x := by dsimp [x]; positivity
  have hmx : (m : ℝ) ≤ x := Nat.floor_le hx.le
  have hxm : x / 2 ≤ (m : ℝ) := by
    have hh : x < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm₂ : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hratio : ((m : ℝ) / p) ^ b ≤ t ^ (-b / 4) := by
    have hr : (m : ℝ) / p ≤ t ^ (-(1 / 4) : ℝ) := by
      apply (div_le_iff₀ hp').mpr
      refine hmx.trans ?_
      calc
        x = t ^ (-(1 / 4) : ℝ) * (t * s ^ 2) := by
          unfold x
          have he : t ^ (-(1 / 4) : ℝ) * t = t ^ (3 / 4 : ℝ) := by
            conv_lhs => rhs; rw [← Real.rpow_one t]
            rw [← Real.rpow_add ht', show -(1 / 4 : ℝ) + 1 = 3 / 4 by norm_num]
          rw [← mul_assoc, he]
        _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
    have hh := Real.rpow_le_rpow (by positivity : 0 ≤ (m : ℝ) / p) hr hb.le
    rwa [← Real.rpow_mul ht'.le, show -(1 / 4 : ℝ) * b = -b / 4 by ring] at hh
  have hxpow : (x / 2) ^ (-(3 / 2) : ℝ) =
      2 ^ (3 / 2 : ℝ) * (t ^ (-(9 / 8) : ℝ) * (s ^ 3)⁻¹) := by
    rw [Real.div_rpow hx.le (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
    unfold x
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ht'.le,
      ← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le,
      show (3 / 4 : ℝ) * -(3 / 2) = -(9 / 8) by norm_num,
      show (↑(2 : ℕ) : ℝ) * -(3 / 2) = -(3 : ℝ) by norm_num,
      Real.rpow_neg hs.le, Real.rpow_ofNat]
    ring
  have hrate : D * n * (m : ℝ) ^ (-(3 / 2) : ℝ) ≤ D * K * 2 ^ (3 / 2 : ℝ) := by
    calc
      _ ≤ D * (K * t * s ^ 3) * (x / 2) ^ (-(3 / 2) : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hn hD.le)
          (Real.rpow_le_rpow_of_nonpos (by positivity) hxm (by norm_num))
          (by positivity) (by positivity)
      _ = D * K * 2 ^ (3 / 2 : ℝ) * t ^ (-(1 / 8) : ℝ) := by
        rw [hxpow]
        have he : t * t ^ (-(9 / 8) : ℝ) = t ^ (-(1 / 8) : ℝ) := by
          conv_lhs => lhs; rw [← Real.rpow_one t]
          rw [← Real.rpow_add ht', show 1 + -(9 / 8 : ℝ) = -(1 / 8) by norm_num]
        rw [← he]
        field_simp
      _ ≤ _ := by
        have hh := Real.rpow_le_rpow_of_exponent_le ht (by norm_num : -(1 / 8 : ℝ) ≤ 0)
        simpa only [Real.rpow_zero, mul_one] using
          mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ D * K * 2 ^ (3 / 2 : ℝ))
  have hresult := (hbound hm hp₁ n).trans
    (mul_le_mul hratio (Real.exp_le_exp.mpr hrate) (Real.exp_nonneg _) (by positivity))
  simpa only [mul_comm (t ^ (-b / 4))] using hresult

/-- If the trial survival mass is reduced by the same factor at every restart,
failure is bounded by the geometric survival term plus the barrier-crossing mass. -/
theorem trial_failure_le_barrier_add_geometric {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {failure barrier : Set α}
    (survive : ℕ → Set α) {q : ℝ≥0∞}
    (hstep : ∀ j, μ (survive (j + 1)) ≤ q * μ (survive j))
    {n : ℕ} (hfailure : failure ⊆ barrier ∪ survive n) :
    μ failure ≤ μ barrier + q ^ n := by
  have hsurvive (n : ℕ) : μ (survive n) ≤ q ^ n := by
    induction n with
    | zero => simpa only [pow_zero, measure_univ] using
        (measure_mono (subset_univ (survive 0)) : μ (survive 0) ≤ μ univ)
    | succ n ih =>
      rw [pow_succ']
      exact (hstep n).trans (by gcongr)
  exact (measure_mono hfailure).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (hsurvive n)))

end LemmaF
end PlanarMapsGrowthFragmentations
