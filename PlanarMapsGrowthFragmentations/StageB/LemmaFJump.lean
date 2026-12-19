/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFGrowth
public import PlanarMapsGrowthFragmentations.Weights.Bounds
public import Mathlib.Analysis.PSeries

/-!
# Quantitative estimates for the independent oriented jumps
-/

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open K1Weights

/-- An orientation of a downward jump has positive mass at every size, including zero. -/
theorem orientedJumpWeight_pos (k : ℕ) : 0 < orientedJumpWeight k :=
  div_pos (Proposition3Finite.Z_pos (by omega)) (by positivity)

/-- The oriented jump weights are uniformly comparable to `(k+1)^(-5/2)`. -/
theorem orientedJumpWeight_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ,
      c * ((k + 1 : ℕ) : ℝ) ^ (-(5 / 2) : ℝ) ≤ orientedJumpWeight k ∧
      orientedJumpWeight k ≤ C * ((k + 1 : ℕ) : ℝ) ^ (-(5 / 2) : ℝ) := by
  obtain ⟨c, hc, C, hC, h⟩ := Z_bounds partitionFunction
  refine ⟨12 * c, 12 * C, by positivity, by positivity, fun k => ?_⟩
  have hh := h (k + 1) (by omega)
  have hp : (0 : ℝ) < 12 ^ k := by positivity
  unfold orientedJumpWeight
  constructor
  · apply (le_div_iff₀ hp).mpr
    convert hh.1 using 1
    rw [pow_succ]
    ring
  · apply (div_le_iff₀ hp).mpr
    convert hh.2 using 1
    rw [pow_succ]
    ring

private theorem orientedJumpWeight_recurrence {k : ℕ} (hk : 1 ≤ k) :
    orientedJumpWeight (k + 1) * (k + 2 : ℝ) =
      orientedJumpWeight k * (k - 1 / 2 : ℝ) := by
  have h := Z_ratio partitionFunction (p := k + 1) (by omega)
  have hz := (Proposition3Finite.Z_pos (q := k + 1) (by omega)).ne'
  have h₁ : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have h₁' : (↑(k + 1 : ℕ) + 1 : ℝ) ≠ 0 := by positivity
  have h₁'' : (12 : ℝ) ^ k ≠ 0 := by positivity
  push_cast at h₁'
  field_simp [hz, h₁'] at h
  unfold orientedJumpWeight
  rw [pow_succ]
  field_simp [h₁'']
  push_cast at h
  linarith

noncomputable def tailMass (k : ℕ) : ℝ :=
  (2 / 3) * ((k : ℝ) + 1) * orientedJumpWeight k

noncomputable def tailMoment (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) * (2 * k - 2 / 3) * orientedJumpWeight k

private theorem tailMass_step {k : ℕ} (hk : 1 ≤ k) :
    tailMass k - tailMass (k + 1) = orientedJumpWeight k := by
  have h := orientedJumpWeight_recurrence hk
  unfold tailMass
  push_cast
  linear_combination -(2 / 3) * h

private theorem tailMoment_step {k : ℕ} (hk : 1 ≤ k) :
    tailMoment k - tailMoment (k + 1) = (k : ℝ) * orientedJumpWeight k := by
  have h := orientedJumpWeight_recurrence hk
  unfold tailMoment
  push_cast
  linear_combination -(2 * (k : ℝ) + 4 / 3) * h

private theorem tailMass_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ,
      c * ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) ≤ tailMass k ∧
      tailMass k ≤ C * ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) := by
  obtain ⟨c, C, hc, hC, h⟩ := orientedJumpWeight_bounds
  refine ⟨2 / 3 * c, 2 / 3 * C, by positivity, by positivity, fun k => ?_⟩
  have hp : (0 : ℝ) < (↑(k + 1 : ℕ) : ℝ) := by positivity
  have he : (↑(k + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) =
      (↑(k + 1 : ℕ) : ℝ) * (↑(k + 1 : ℕ) : ℝ) ^ (-(5 / 2) : ℝ) := by
    conv_rhs => lhs; rw [← Real.rpow_one (↑(k + 1 : ℕ) : ℝ)]
    rw [← Real.rpow_add hp]
    congr 1
    norm_num
  rw [he]
  have h₁ := mul_le_mul_of_nonneg_left (h k).1 (show 0 ≤ (2 / 3 : ℝ) * ↑(k + 1 : ℕ) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (h k).2 (show 0 ≤ (2 / 3 : ℝ) * ↑(k + 1 : ℕ) by positivity)
  unfold tailMass
  push_cast at h₁ h₂ ⊢
  constructor
  · convert h₁ using 1
    ring
  · convert h₂ using 1
    ring

private theorem tailMoment_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      0 ≤ tailMoment k ∧ tailMoment k ≤ C * ((k + 1 : ℕ) : ℝ) ^ (-(1 / 2) : ℝ) := by
  obtain ⟨c, C, hc, hC, h⟩ := orientedJumpWeight_bounds
  refine ⟨2 * C, by positivity, fun k hk => ?_⟩
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0 : ℝ) < (↑(k + 1 : ℕ) : ℝ) := by positivity
  have he : (↑(k + 1 : ℕ) : ℝ) ^ (-(1 / 2) : ℝ) =
      (↑(k + 1 : ℕ) : ℝ) ^ 2 * (↑(k + 1 : ℕ) : ℝ) ^ (-(5 / 2) : ℝ) := by
    conv_rhs => lhs; rw [← Real.rpow_natCast (↑(k + 1 : ℕ) : ℝ) 2]
    rw [← Real.rpow_add hp, Nat.cast_ofNat]
    congr 1
    norm_num
  have hq := (orientedJumpWeight_pos k).le
  unfold tailMoment
  refine ⟨mul_nonneg (mul_nonneg (by positivity) (by linarith)) hq, ?_⟩
  calc
    _ ≤ (2 * (↑(k + 1 : ℕ) : ℝ) ^ 2) * orientedJumpWeight k := by
      apply mul_le_mul_of_nonneg_right _ hq
      push_cast
      nlinarith
    _ ≤ (2 * (↑(k + 1 : ℕ) : ℝ) ^ 2) *
        (C * (↑(k + 1 : ℕ) : ℝ) ^ (-(5 / 2) : ℝ)) :=
      mul_le_mul_of_nonneg_left (h k).2 (by positivity)
    _ = _ := by rw [he]; ring

private theorem jump_telescope
    {q f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) {m : ℕ}
    (hstep : ∀ k ≥ m, f k - f (k + 1) = q k) (hm : Summable (fun k => q (k + m))) :
    HasSum (fun k => q (k + m)) (f m) := by
  apply hm.hasSum_iff_tendsto_nat.mpr
  have hlim : Tendsto (fun n => f m - f (n + m)) atTop (𝓝 (f m)) := by
    simpa only [sub_zero, Function.comp_def] using
      ((tendsto_const_nhds (x := f m)).sub (hf.comp (tendsto_add_atTop_nat m)))
  apply hlim.congr'
  filter_upwards with n
  have htel (j : ℕ) : (∑ k ∈ Finset.range j, q (k + m)) = f m - f (j + m) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, ih, ← hstep (j + m) (by omega)]
      rw [show j + m + 1 = j + 1 + m by omega]
      ring
  exact (htel n).symm

/-- The oriented jump masses, shifted by one, are summable. -/
theorem orientedJumpWeight_summable : Summable orientedJumpWeight := by
  obtain ⟨c, C, hc, hC, h⟩ := orientedJumpWeight_bounds
  have hs : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-(5 / 2) : ℝ)) :=
    (Real.summable_nat_rpow.mpr (by norm_num)).comp_injective Nat.succ_injective
  exact (hs.mul_left C).of_nonneg_of_le (fun k => (orientedJumpWeight_pos k).le)
    (fun k => (h k).2)

/-- The first absolute moment of the oriented nonpositive jumps is finite. -/
theorem orientedJumpWeight_first_summable :
    Summable (fun k : ℕ => (k : ℝ) * orientedJumpWeight k) := by
  obtain ⟨c, C, hc, hC, h⟩ := orientedJumpWeight_bounds
  have hs : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ)) :=
    (Real.summable_nat_rpow.mpr (by norm_num)).comp_injective Nat.succ_injective
  refine (hs.mul_left C).of_nonneg_of_le (fun k => mul_nonneg (by positivity)
    (orientedJumpWeight_pos k).le) ?_
  intro k
  calc
    _ ≤ (↑(k + 1 : ℕ) : ℝ) * (C * (↑(k + 1 : ℕ) : ℝ) ^ (-(5 / 2) : ℝ)) := by
      exact mul_le_mul (by exact_mod_cast Nat.le_succ k) (h k).2
        (orientedJumpWeight_pos k).le (by positivity)
    _ = _ := by
      rw [← mul_left_comm]
      conv_lhs => rhs; lhs; rw [← Real.rpow_one (↑(k + 1 : ℕ) : ℝ)]
      rw [← Real.rpow_add (by positivity)]
      congr 2
      norm_num

private theorem tendsto_shifted_rpow_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-r)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hr).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

/-- The exact upper tail sum of the mass of one orientation. -/
theorem orientedJumpWeight_tail {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k => orientedJumpWeight (k + m)) (tailMass m) := by
  obtain ⟨c, C, hc, hC, hb⟩ := tailMass_bounds
  have ht := (tendsto_shifted_rpow_zero (show (0 : ℝ) < 3 / 2 by norm_num)).const_mul C
  have hf : Tendsto tailMass atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using ht)
      (fun k => mul_nonneg (by positivity) (orientedJumpWeight_pos k).le) (fun k => (hb k).2)
  exact jump_telescope hf (fun k hk => tailMass_step (hm.trans hk))
    ((summable_nat_add_iff m).mpr orientedJumpWeight_summable)

/-- The exact discarded first moment when jumps below `-m` are suppressed,
with the cutoff size itself included in the tail. -/
theorem orientedJumpWeight_tail_first {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k => ((k + m : ℕ) : ℝ) * orientedJumpWeight (k + m)) (tailMoment m) := by
  obtain ⟨C, hC, hb⟩ := tailMoment_bounds
  have ht := (tendsto_shifted_rpow_zero (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul C
  have hf : Tendsto tailMoment atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa using ht)
      ((eventually_ge_atTop (1 : ℕ)).mono fun k hk => (hb k hk).1)
      ((eventually_ge_atTop (1 : ℕ)).mono fun k hk => (hb k hk).2)
  exact jump_telescope hf (fun k hk => tailMoment_step (hm.trans hk))
    ((summable_nat_add_iff m).mpr orientedJumpWeight_first_summable)

/-- The two-sided tail mass bound and the truncated first-moment bound. Constants
are for one orientation; the total downward-jump law has twice these masses. -/
theorem orientedJumpWeight_tail_bounds :
    ∃ c C D : ℝ, 0 < c ∧ 0 < C ∧ 0 < D ∧ ∀ m : ℕ, 1 ≤ m →
      c * ((m + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) ≤ (∑' k, orientedJumpWeight (k + m)) ∧
      (∑' k, orientedJumpWeight (k + m)) ≤ C * ((m + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) ∧
      (∑' k, ((k + m : ℕ) : ℝ) * orientedJumpWeight (k + m)) ≤
        D * ((m + 1 : ℕ) : ℝ) ^ (-(1 / 2) : ℝ) := by
  obtain ⟨c, C, hc, hC, hmass⟩ := tailMass_bounds
  obtain ⟨D, hD, hmoment⟩ := tailMoment_bounds
  refine ⟨c, C, D, hc, hC, hD, fun m hm => ?_⟩
  rw [(orientedJumpWeight_tail hm).tsum_eq, (orientedJumpWeight_tail_first hm).tsum_eq]
  exact ⟨(hmass m).1, (hmass m).2, (hmoment m hm).2⟩

/-- The up-step mass and the two oriented down-step masses form a probability law.
Its signed first moment is zero. -/
theorem orientedJumpWeight_normalized_centered :
    1 / Real.sqrt 3 + 2 * (∑' k, orientedJumpWeight k) = 1 ∧
      1 / Real.sqrt 3 = 2 * ∑' k : ℕ, (k : ℝ) * orientedJumpWeight k := by
  have h₀ : orientedJumpWeight 0 = (2 - Real.sqrt 3) / 4 := by
    simp [orientedJumpWeight, z_eq_zClosed partitionFunction (by decide : 1 ≤ 1)]
  have h₁ : orientedJumpWeight 1 = Real.sqrt 3 / 16 := by
    unfold orientedJumpWeight
    rw [z_eq_zClosed partitionFunction (by decide : 1 ≤ 2), zClosed_two]
    ring
  have hsqrt : Real.sqrt (3 : ℝ) ≠ 0 := by positivity
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have he : 1 / Real.sqrt 3 = Real.sqrt 3 / 3 := by
    field_simp
    nlinarith
  have hsum : (∑' k, orientedJumpWeight k) = orientedJumpWeight 0 + tailMass 1 := by
    have hh := orientedJumpWeight_summable.sum_add_tsum_nat_add 1
    rw [(orientedJumpWeight_tail (m := 1) le_rfl).tsum_eq] at hh
    simpa only [Finset.range_one, Finset.sum_singleton] using hh.symm
  have hmoment : (∑' k : ℕ, (k : ℝ) * orientedJumpWeight k) = tailMoment 1 := by
    have hh := orientedJumpWeight_first_summable.sum_add_tsum_nat_add 1
    rw [(orientedJumpWeight_tail_first (m := 1) le_rfl).tsum_eq] at hh
    simpa only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, zero_add]
      using hh.symm
  have ht : tailMass 1 = Real.sqrt 3 / 12 := by
    unfold tailMass
    rw [h₁, Nat.cast_one]
    ring
  have ht' : tailMoment 1 = Real.sqrt 3 / 6 := by
    unfold tailMoment
    rw [h₁, Nat.cast_one]
    ring
  constructor
  · rw [he, hsum, h₀, ht]
    ring
  · rw [he, hmoment, ht']
    ring

private theorem sum_inverse_sqrt (n : ℕ) :
    (∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ (-(1 / 2) : ℝ)) ≤
      2 * Real.sqrt n := by
  calc
    _ ≤ ∑ k ∈ Finset.range n,
        (2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ)) := by
      apply Finset.sum_le_sum
      intro k _
      have hp : (0 : ℝ) < (↑(k + 1) : ℝ) := by positivity
      have hs := Real.sqrt_pos.2 hp
      rw [Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow, inv_eq_one_div, div_le_iff₀ hs]
      have hmono := Real.sqrt_le_sqrt (show (k : ℝ) ≤ ↑(k + 1) by exact_mod_cast Nat.le_succ k)
      have hs₁ := Real.sq_sqrt hp.le
      have hs₀ := Real.sq_sqrt (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      push_cast at hs₁ ⊢
      nlinarith [sq_nonneg (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ))]
    _ = _ := by
      simpa using Finset.sum_range_sub (fun k : ℕ => 2 * Real.sqrt (k : ℝ)) n

/-- The second moment below the cutoff is at most a constant times its square root. -/
theorem orientedJumpWeight_truncated_second :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      (∑ k ∈ Finset.range m, (k : ℝ) ^ 2 * orientedJumpWeight k) ≤ C * Real.sqrt m := by
  obtain ⟨c, C, hc, hC, h⟩ := orientedJumpWeight_bounds
  refine ⟨2 * C, by positivity, fun m => ?_⟩
  have hterm (k : ℕ) : (k : ℝ) ^ 2 * orientedJumpWeight k ≤
      C * ((k + 1 : ℕ) : ℝ) ^ (-(1 / 2) : ℝ) := by
    have hp : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    calc
      _ ≤ ((k + 1 : ℕ) : ℝ) ^ 2 *
          (C * ((k + 1 : ℕ) : ℝ) ^ (-(5 / 2) : ℝ)) := by
        exact mul_le_mul (pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast Nat.le_succ k) 2) (h k).2
          (orientedJumpWeight_pos k).le (by positivity)
      _ = _ := by
        rw [← mul_left_comm]
        conv_lhs => rhs; lhs; rw [← Real.rpow_natCast ((k + 1 : ℕ) : ℝ) 2]
        rw [← Real.rpow_add hp, Nat.cast_ofNat]
        congr 2
        norm_num
  calc
    _ ≤ ∑ k ∈ Finset.range m, C * ((k + 1 : ℕ) : ℝ) ^ (-(1 / 2) : ℝ) :=
      Finset.sum_le_sum (fun k _ => hterm k)
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_comm 2 C, mul_assoc]
      exact mul_le_mul_of_nonneg_left (sum_inverse_sqrt m) hC.le


/-- The normalized perimeter potential is comparable to the square root of the perimeter. -/
theorem walkPotential_sqrt_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p : ℕ, 1 ≤ p →
      c * Real.sqrt p ≤ walkPotential p ∧ walkPotential p ≤ C * Real.sqrt p := by
  obtain ⟨c, hc, C, hC, h⟩ := Z_bounds partitionFunction
  let a := Real.sqrt 6 / (18 * Real.sqrt Real.pi)
  let A := Real.sqrt 6 / Real.sqrt Real.pi
  have ha : 0 < a := by dsimp [a]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨c * a, C * A, by positivity, by positivity, fun p hp => ?_⟩
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp
  have hz : (0 : ℝ) < 12 ^ p := by positivity
  have hw₁ : c * (p : ℝ) ^ (-(5 / 2) : ℝ) ≤ perimeterWeight p := by
    apply (le_div_iff₀ hz).mpr
    convert (h p hp).1 using 1
    ring
  have hw₂ : perimeterWeight p ≤ C * (p : ℝ) ^ (-(5 / 2) : ℝ) := by
    apply (div_le_iff₀ hz).mpr
    convert (h p hp).2 using 1
    ring
  have hf₁ : a * (p : ℝ) ^ 3 ≤ cycleWeight p :=
    (cycleWeight_comparison partitionFunction hp).1
  have hf₂ : cycleWeight p ≤ A * (p : ℝ) ^ 3 :=
    (cycleWeight_comparison partitionFunction hp).2
  have hpower : (p : ℝ) ^ (-(5 / 2) : ℝ) * (p : ℝ) ^ 3 = Real.sqrt p := by
    rw [← Real.rpow_natCast (p : ℝ) 3, ← Real.rpow_add hpos, Real.sqrt_eq_rpow]
    congr 1
    norm_num
  rw [walkPotential_eq_mul hp]
  constructor
  · have hb := mul_le_mul hw₁ hf₁ (by positivity) (perimeterWeight_pos hp).le
    convert hb using 1
    rw [← hpower]
    ring
  · have hb := mul_le_mul hw₂ hf₂ (le_trans (by positivity) hf₁) (by positivity)
    convert hb using 1
    rw [← hpower]
    ring


end LemmaF
end PlanarMapsGrowthFragmentations
