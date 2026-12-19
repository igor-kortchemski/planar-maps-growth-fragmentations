/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.Lemma25WalkMoments
public import PlanarMapsGrowthFragmentations.StageB.LemmaE2Moments

/-!
# The perimeter displacement of the UIPT spine

Positive drift of the spine gives a bounded perimeter correction for the exponential
potential. It follows directly from the truncated walk mean and monotonicity of the harmonic
function.
-/

@[expose] public section

open scoped Real
open Finset

namespace PlanarMapsGrowthFragmentations
namespace StageB
namespace LemmaE2

open Lemma25Node K1Weights HeightTail

private lemma spineWeight_succ_ge {z : ℕ} (hz : 1 ≤ z) :
    spineWeight z ≤ spineWeight (z + 1) := by
  have hc : C (z + 1) * (z : ℝ) = 6 * (2 * z + 1 : ℝ) * C z := by
    by_cases h : z = 1
    · subst z
      have hpi : √(2 * Real.pi) ≠ 0 := by positivity
      rw [C_one, C_two]
      norm_num
      field_simp
      norm_num
    · exact C_succ_mul (by omega)
  have hz₀ : (0 : ℝ) < z := by exact_mod_cast hz
  have hC := (C_pos hz).le
  have hC' : 12 * C z ≤ C (z + 1) := by
    apply (mul_le_mul_iff_right₀ hz₀).mp
    nlinarith only [hc, hC]
  unfold spineWeight
  rw [pow_succ]
  calc
    _ ≤ (C (z + 1) / 12) / (12 : ℝ) ^ z :=
      div_le_div_of_nonneg_right ((le_div_iff₀ (by norm_num : (0 : ℝ) < 12)).mpr
        (by simpa only [mul_comm] using hC')) (by positivity)
    _ = _ := by ring

private lemma spineWeight_le {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    spineWeight i ≤ spineWeight j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact ih.trans (spineWeight_succ_ge (hi.trans hj))

private lemma truncated_first_le_spine {z : ℕ} (hz : 1 ≤ z) :
    (3 * z - 1 : ℝ) * walkTail z ≤ spineStep (fun j => (j : ℝ) - z) z := by
  rw [← walk_truncated_first hz, spineStep]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
  have hw := spineWeight_pos hz
  have hUp : (1 / √3 : ℝ) ≤ (1 / √3) * (spineWeight (z + 1) / spineWeight z) * 1 := by
    rw [mul_one]
    exact le_mul_of_one_le_right (by positivity) ((one_le_div hw).mpr (spineWeight_succ_ge hz))
  have hs : -(2 * ∑ k ∈ range z, (k : ℝ) * spineDown k) ≤
      ∑ k ∈ range z, 2 * (spineDown k * (spineWeight (z - k) / spineWeight z) *
        (((z - k : ℕ) : ℝ) - z)) := by
    rw [mul_sum, ← sum_neg_distrib]
    apply sum_le_sum
    intro k hk
    have hk' := mem_range.mp hk
    rw [Nat.cast_sub hk'.le]
    have hr : spineWeight (z - k) / spineWeight z ≤ 1 :=
      (div_le_one hw).mpr (spineWeight_le (by omega) (by omega))
    have hh := mul_le_mul_of_nonneg_left hr
      (show 0 ≤ 2 * (k : ℝ) * spineDown k by have := spineDown_nonneg k; positivity)
    linarith only [hh]
  linarith only [hs, hUp]

private lemma tail_upper :
    ∃ B : ℝ, 0 < B ∧ ∀ z : ℕ, 1 ≤ z → walkTail z ≤ B / ((z : ℝ) * √(z : ℝ)) := by
  obtain ⟨_, _, B, hB, h⟩ := Z_bounds partitionFunction
  refine ⟨16 * B, by positivity, fun z hz => ?_⟩
  have hz₀ : 0 < (z : ℝ) := by exact_mod_cast hz
  have hq : spineDown z ≤ 12 * B * ((z + 1 : ℕ) : ℝ) ^ (-(5 / 2) : ℝ) := by
    unfold spineDown
    apply (div_le_iff₀ (by positivity)).mpr
    simpa only [pow_succ, mul_assoc, mul_comm, mul_left_comm] using (h (z + 1) (by omega)).2
  have he (x : ℝ) (hx : 0 < x) : x * x ^ (-(5 / 2) : ℝ) = x ^ (-(3 / 2) : ℝ) := by
    calc
      _ = x ^ (1 : ℝ) * x ^ (-(5 / 2) : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hx]; norm_num
  have hpow : (z : ℝ) ^ (-(3 / 2) : ℝ) = ((z : ℝ) * √(z : ℝ))⁻¹ := by
    rw [Real.rpow_neg hz₀.le, Real.sqrt_eq_rpow]
    congr 1
    calc
      _ = (z : ℝ) ^ (1 + 1 / 2 : ℝ) := by norm_num
      _ = _ := by rw [Real.rpow_add hz₀, Real.rpow_one]
  unfold walkTail
  rw [← Nat.cast_succ]
  calc
    _ ≤ (4 / 3) * ((z + 1 : ℕ) : ℝ) *
        (12 * B * ((z + 1 : ℕ) : ℝ) ^ (-(5 / 2) : ℝ)) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    _ = 16 * B * ((z + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) := by
      rw [← he _ (by positivity)]
      ring
    _ ≤ 16 * B * (z : ℝ) ^ (-(3 / 2) : ℝ) := by
      have hcast : (z : ℝ) ≤ ((z + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ z
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hz₀ hcast (by norm_num)) (by positivity)
    _ = 16 * B / ((z : ℝ) * √(z : ℝ)) := by rw [hpow, div_eq_mul_inv]

/-- On peeling the infinite-descended hole, the mean perimeter displacement is bounded below
by a constant times `1 / √z` and its second moment above by a constant times `√z`. -/
theorem spine_displacement_moments :
    ∃ a B : ℝ, 0 < a ∧ 0 < B ∧ ∀ z : ℕ, 1 ≤ z →
      a / √(z : ℝ) ≤ spineStep (fun j => (j : ℝ) - z) z ∧
      spineStep (fun j => ((j : ℝ) - z) ^ 2) z ≤ B * √(z : ℝ) := by
  obtain ⟨a, ha, hlo⟩ := spine_invWeight_drift_ge
  obtain ⟨c, _, hc, _, hw⟩ := spineWeight_comparison
  obtain ⟨B, hB, hb⟩ := tail_upper
  refine ⟨a * c, 1 + 3 * B, by positivity, by positivity, fun z hz => ?_⟩
  have hz₀ : 0 < (z : ℝ) := by exact_mod_cast hz
  have hs := Real.sqrt_pos.mpr hz₀
  have hw₀ := spineWeight_pos hz
  have hsz : (1 : ℝ) ≤ √(z : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hz)
  constructor
  · have hh := hlo z hz
    rw [spine_invWeight_drift hz] at hh
    change a / (z : ℝ) ^ 2 ≤ walkTail z / spineWeight z at hh
    have hh' := (le_div_iff₀ hw₀).mp hh
    calc
      _ = (z : ℝ) * ((a / (z : ℝ) ^ 2) * (c * √(z : ℝ))) := by
        field_simp
        nlinarith only [Real.sq_sqrt hz₀.le]
      _ ≤ (z : ℝ) * walkTail z :=
        mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (hw z hz).1
          (by positivity)).trans hh') hz₀.le
      _ ≤ (3 * z - 1 : ℝ) * walkTail z := by
        have hcast : 1 ≤ (z : ℝ) := by exact_mod_cast hz
        exact mul_le_mul_of_nonneg_right (by linarith) (walkTail_pos z).le
      _ ≤ _ := truncated_first_le_spine hz
  · let up := (1 / √3) * (spineWeight (z + 1) / spineWeight z)
    have hup : up ≤ 1 := by
      have h := spineStep_one hz
      have hn : 0 ≤ ∑ k ∈ range z, 2 *
          (spineDown k * (spineWeight (z - k) / spineWeight z) * 1) := by
        apply sum_nonneg
        intro k hk
        have hk' := mem_range.mp hk
        have := spineDown_nonneg k
        have := (spineWeight_pos (by omega : 1 ≤ z - k)).le
        positivity
      unfold spineStep at h
      dsimp only at h
      change up * 1 + _ = 1 at h
      linarith only [h, hn]
    have hss : (∑ k ∈ range z, 2 * (spineDown k * (spineWeight (z - k) / spineWeight z) *
        (((z - k : ℕ) : ℝ) - z) ^ 2)) ≤ 2 * ∑ k ∈ range z, (k : ℝ) ^ 2 * spineDown k := by
      rw [mul_sum]
      apply sum_le_sum
      intro k hk
      have hk' := mem_range.mp hk
      have hratio := (div_le_one hw₀).mpr (spineWeight_le (by omega : 1 ≤ z - k) (by omega))
      have hd := spineDown_nonneg k
      rw [Nat.cast_sub hk'.le]
      have h := mul_le_mul_of_nonneg_left hratio (show 0 ≤ 2 * spineDown k * (k : ℝ) ^ 2
        by positivity)
      linarith only [h]
    have htr : 2 * ∑ k ∈ range z, (k : ℝ) ^ 2 * spineDown k ≤ 3 * B * √(z : ℝ) := by
      have he := walk_truncated_second hz
      have hh := mul_le_mul_of_nonneg_left (hb z hz) (show 0 ≤ 3 * (z : ℝ) ^ 2 by positivity)
      have hh' : 3 * (z : ℝ) ^ 2 * (B / ((z : ℝ) * √(z : ℝ))) = 3 * B * √(z : ℝ) := by
        field_simp
        nlinarith only [Real.sq_sqrt hz₀.le]
      rw [hh'] at hh
      have hq : 0 ≤ (1 / √3 : ℝ) := by positivity
      linarith only [he, hh, (walkTail_pos z).le, hq]
    unfold spineStep
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, one_pow, mul_one]
    change up + _ ≤ _
    linarith only [hup, hss, htr, hsz]

end LemmaE2
end StageB
end PlanarMapsGrowthFragmentations
