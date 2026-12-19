/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.EnumerationSup

/-!
# Zero-volume masses and the uniform volume bound

A crude zero-volume estimate, together with the positive-volume result, completes estimate (2.2).
-/

@[expose] public section

open Filter Topology Set
open scoped Real Nat BigOperators

namespace PlanarMapsGrowthFragmentations
namespace StageB
namespace EnumerationZero

private lemma ncard_zero_eq (p : ℕ) (hp : 2 ≤ p) :
    (triangulations 0 p).ncard = catalan (p - 2) := by
  rw [Enumeration.ncard_triangulations, BGW.RandomMaps.simpleBoundaryTriangulationCount_def,
    BGW.RandomMaps.simpleBoundaryTriangulationCount_eq_krikunSimpleBoundaryCoefficient,
    BGW.RandomMaps.krikunSimpleBoundaryCoefficient_def,
    ite_eq_right (show ¬(p = 0 ∨ 0 = 0 ∧ p = 1) by omega), ite_eq_left rfl]

private lemma ncard_zero_le (p : ℕ) (hp : 2 ≤ p) :
    (triangulations 0 p).ncard ≤ p * 4 ^ p := by
  rw [ncard_zero_eq p hp]
  calc
    catalan (p - 2) = Nat.centralBinom (p - 2) / (p - 2 + 1) := by
      rw [catalan_eq_centralBinom_div]
    _ ≤ Nat.centralBinom (p - 2) := Nat.div_le_self _ _
    _ ≤ 4 ^ (p - 2) := Nat.centralBinom_le_four_pow _
    _ ≤ 4 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ p * 4 ^ p := by
      apply Nat.le_mul_of_pos_left
      omega

private lemma bounded_poly_exp : ∃ B : ℝ, 0 < B ∧ ∀ p : ℕ,
    (p : ℝ) ^ (11 / 2 : ℝ) * (1 / 3 : ℝ) ^ p ≤ B := by
  let F : ℕ → ℝ := fun p => (p : ℝ) ^ (11 / 2 : ℝ) * (1 / 3 : ℝ) ^ p
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (11 / 2 : ℝ)
    (Real.log 3) (Real.log_pos (by norm_num))).comp tendsto_natCast_atTop_atTop
  have hF : Tendsto F atTop (𝓝 0) := by
    apply ht.congr'
    filter_upwards [] with p
    dsimp [F]
    have hlog : Real.log (1 / 3 : ℝ) = -Real.log 3 := by
      rw [show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num, Real.log_inv]
    calc
      (p : ℝ) ^ (11 / 2 : ℝ) * Real.exp (-Real.log 3 * p) =
          (p : ℝ) ^ (11 / 2 : ℝ) * (Real.exp (Real.log (1 / 3 : ℝ))) ^ p := by
        rw [← Real.exp_nat_mul, hlog]
        ring_nf
      _ = _ := by rw [Real.exp_log (by norm_num)]
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1
    (Metric.isBounded_range_of_tendsto F hF)
  refine ⟨max 1 R, by positivity, fun p => ?_⟩
  have hr := hR (Set.mem_range_self p)
  simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hr
  exact (le_abs_self (F p)).trans (hr.trans (le_max_right _ _))

private lemma volumeProbability_zero_le : ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, 2 ≤ p →
    volumeProbability 0 p ≤ C / (p : ℝ) ^ 2 := by
  obtain ⟨c, hc, D, hD, hZ⟩ := K1Weights.Z_bounds partitionFunction
  obtain ⟨B, hB, hbound⟩ := bounded_poly_exp
  refine ⟨B / c, div_pos hB hc, fun p hp => ?_⟩
  have hpR : (0 : ℝ) < p := by positivity
  have hz : 0 < Z p := K1Weights.Z_pos partitionFunction (by omega)
  have hzlo := (hZ p (by omega)).1
  have hcount := ncard_zero_le p hp
  have hfinal : (p : ℝ) ^ (11 / 2 : ℝ) * (1 / 3 : ℝ) ^ p ≤ B := hbound p
  calc
    volumeProbability 0 p = ((triangulations 0 p).ncard : ℝ) / Z p := by
      unfold volumeProbability
      simp
    _ ≤ (p * 4 ^ p : ℝ) / Z p := by
      have hcountR : ((triangulations 0 p).ncard : ℝ) ≤ (p * 4 ^ p : ℝ) := by
        exact_mod_cast hcount
      exact div_le_div_of_nonneg_right hcountR hz.le
    _ ≤ (p * 4 ^ p : ℝ) / (c * (12 : ℝ) ^ p * (p : ℝ) ^ (-(5 / 2 : ℝ))) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity) hzlo
    _ = (1 / c) * (p : ℝ) ^ (7 / 2 : ℝ) * (1 / 3 : ℝ) ^ p := by
      rw [Real.rpow_neg hpR.le]
      have hgeom : (4 : ℝ) ^ p / 12 ^ p = (1 / 3 : ℝ) ^ p := by
        rw [← div_pow]
        norm_num
      calc
        _ = (1 / c) * ((4 : ℝ) ^ p / 12 ^ p) * (p * (p : ℝ) ^ (5 / 2 : ℝ)) := by
          field_simp
        _ = _ := by
          rw [hgeom, show (7 / 2 : ℝ) = 1 + 5 / 2 by norm_num,
            Real.rpow_add hpR, Real.rpow_one]
          ring
    _ = (1 / c) * ((p : ℝ) ^ (11 / 2 : ℝ) * (1 / 3 : ℝ) ^ p) / (p : ℝ) ^ 2 := by
      rw [show (11 / 2 : ℝ) = 7 / 2 + 2 by norm_num,
        Real.rpow_add hpR]
      field_simp [Real.rpow_natCast]
      exact (Real.rpow_natCast (p : ℝ) 2).symm
    _ ≤ (B / c) / (p : ℝ) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      convert mul_le_mul_of_nonneg_left hfinal (by positivity : (0 : ℝ) ≤ 1 / c) using 1
      ring

private lemma volumeProbability_zero_one : volumeProbability 0 1 = 0 := by
  have hzero : (triangulations 0 1).ncard = 0 := by
    rw [Enumeration.ncard_triangulations, BGW.RandomMaps.simpleBoundaryTriangulationCount_def,
      BGW.RandomMaps.simpleBoundaryTriangulationCount_eq_krikunSimpleBoundaryCoefficient,
      BGW.RandomMaps.krikunSimpleBoundaryCoefficient_def]
    norm_num
  simp [volumeProbability, hzero]

/-- Uniform bound (2.2) over all nonnegative volumes and all positive perimeters. -/
theorem volumeProbability_le_const_div_sq : ∃ C : ℝ, 0 < C ∧ ∀ n p : ℕ,
    1 ≤ p → volumeProbability n p ≤ C / (p : ℝ) ^ 2 := by
  obtain ⟨C₁, hC₁, hpos⟩ := EnumerationSup.volumeProbability_le_const_div_sq_of_pos
  obtain ⟨C₂, hC₂, hzero⟩ := volumeProbability_zero_le
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun n p hp => ?_⟩
  rcases n with _ | n
  · by_cases hp1 : p = 1
    · subst p
      rw [volumeProbability_zero_one]
      positivity
    · exact (hzero p (by omega)).trans
        (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
  · exact (hpos (n + 1) p (by omega) hp).trans
      (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))

end EnumerationZero
end StageB
end PlanarMapsGrowthFragmentations
