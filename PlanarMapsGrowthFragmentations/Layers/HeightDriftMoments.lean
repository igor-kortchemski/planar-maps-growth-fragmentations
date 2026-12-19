/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.PSeries
public import PlanarMapsGrowthFragmentations.Layers.HeightDriftArithmetic
public import PlanarMapsGrowthFragmentations.Weights.DriftBounds
public import PlanarMapsGrowthFragmentations.Weights.Transitions

/-!
# Uniform first and second moments of the height increment

We sum over ordered splits and bound their contributions in terms of the smaller perimeter.
-/

@[expose] public section

open scoped BigOperators

namespace PlanarMapsGrowthFragmentations
namespace Lemma13Geometry

open K1Weights

/-- The expected interpolated-height change under the ordered peeling law. -/
noncomputable def drift (m j : ℕ) : ℝ :=
  bNew m * growIncrement m j +
    ∑ k ∈ Finset.range m, bSplit m k * splitIncrement m j k

/-- The second moment of the height increment under the ordered peeling law. -/
noncomputable def secondMoment (m j : ℕ) : ℝ :=
  bNew m * growIncrement m j ^ 2 +
    ∑ k ∈ Finset.range m, bSplit m k * splitIncrement m j k ^ 2

/-- Creation changes the mean by at most the reciprocal of the old perimeter. -/
theorem abs_grow_le {m j : ℕ} (hm : 0 < m) (hj : j ≤ m) :
    |growIncrement m j| ≤ 1 / (m : ℝ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
  have h₁ : 0 ≤ (j : ℝ) / m := by positivity
  have h₂ : (j : ℝ) / m ≤ 1 := (div_le_one hm').mpr hj'
  unfold growIncrement
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr h₂) (by positivity))]
  exact (div_le_div_of_nonneg_right (by linarith : 1 - (j : ℝ) / m ≤ 1)
    (by positivity)).trans (one_div_le_one_div_of_le hm' (by linarith))

private theorem bNew_le_one (hZ : PartitionFunction) {m : ℕ} (hm : 3 ≤ m) : bNew m ≤ 1 := by
  have h := peeling_probabilities hZ (show 1 ≤ m by omega)
  simp only [show m ≠ 2 by omega, ite_false, add_zero] at h
  have hs : 0 ≤ ∑ k ∈ Finset.range m, bSplit m k :=
    Finset.sum_nonneg fun k hk => bSplit_nonneg hZ (by omega) (Finset.mem_range.mp hk)
  linarith

private theorem bound_power {m j k : ℕ} (hk : k < m) (hj : j ≤ m)
    {C : ℝ} (hb : bSplit m k ≤ C * (min (k + 1) (m - k) : ℕ) ^ (-(5 / 2) : ℝ))
    (hbn : 0 ≤ bSplit m k) (s : ℕ) :
    bSplit m k * |splitIncrement m j k| ^ s ≤
      C * ((min (k + 1) (m - k) : ℕ) : ℝ) ^ ((s : ℝ) - 5 / 2) / (m : ℝ) ^ s := by
  let l := min (k + 1) (m - k)
  have hl : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by dsimp [l]; omega)
  have hml : (min k (m - k - 1) : ℕ) ≤ l := by dsimp [l]; omega
  have hδ : |splitIncrement m j k| ≤ (l : ℝ) / m :=
    (abs_splitIncrement_le hk hj).trans <|
      div_le_div_of_nonneg_right (by exact_mod_cast hml) (Nat.cast_nonneg _)
  calc
    _ ≤ (C * (l : ℝ) ^ (-(5 / 2) : ℝ)) * ((l : ℝ) / m) ^ s :=
      mul_le_mul hb (pow_le_pow_left₀ (abs_nonneg _) hδ _) (by positivity)
        (le_trans hbn hb)
    _ = _ := by
      rw [div_pow, ← mul_div_assoc, mul_assoc, ← Real.rpow_natCast (l : ℝ) s,
        ← Real.rpow_add hl, show -(5 / 2 : ℝ) + s = (s : ℝ) - 5 / 2 by ring]

private theorem sum_small_power (m : ℕ) (z : ℝ) :
    ∑ k ∈ Finset.range m, ((min (k + 1) (m - k) : ℕ) : ℝ) ^ z ≤
      2 * ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) ^ z := by
  have href : (∑ k ∈ Finset.range m, ((m - k : ℕ) : ℝ) ^ z) =
      ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) ^ z := by
    rw [← Finset.sum_range_reflect (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ z) m]
    exact Finset.sum_congr rfl fun k hk => by
      have := Finset.mem_range.mp hk
      rw [show m - k = m - 1 - k + 1 by omega]
  rw [two_mul]
  nth_rw 2 [← href]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  rcases le_total (k + 1) (m - k) with h | h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · rw [min_eq_right h]
    exact le_add_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private theorem sum_inverseSqrt (m : ℕ) :
    ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) ^ (-(1 / 2) : ℝ) ≤ 2 * √(m : ℝ) := by
  calc
    _ ≤ ∑ k ∈ Finset.range m, (2 * √((k + 1 : ℕ) : ℝ) - 2 * √(k : ℝ)) := by
      apply Finset.sum_le_sum
      intro k _
      have hp : (0 : ℝ) < (↑(k + 1) : ℝ) := by positivity
      have hs := Real.sqrt_pos.2 hp
      rw [Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow, inv_eq_one_div, div_le_iff₀ hs]
      have hmono := Real.sqrt_le_sqrt (show (k : ℝ) ≤ ↑(k + 1) by exact_mod_cast Nat.le_succ k)
      have hs₁ := Real.sq_sqrt hp.le
      have hs₀ := Real.sq_sqrt (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      push_cast at hs₁ ⊢
      nlinarith [sq_nonneg (√((k : ℝ) + 1) - √(k : ℝ))]
    _ = _ := by
      simpa using Finset.sum_range_sub (fun k : ℕ => 2 * √(k : ℝ)) m

private theorem sum_first_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ,
      ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) ≤ B := by
  have hs : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ)) :=
    (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)).comp_injective
      Nat.succ_injective
  refine ⟨∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ),
    tsum_nonneg (fun _ => by positivity), fun m => ?_⟩
  exact hs.sum_le_tsum (Finset.range m) (fun _ _ => by positivity)

/-- The absolute drift is uniformly of order `1/m` and the increment second moment is
uniformly of order `m^(-3/2)`. -/
theorem drift_secondMoment_bounds (hZ : PartitionFunction) :
    ∃ C : ℝ, 0 < C ∧ ∀ m j : ℕ, 3 ≤ m → j ≤ m →
      |drift m j| ≤ C / m ∧ secondMoment m j ≤ C * (m : ℝ) ^ (-(3 / 2) : ℝ) := by
  obtain ⟨C, hC, hb⟩ := split_bound hZ
  obtain ⟨B, hB, hsum⟩ := sum_first_bound
  refine ⟨1 + 2 * C * B + 4 * C, by positivity, fun m j hm hj => ?_⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hg := abs_grow_le (show 0 < m by omega) hj
  have hnew := bNew_nonneg hZ (show 1 ≤ m by omega)
  have hn := bNew_le_one hZ hm
  have H (s : ℕ) :
      ∑ k ∈ Finset.range m, bSplit m k * |splitIncrement m j k| ^ s ≤
        (2 * C * ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) ^ ((s : ℝ) - 5 / 2)) /
          (m : ℝ) ^ s := by
    calc
      _ ≤ ∑ k ∈ Finset.range m,
          C * ((min (k + 1) (m - k) : ℕ) : ℝ) ^ ((s : ℝ) - 5 / 2) / (m : ℝ) ^ s := by
        apply Finset.sum_le_sum
        intro k hk
        exact bound_power (Finset.mem_range.mp hk) hj
          (hb m (by omega) k (Finset.mem_range.mp hk))
          (bSplit_nonneg hZ (by omega) (Finset.mem_range.mp hk)) s
      _ ≤ _ := by
        rw [← Finset.sum_div, ← Finset.mul_sum, mul_comm 2 C, mul_assoc]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left (sum_small_power m _) hC.le
  constructor
  · have H₁ := H 1
    norm_num at H₁
    have hg' : |bNew m * growIncrement m j| ≤ 1 / (m : ℝ) := by
      rw [abs_mul, abs_of_nonneg hnew]
      simpa using mul_le_mul hn hg (abs_nonneg _) zero_le_one
    calc
      _ ≤ |bNew m * growIncrement m j| +
          ∑ k ∈ Finset.range m, |bSplit m k * splitIncrement m j k| :=
        (abs_add_le ..).trans (add_le_add_right (Finset.abs_sum_le_sum_abs ..) _)
      _ ≤ 1 / (m : ℝ) + (2 * C * B) / m := by
        apply add_le_add hg'
        refine le_trans ?_ (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hsum m) (by positivity)) hm'.le)
        simp only [Nat.cast_add, Nat.cast_one]
        refine le_trans (Finset.sum_le_sum ?_) H₁
        intro k hk
        rw [abs_mul, abs_of_nonneg (bSplit_nonneg hZ (by omega) (Finset.mem_range.mp hk))]
      _ ≤ _ := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hm'.le
  · have H₂ := H 2
    norm_num at H₂
    have hg' : bNew m * growIncrement m j ^ 2 ≤ (1 / (m : ℝ)) ^ 2 := by
      rw [← sq_abs]
      simpa using mul_le_mul hn (pow_le_pow_left₀ (abs_nonneg _) hg 2)
        (sq_nonneg _) zero_le_one
    have hr : 2 * C * (2 * √(m : ℝ)) / (m : ℝ) ^ 2 =
        4 * C * (m : ℝ) ^ (-(3 / 2) : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (m : ℝ) 2,
        show (-(3 / 2) : ℝ) = 1 / 2 - (↑(2 : ℕ) : ℝ) by norm_num,
        Real.rpow_sub hm']
      ring
    have hsmall : (1 / (m : ℝ)) ^ 2 ≤ (m : ℝ) ^ (-(3 / 2) : ℝ) := by
      rw [div_pow, one_pow, one_div, ← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_neg hm'.le]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ m by omega))
        (by norm_num)
    have hsum₂ : (∑ k ∈ Finset.range m, bSplit m k * splitIncrement m j k ^ 2) ≤
        4 * C * (m : ℝ) ^ (-(3 / 2) : ℝ) := by
      rw [← hr]
      exact H₂.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by simpa using sum_inverseSqrt m) (by positivity))
        (by positivity))
    calc
      _ ≤ (m : ℝ) ^ (-(3 / 2) : ℝ) + 4 * C * (m : ℝ) ^ (-(3 / 2) : ℝ) :=
        add_le_add (hg'.trans hsmall) hsum₂
      _ ≤ _ := by
        rw [← one_add_mul]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

end Lemma13Geometry
end PlanarMapsGrowthFragmentations
