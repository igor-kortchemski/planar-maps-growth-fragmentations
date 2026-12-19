/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFDisplacement
public import PlanarMapsGrowthFragmentations.StageB.LemmaFTrialMass

/-!
# Uniform mass of the controlled phase-two paths
-/

@[expose] public section
open scoped BigOperators

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

/-- The window mass times the truncated, displacement-controlled background mass,
summed over the rounded-up number of slots, is bounded below uniformly in scale. -/
theorem phaseTwo_controlled_mass :
    ∃ a ε : ℝ, 0 < a ∧ 0 < ε ∧ ∀ s : ℕ, 1 ≤ s →
      let n := ⌈a * (s : ℝ) ^ 3⌉₊
      ε ≤ (n : ℝ) * targetJumpMass s *
        idealRestrictedStay (fun e => (jumpIncrement e : ℝ))
          (fun e => s ^ 2 ≤ e.loss) (s ^ 2 : ℕ) (n - 1) 0 := by
  obtain ⟨c, V, hc, hV, hexit⟩ := idealExit_perimeter_bound
  obtain ⟨d, U, hd, hU, hmass⟩ := target_jump_mass_bounds
  let a := min c (1 / (4 * (V + U + 1)))
  have ha : 0 < a := lt_min hc (by positivity)
  have hac : a ≤ c := min_le_left _ _
  have haV : a * V ≤ 1 / 4 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hV.le).trans ?_
    rw [one_div_mul_eq_div]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have haU : a * U ≤ 1 / 4 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hU.le).trans ?_
    rw [one_div_mul_eq_div]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  refine ⟨a, a * d / 2, ha, by positivity, fun s hs => ?_⟩
  let n := ⌈a * (s : ℝ) ^ 3⌉₊
  let m := s ^ 2
  let z := 2 * tailMass m
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hm : 1 ≤ m := Nat.one_le_pow _ _ hs
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hz : 0 ≤ z := by
    unfold z tailMass
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (orientedJumpWeight_pos _).le)
  have hz' : z ≤ 1 := by
    have ht := orientedJumpWeight_summable.sum_add_tsum_nat_add m
    rw [(orientedJumpWeight_tail hm).tsum_eq] at ht
    have hsum : 0 ≤ ∑ k ∈ Finset.range m, orientedJumpWeight k :=
      Finset.sum_nonneg fun k _ => (orientedJumpWeight_pos k).le
    have h := orientedJumpWeight_normalized_centered.1
    rw [← ht] at h
    dsimp [z]
    linarith [show 0 ≤ 1 / Real.sqrt (3 : ℝ) by positivity]
  have hpos : 0 < a * (s : ℝ) ^ 3 := by positivity
  have hn : 1 ≤ n := Nat.ceil_pos.mpr hpos
  have hn' : ((n - 1 : ℕ) : ℝ) ≤ a * (s : ℝ) ^ 3 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
    exact sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one hpos.le).le
  have hmul : ((n - 1 : ℕ) : ℝ) * z ≤ 1 / 4 := by
    refine (mul_le_mul hn' (hmass s hs).2 hz (by positivity)).trans ?_
    have he : a * (s : ℝ) ^ 3 * (U / (s : ℝ) ^ 3) = a * U := by field_simp
    rwa [he]
  have hpow : (3 / 4 : ℝ) ≤ (1 - z) ^ (n - 1) := by
    have hh := one_add_mul_le_pow (show (-2 : ℝ) ≤ -z by linarith) (n - 1)
    rw [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at hh
    linarith
  have hinv : (m : ℝ) ^ (-(3 / 2) : ℝ) = ((s : ℝ) ^ 3)⁻¹ := scale_rpow s hs
  have hscale : (m : ℝ) ^ (3 / 2 : ℝ) = (s : ℝ) ^ 3 := by
    rw [Real.rpow_neg hm'.le, inv_inj] at hinv
    exact hinv
  have ht : ((n - 1 : ℕ) : ℝ) ≤ c * (m : ℝ) ^ (3 / 2 : ℝ) := by
    rw [hscale]
    exact hn'.trans (mul_le_mul_of_nonneg_right hac (by positivity))
  let X := fun e => (jumpIncrement e : ℝ)
  have hex : idealExit X m (n - 1) 0 ≤ 1 / 4 := by
    refine (hexit hm ht).trans ?_
    rw [hinv]
    have he : V * (a * (s : ℝ) ^ 3) * ((s : ℝ) ^ 3)⁻¹ = a * V := by field_simp
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn' hV.le)
      (by positivity)).trans ?_
    rwa [he]
  have hstay := idealRestrictedStay_lower X (fun e => m ≤ e.loss) m (n - 1) 0
  rw [jumpMean_largeJump hm] at hstay
  have hgood : 1 / 2 ≤ idealRestrictedStay X (fun e => m ≤ e.loss) m (n - 1) 0 := by
    change 3 / 4 ≤ (1 - 2 * tailMass m) ^ (n - 1) at hpow
    linarith
  have hfirst : a * d ≤ (n : ℝ) * targetJumpMass s := by
    calc
      _ = a * (s : ℝ) ^ 3 * (d / (s : ℝ) ^ 3) := by field_simp
      _ ≤ _ := mul_le_mul (Nat.le_ceil _) (hmass s hs).1 (by positivity) (Nat.cast_nonneg _)
  change a * d / 2 ≤ (n : ℝ) * targetJumpMass s * _
  simpa only [div_eq_mul_inv, one_mul] using
    mul_le_mul hfirst hgood (by norm_num : (0 : ℝ) ≤ 1 / 2)
      ((by positivity : 0 ≤ a * d).trans hfirst)

end LemmaF
end PlanarMapsGrowthFragmentations
