/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFJump

/-!
# Mass of a prescribed phase-two jump

The independent model prescribes one jump in the window, in one orientation, and
requires all the other jumps to be below the window. The number of steps is rounded up.
-/

@[expose] public section

open scoped BigOperators

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

/-- The window of sizes used for the side polygon. Its upper limit may be excluded. -/
noncomputable def targetJumpMass (s : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico (s ^ 2) (2 * s ^ 2), orientedJumpWeight k

/-- The squared perimeter scale to power minus three halves is the inverse cubed scale. -/
theorem scale_rpow (s : ℕ) (hs : 1 ≤ s) :
    ((s ^ 2 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) = ((s : ℝ) ^ 3)⁻¹ := by
  have hp : (0 : ℝ) < s := by exact_mod_cast hs
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp.le]
  rw [show (↑(2 : ℕ) : ℝ) * -(3 / 2) = -(3 : ℝ) by norm_num,
    Real.rpow_neg hp.le, Real.rpow_ofNat]

/-- At scale `s`, the target window has mass at least a constant times `s^(-3)`,
and jumps at or above the window have total mass at most a constant times `s^(-3)`. -/
theorem target_jump_mass_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s : ℕ, 1 ≤ s →
      c / (s : ℝ) ^ 3 ≤ targetJumpMass s ∧ 2 * tailMass (s ^ 2) ≤ C / (s : ℝ) ^ 3 := by
  obtain ⟨c, C, hc, hC, h⟩ := orientedJumpWeight_bounds
  obtain ⟨b, D, E, hb, hD, hE, htail⟩ := orientedJumpWeight_tail_bounds
  let c' := c * (2 : ℝ) ^ (-(5 / 2) : ℝ)
  refine ⟨c', 2 * D, by dsimp [c']; positivity, by positivity, fun s hs => ?_⟩
  let m := s ^ 2
  have hm : 1 ≤ m := Nat.one_le_pow _ _ hs
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hscale : (m : ℝ) ^ (-(3 / 2) : ℝ) = ((s : ℝ) ^ 3)⁻¹ := scale_rpow s hs
  have hwindow (k : ℕ) (hk : k ∈ Finset.Ico m (2 * m)) :
      c * ((2 * m : ℕ) : ℝ) ^ (-(5 / 2) : ℝ) ≤ orientedJumpWeight k := by
    have hkm : k + 1 ≤ 2 * m := Finset.mem_Ico.mp hk |>.2
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
      (by exact_mod_cast hkm) (by norm_num : -(5 / 2 : ℝ) ≤ 0)) hc.le).trans (h k).1
  constructor
  · have he : c' / (s : ℝ) ^ 3 = (m : ℝ) * (c * ((2 * m : ℕ) : ℝ) ^ (-(5 / 2) : ℝ)) := by
      rw [div_eq_mul_inv, ← hscale, Nat.cast_mul, Nat.cast_ofNat,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hm'.le]
      have hpow : (m : ℝ) * (m : ℝ) ^ (-(5 / 2) : ℝ) =
          (m : ℝ) ^ (-(3 / 2) : ℝ) := by
        conv_lhs => lhs; rw [← Real.rpow_one (m : ℝ)]
        rw [← Real.rpow_add hm', show 1 + -(5 / 2 : ℝ) = -(3 / 2) by norm_num]
      dsimp [c']
      conv_lhs => rw [← hpow]
      ring
    rw [he]
    change _ ≤ ∑ k ∈ Finset.Ico m (2 * m), orientedJumpWeight k
    calc
      _ = ∑ _k ∈ Finset.Ico m (2 * m), c * ((2 * m : ℕ) : ℝ) ^ (-(5 / 2) : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ico, show 2 * m - m = m by omega, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hwindow
  · have hh := (htail m hm).2.1
    rw [(orientedJumpWeight_tail hm).tsum_eq] at hh
    calc
      _ ≤ 2 * (D * ((m + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ)) :=
        mul_le_mul_of_nonneg_left hh (by norm_num)
      _ ≤ 2 * (D * (m : ℝ) ^ (-(3 / 2) : ℝ)) := by
        have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
        have hr := Real.rpow_le_rpow_of_nonpos hm' hle (show -(3 / 2 : ℝ) ≤ 0 by norm_num)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hD.le) (by norm_num)
      _ = _ := by rw [hscale, div_eq_mul_inv, mul_assoc]

/-- The mass of a prescribed, correctly oriented jump in exactly one slot among
the rounded-up phase-two steps, with all other jumps strictly below the window,
has a positive lower bound independent of scale. -/
theorem phaseTwo_prescribed_mass :
    ∃ a ε : ℝ, 0 < a ∧ 0 < ε ∧ ∀ s : ℕ, 1 ≤ s →
      let n := ⌈a * (s : ℝ) ^ 3⌉₊
      ε ≤ (n : ℝ) * targetJumpMass s * (1 - 2 * tailMass (s ^ 2)) ^ (n - 1) := by
  obtain ⟨c, C, hc, hC, hb⟩ := target_jump_mass_bounds
  let a := 1 / (2 * (C + 1))
  have ha : 0 < a := by dsimp [a]; positivity
  have haC : a * C ≤ 1 / 2 := by
    rw [show a * C = C / (2 * (C + 1)) by dsimp [a]; ring]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  refine ⟨a, a * c / 2, ha, by positivity, fun s hs => ?_⟩
  let n := ⌈a * (s : ℝ) ^ 3⌉₊
  let z := 2 * tailMass (s ^ 2)
  have hz : 0 ≤ z := by
    unfold z tailMass
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (orientedJumpWeight_pos _).le)
  have hz' : z ≤ 1 := by
    have hm : 1 ≤ s ^ 2 := Nat.one_le_pow _ _ hs
    have ht := orientedJumpWeight_summable.sum_add_tsum_nat_add (s ^ 2)
    rw [(orientedJumpWeight_tail hm).tsum_eq] at ht
    have hsum : 0 ≤ ∑ k ∈ Finset.range (s ^ 2), orientedJumpWeight k :=
      Finset.sum_nonneg fun k _ => (orientedJumpWeight_pos k).le
    have h := orientedJumpWeight_normalized_centered.1
    rw [← ht] at h
    dsimp [z]
    linarith [show 0 ≤ 1 / Real.sqrt (3 : ℝ) by positivity]
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hpos : 0 < a * (s : ℝ) ^ 3 := by positivity
  have hn : 1 ≤ n := Nat.ceil_pos.mpr hpos
  have hn' : ((n - 1 : ℕ) : ℝ) ≤ a * (s : ℝ) ^ 3 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
    exact sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one hpos.le).le
  have hmul : ((n - 1 : ℕ) : ℝ) * z ≤ 1 / 2 := by
    refine (mul_le_mul hn' (hb s hs).2 hz (by positivity)).trans ?_
    have he : a * (s : ℝ) ^ 3 * (C / (s : ℝ) ^ 3) = a * C := by field_simp
    rwa [he]
  have hpow : (1 / 2 : ℝ) ≤ (1 - z) ^ (n - 1) := by
    have hh := one_add_mul_le_pow (show (-2 : ℝ) ≤ -z by linarith) (n - 1)
    rw [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at hh
    linarith
  have hfirst : a * c ≤ (n : ℝ) * targetJumpMass s := by
    calc
      _ = a * (s : ℝ) ^ 3 * (c / (s : ℝ) ^ 3) := by field_simp
      _ ≤ _ := mul_le_mul (Nat.le_ceil _) (hb s hs).1 (by positivity) (Nat.cast_nonneg _)
  change a * c / 2 ≤ (n : ℝ) * targetJumpMass s * (1 - z) ^ (n - 1)
  convert mul_le_mul hfirst hpow (by norm_num : (0 : ℝ) ≤ 1 / 2)
    ((by positivity : 0 ≤ a * c).trans hfirst) using 1
  ring

end LemmaF
end PlanarMapsGrowthFragmentations
