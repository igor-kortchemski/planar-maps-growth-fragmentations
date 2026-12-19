/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.SpineOccupation

/-!
# The annular first-contact reward along the perimeter spine

Below the outer perimeter, use occupation with reciprocal weight. Above it,
the capped reciprocal spine potential controls the expected reward.
-/

@[expose] public section

open scoped BigOperators Real

namespace PlanarMapsGrowthFragmentations
namespace StageB.Corollary26

open Lemma25Node K1Weights

/-- Weight of an opened polygon with a marked position on the outer boundary,
divided by the spine normalization of the inner perimeter. -/
noncomputable def contactReward (p j : ℕ) : ℝ :=
  (p : ℝ) * Z (j + p + 1) / C j

/-- Constant factors pull out of cumulative spine rewards. -/
theorem spineReward_mul (c : ℝ) (r : ℕ → ℝ) (n j : ℕ) :
    spineReward (fun z => c * r z) n j = c * spineReward r n j := by
  have hstep (f : ℕ → ℝ) (z : ℕ) :
      spineStep (fun k => c * f k) z = c * spineStep f z := by
    simp only [spineStep, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro k _
      ring
  induction n generalizing j with
  | zero => simp [spineReward]
  | succ n ih => simp only [spineReward, funext ih, hstep, mul_add]

private theorem contactReward_le :
    ∃ B : ℝ, 0 < B ∧ ∀ p j : ℕ, 1 ≤ p → 1 ≤ j →
      contactReward p j ≤
        (B * (12 : ℝ) ^ p) * ((p : ℝ) / (√(j : ℝ) *
          ((j : ℝ) + p + 1) ^ 2 * √((j : ℝ) + p + 1))) := by
  obtain ⟨_, _, K, hK, hZ⟩ := Z_bounds partitionFunction
  obtain ⟨c, _, hc, _, hw⟩ := spineWeight_comparison
  refine ⟨12 * K / c, by positivity, fun p j hp hj => ?_⟩
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hcj : c * √(j : ℝ) * (12 : ℝ) ^ j ≤ C j := by
    have h := (hw j hj).1
    rwa [spineWeight, le_div_iff₀ (by positivity)] at h
  have hs : 0 < (j : ℝ) + p + 1 := by positivity
  have hpower : ((j : ℝ) + p + 1) ^ (-(5 / 2) : ℝ) =
      1 / (((j : ℝ) + p + 1) ^ 2 * √((j : ℝ) + p + 1)) := by
    rw [Real.rpow_neg hs.le, show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num,
      Real.rpow_add hs, Real.rpow_two, Real.sqrt_eq_rpow, one_div, one_div]
  have hZ' := (hZ (j + p + 1) (by omega)).2
  push_cast at hZ'
  rw [hpower, pow_add, pow_add, pow_one] at hZ'
  calc
    contactReward p j ≤
        (p : ℝ) * (K * ((12 : ℝ) ^ j * 12 ^ p * 12) *
          (1 / (((j : ℝ) + p + 1) ^ 2 * √((j : ℝ) + p + 1)))) /
          (c * √(j : ℝ) * 12 ^ j) := by
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hZ' hp'.le)
        (by positivity) hcj
    _ = _ := by
      field_simp [hc.ne', Real.sqrt_ne_zero'.mpr hj', Real.sqrt_ne_zero'.mpr hs, hs.ne']

private theorem shape_le (p j : ℕ) (hp : 1 ≤ p) (hj : 1 ≤ j) :
    (p : ℝ) / (√(j : ℝ) * ((j : ℝ) + p + 1) ^ 2 * √((j : ℝ) + p + 1)) ≤
      if j ≤ p then (p : ℝ)⁻¹ * (j : ℝ)⁻¹ else ((j : ℝ) ^ 2)⁻¹ := by
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  let L : ℝ := (j : ℝ) + p + 1
  have hpL : (p : ℝ) ≤ L := by dsimp [L]; linarith
  have hjL : (j : ℝ) ≤ L := by dsimp [L]; linarith
  have hL : 0 < L := hj'.trans_le hjL
  change (p : ℝ) / (√(j : ℝ) * L ^ 2 * √L) ≤ _
  by_cases h : j ≤ p
  · rw [ite_eq_left h, ← mul_inv, ← one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      (p : ℝ) * ((p : ℝ) * j) = √(j : ℝ) * (p : ℝ) ^ 2 * √(j : ℝ) := by
        nlinarith [Real.sq_sqrt hj'.le]
      _ ≤ √(j : ℝ) * L ^ 2 * √L := by
        gcongr
  · have hjp : (p : ℝ) ≤ j := by exact_mod_cast (Nat.le_of_lt (by omega : p < j))
    rw [ite_eq_right h, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      (p : ℝ) * ((j : ℝ) ^ 2) ≤ (j : ℝ) * ((j : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hjp (by positivity)
      _ = √(j : ℝ) * ((j : ℝ) ^ 2) * √(j : ℝ) := by
        nlinarith [Real.sq_sqrt hj'.le]
      _ ≤ √(j : ℝ) * L ^ 2 * √L := by
        gcongr

/-- The expected sum of first-contact weights is bounded uniformly in the initial
inner perimeter and the number of peeling steps. -/
theorem spineReward_contact_le :
    ∃ K : ℝ, 0 < K ∧ ∀ (p n z : ℕ), 1 ≤ p → 1 ≤ z →
      spineReward (contactReward p) n z ≤ K * (p : ℝ) ^ 2 * Z p := by
  obtain ⟨B, hB, hterm⟩ := contactReward_le
  obtain ⟨E, hE, hbelow⟩ := spineReward_below_le
  obtain ⟨c, _, hc, _, hw⟩ := spineWeight_comparison
  obtain ⟨d, hd, hdrift⟩ := spine_invWeight_drift_ge
  obtain ⟨a, ha, _, _, hZ⟩ := Z_bounds partitionFunction
  refine ⟨B * (E + (c * d)⁻¹) / a, by positivity, fun p n z hp hz => ?_⟩
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  let r₁ : ℕ → ℝ := fun j => if j ≤ p then (j : ℝ)⁻¹ else 0
  let r₂ : ℕ → ℝ := fun j => if j ≤ p then 0 else ((j : ℝ) ^ 2)⁻¹
  let b := 1 / (c * √(p : ℝ))
  have hb : 0 < b := by dsimp [b]; positivity
  have hhigh : spineReward r₂ n z ≤ b / d := by
    let V : ℕ → ℝ := fun j => min b (spineWeight j)⁻¹
    have hV (j : ℕ) (hj : 1 ≤ j) : 0 ≤ V j :=
      le_min hb.le (inv_nonneg.mpr (spineWeight_pos hj).le)
    have hD (j : ℕ) (hj : 1 ≤ j) : d * r₂ j ≤ V j - spineStep V j := by
      obtain ⟨h0, h1⟩ := spine_capped_drift hj b
      by_cases h : j ≤ p
      · simpa only [r₂, ite_eq_left h, mul_zero] using h0
      · have hpj : (p : ℝ) ≤ j := by exact_mod_cast (by omega : p ≤ j)
        have hcap : (spineWeight j)⁻¹ ≤ b := by
          change _ ≤ 1 / (c * √(p : ℝ))
          rw [one_div]
          exact inv_anti₀ (by positivity)
            ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpj) hc.le).trans (hw j hj).1)
        have h := (hdrift j hj).trans ((spine_invWeight_drift hj).le.trans (h1 hcap))
        simpa only [r₂, ite_eq_right ‹¬ j ≤ p›, div_eq_mul_inv] using h
    have ht := spineReward_le_of_drift (fun j => d * r₂ j) V hV hD n z hz
    rw [spineReward_mul] at ht
    exact (le_div_iff₀ hd).mpr ((by linarith : spineReward r₂ n z * d ≤ V z).trans
      (min_le_left _ _))
  have hlow : spineReward r₁ n z ≤ E * √(p : ℝ) := (hbelow p n z hz).2
  have hpoint (j : ℕ) (hj : 1 ≤ j) : contactReward p j ≤
      (B * (12 : ℝ) ^ p) * ((p : ℝ)⁻¹ * r₁ j + r₂ j) := by
    refine (hterm p j hp hj).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h := shape_le p j hp hj
    by_cases hjp : j ≤ p <;> simpa [r₁, r₂, hjp] using h
  calc
    _ ≤ spineReward (fun j => (B * (12 : ℝ) ^ p) * ((p : ℝ)⁻¹ * r₁ j + r₂ j)) n z :=
      spineReward_mono hpoint n z hz
    _ ≤ (B * (12 : ℝ) ^ p) * ((p : ℝ)⁻¹ * (E * √(p : ℝ)) + b / d) := by
      rw [spineReward_mul, spineReward_add, spineReward_mul]
      gcongr
    _ = (B * (E + (c * d)⁻¹) / a) *
        ((p : ℝ) ^ 2 * (a * (12 : ℝ) ^ p * (p : ℝ) ^ (-(5 / 2) : ℝ))) := by
      have hs := Real.sq_sqrt hp'.le
      have hs0 := (Real.sqrt_pos.mpr hp').ne'
      have hsmall : (p : ℝ)⁻¹ * √(p : ℝ) = (√(p : ℝ))⁻¹ := by
        field_simp [hp'.ne', hs0]
        nlinarith
      have hpow : (p : ℝ) ^ 2 * (p : ℝ) ^ (-(5 / 2) : ℝ) = (√(p : ℝ))⁻¹ := by
        rw [Real.rpow_neg hp'.le, show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num,
          Real.rpow_add hp', Real.rpow_two, ← Real.sqrt_eq_rpow]
        field_simp [hp'.ne', hs0]
      have hsmall' : (p : ℝ)⁻¹ * (E * √(p : ℝ)) = E * (√(p : ℝ))⁻¹ := by
        calc
          _ = E * ((p : ℝ)⁻¹ * √(p : ℝ)) := by ring
          _ = _ := by rw [hsmall]
      rw [hsmall']
      calc
        _ = (B * (12 : ℝ) ^ p) * ((E + (c * d)⁻¹) * (√(p : ℝ))⁻¹) := by
          dsimp [b]
          ring
        _ = _ := by
          rw [show (p : ℝ) ^ 2 * (a * 12 ^ p * (p : ℝ) ^ (-(5 / 2) : ℝ)) =
            (a * 12 ^ p) * ((p : ℝ) ^ 2 * (p : ℝ) ^ (-(5 / 2) : ℝ)) by ring, hpow]
          field_simp [ha.ne']
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (hZ p hp).1
        (show 0 ≤ (p : ℝ) ^ 2 by positivity)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (by positivity :
        0 ≤ B * (E + (c * d)⁻¹) / a)

end StageB.Corollary26
end PlanarMapsGrowthFragmentations
