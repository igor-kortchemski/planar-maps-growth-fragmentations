/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Weights.Closed

/-!
# Exact cycle weights and polynomial comparisons

The exact formula for the cubic weight is proved from `PartitionFunction`; no asymptotic input is
used for the elementary comparisons with powers of the perimeter.
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations

open Filter Topology
open scoped Real

namespace K1Weights

private lemma sqrtTwo_pos : 0 < √2 := by positivity
private lemma sqrtThree_pos' : 0 < √3 := by positivity
private lemma sqrtPi_pos : 0 < √Real.pi := by positivity

lemma volumeWeight_pos {p : ℕ} (hp : 1 ≤ p) : 0 < volumeWeight p := by
  by_cases h : p = 1
  · simp [volumeWeight, h]
    positivity
  · simp [volumeWeight, h]
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
    have h₁ : 0 < 2 * (p : ℝ) - 3 := by linarith
    have h₂ : 0 < 2 * (p : ℝ) - 1 := by linarith
    positivity

/-- Comparisons of the volume weight with the square of the perimeter. -/
lemma volumeWeight_comparison {p : ℕ} (hp : 1 ≤ p) :
    (1 / 6 : ℝ) * p ^ 2 ≤ volumeWeight p ∧ volumeWeight p ≤ 3 * p ^ 2 := by
  by_cases h : p = 1
  · subst p
    simp only [volumeWeight, Nat.cast_one, one_pow, mul_one, ↓reduceIte]
    have hs : 1 ≤ √3 := Real.one_le_sqrt.mpr (by norm_num)
    constructor
    · have : 0 ≤ 2 / √3 := by positivity
      norm_num
      linarith
    · have hd : 2 / √3 ≤ 2 := (div_le_iff₀ sqrtThree_pos').2 (by nlinarith)
      linarith
  · simp [volumeWeight, h]
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
    constructor <;> nlinarith [sq_nonneg ((p : ℝ) - 2)]

/-- Recurrence of the cubic weight in the generic range \(p\geq2\). -/
lemma cycleWeight_succ_mul (hZ : PartitionFunction) {p : ℕ} (hp : 2 ≤ p) :
    cycleWeight (p + 1) * (2 * p - 3 : ℝ) * (p : ℝ) =
      cycleWeight p * (2 * p + 1 : ℝ) * (p + 1 : ℝ) := by
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hc : C (p + 1) = 6 * (2 * p + 1 : ℝ) * C p / p := by
    apply (eq_div_iff hp0).2
    exact C_succ_mul hp
  unfold cycleWeight
  have hz : Z (p + 1) = 6 * (2 * p - 3 : ℝ) * Z p / (p + 1 : ℝ) := by
    apply (eq_div_iff (by positivity : (p + 1 : ℝ) ≠ 0)).2
    rw [z_eq_zClosed hZ (by omega), z_eq_zClosed hZ (by omega)]
    exact zClosed_succ_mul hp
  have hfac : 2 * (p : ℝ) - 3 ≠ 0 := by
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  rw [hc, hz]
  field_simp [Z_ne_zero hZ (p := p + 1) (by omega), hp0, hfac]

private noncomputable def mVolumeWeight (p : ℕ) : ℝ := p * volumeWeight p

private lemma mVolumeWeight_succ_mul {p : ℕ} (hp : 2 ≤ p) :
    mVolumeWeight (p + 1) * (2 * p - 3 : ℝ) * (p : ℝ) =
      mVolumeWeight p * (2 * p + 1 : ℝ) * (p + 1 : ℝ) := by
  simp only [mVolumeWeight, volumeWeight, show p ≠ 1 by omega,
    show p + 1 ≠ 1 by omega, ↓reduceIte]
  push_cast
  ring

private lemma cycleWeight_one (hZ : PartitionFunction) :
    cycleWeight 1 = √6 / (3 * √Real.pi) * mVolumeWeight 1 := by
  have h6 : √6 = √2 * √3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
  have hpi : √(2 * Real.pi) = √2 * √Real.pi := Real.sqrt_mul (by norm_num) _
  have hr : 2 - √3 ≠ 0 := by
    have hs : √3 < 2 := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq]; positivity]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  rw [cycleWeight, C_one, z_eq_zClosed hZ (by norm_num), zClosed_one]
  simp only [mVolumeWeight, volumeWeight, Nat.cast_one, one_mul, ↓reduceIte]
  rw [h6, hpi]
  field_simp [sqrtTwo_pos.ne', sqrtThree_pos'.ne', sqrtPi_pos.ne', hr]
  ring_nf
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
    Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

private lemma cycleWeight_two (hZ : PartitionFunction) :
    cycleWeight 2 = √6 / (3 * √Real.pi) * mVolumeWeight 2 := by
  have h6 : √6 = √2 * √3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
  have hpi : √(2 * Real.pi) = √2 * √Real.pi := Real.sqrt_mul (by norm_num) _
  rw [cycleWeight, C_two, z_eq_zClosed hZ (by norm_num), zClosed_two]
  simp only [mVolumeWeight, volumeWeight, show ¬2 = 1 by norm_num, ↓reduceIte]
  norm_num
  rw [h6]
  field_simp [sqrtTwo_pos.ne', sqrtThree_pos'.ne', sqrtPi_pos.ne']
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
    Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- The exact formula \(f(p)=\sqrt6\,p\,g(p)/(3\sqrt\pi)\), including \(p=1\). -/
theorem cycleWeight_eq_sqrt (hZ : PartitionFunction) {p : ℕ} (hp : 1 ≤ p) :
    cycleWeight p = √6 / (3 * √Real.pi) * (p * volumeWeight p) := by
  change cycleWeight p = √6 / (3 * √Real.pi) * mVolumeWeight p
  by_cases h1 : p = 1
  · subst p
    exact cycleWeight_one hZ
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ p by omega)
    induction n with
    | zero => simpa using cycleWeight_two hZ
    | succ n ih =>
        have hp' : 2 ≤ 2 + n := by omega
        have hrec := cycleWeight_succ_mul hZ hp'
        have hu := mVolumeWeight_succ_mul hp'
        rw [show 2 + (n + 1) = (2 + n) + 1 by omega]
        have hnR : (2 : ℝ) ≤ (2 + n : ℕ) := by exact_mod_cast hp'
        have hfac : 0 < 2 * ((2 + n : ℕ) : ℝ) - 3 := by
          push_cast at hnR ⊢
          linarith
        have hpos : (0 : ℝ) < (2 * (2 + n : ℕ) - 3) * (2 + n : ℕ) :=
          mul_pos hfac (by positivity)
        apply (mul_right_cancel₀ hpos.ne')
        calc
          cycleWeight (2 + n + 1) * ((2 * ((2 + n : ℕ) : ℝ) - 3) * (2 + n : ℕ)) =
              cycleWeight (2 + n + 1) * (2 * ((2 + n : ℕ) : ℝ) - 3) *
                (2 + n : ℕ) := by ring
          _ = cycleWeight (2 + n) * (2 * ((2 + n : ℕ) : ℝ) + 1) *
                ((2 + n : ℕ) + 1) := hrec
          _ = (√6 / (3 * √Real.pi) * mVolumeWeight (2 + n)) *
                (2 * ((2 + n : ℕ) : ℝ) + 1) * ((2 + n : ℕ) + 1) := by
              rw [ih (by omega) (by omega)]
          _ = √6 / (3 * √Real.pi) * (mVolumeWeight (2 + n + 1) *
                ((2 * ((2 + n : ℕ) : ℝ) - 3) * (2 + n : ℕ))) := by
              rw [show mVolumeWeight (2 + n + 1) *
                  ((2 * ((2 + n : ℕ) : ℝ) - 3) * (2 + n : ℕ)) =
                  mVolumeWeight (2 + n + 1) * (2 * ((2 + n : ℕ) : ℝ) - 3) *
                    (2 + n : ℕ) by ring, hu]
              ring
          _ = √6 / (3 * √Real.pi) * mVolumeWeight (2 + n + 1) *
                ((2 * ((2 + n : ℕ) : ℝ) - 3) * (2 + n : ℕ)) := by ring

/-- The cubic weight is comparable to the cube of the perimeter. -/
lemma cycleWeight_comparison (hZ : PartitionFunction) {p : ℕ} (hp : 1 ≤ p) :
    (√6 / (18 * √Real.pi)) * p ^ 3 ≤ cycleWeight p ∧
      cycleWeight p ≤ (√6 / √Real.pi) * p ^ 3 := by
  rw [cycleWeight_eq_sqrt hZ hp]
  obtain ⟨hl, hu⟩ := volumeWeight_comparison hp
  have ha : 0 ≤ √6 / (3 * √Real.pi) := by positivity
  have hp0 : (0 : ℝ) ≤ p := by positivity
  constructor
  · have h := mul_le_mul_of_nonneg_left hl (mul_nonneg ha hp0)
    calc
      (√6 / (18 * √Real.pi)) * (p : ℝ) ^ 3 =
          √6 / (3 * √Real.pi) * p * ((1 / 6 : ℝ) * p ^ 2) := by ring
      _ ≤ √6 / (3 * √Real.pi) * (p * volumeWeight p) := by
        simpa only [mul_assoc] using h
  · have h := mul_le_mul_of_nonneg_left hu (mul_nonneg ha hp0)
    calc
      √6 / (3 * √Real.pi) * (p * volumeWeight p) =
          √6 / (3 * √Real.pi) * p * volumeWeight p := by ring
      _ ≤ √6 / (3 * √Real.pi) * p * (3 * (p : ℝ) ^ 2) := h
      _ = (√6 / √Real.pi) * (p : ℝ) ^ 3 := by ring

/-- A uniform comparison \(f(p)\leq p\,g(p)\). -/
lemma cycleWeight_le_mul_volumeWeight (hZ : PartitionFunction) {p : ℕ} (hp : 1 ≤ p) :
    cycleWeight p ≤ p * volumeWeight p := by
  rw [cycleWeight_eq_sqrt hZ hp]
  have ha : √6 / (3 * √Real.pi) ≤ 1 := by
    have h6 : √6 ≤ 3 := by
      rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq]; positivity]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hp1 : 1 ≤ √Real.pi := Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
    rw [div_le_one (by positivity)]
    nlinarith
  exact mul_le_of_le_one_left
    (mul_nonneg (by positivity) (volumeWeight_pos hp).le) ha

end K1Weights
end PlanarMapsGrowthFragmentations
