/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Weights.Comparisons
public import Mathlib.RingTheory.PowerSeries.Binomial

/-!
# Coefficients used in the peeling convolution identities

The two sequences `d` and `e` are signed generalized binomial coefficients. Their Vandermonde
convolutions prove the one-step peeling identities without an analytic generating-function detour.
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations

open Finset
open scoped Nat Real

namespace K1Weights

private lemma sqrtThree_ne' : √3 ≠ 0 := by positivity

/-- The rescaled closed partition function. -/
noncomputable def qCoeff (p : ℕ) : ℝ := zClosed p / 12 ^ p

/-- The signed coefficients of `(1 - X)^(3/2)`. -/
noncomputable def d (p : ℕ) : ℝ := (-1 : ℝ) ^ p * Ring.choose (3 / 2 : ℝ) p

/-- The positive coefficients of `(1 - X)^(-1/2)`. -/
noncomputable def e (p : ℕ) : ℝ := (-1 : ℝ) ^ p * Ring.choose (-(1 / 2) : ℝ) p

/-- The rescaled coefficient carrying `p * volumeWeight p`. -/
noncomputable def uCoeff (p : ℕ) : ℝ := qCoeff p * (p * volumeWeight p)

noncomputable def v (p : ℕ) : ℝ := p * e p / (24 * √3)

private lemma choose_mul_succ (a : ℝ) (k : ℕ) :
    Ring.choose a (k + 1) * (k + 1 : ℝ) = Ring.choose a k * (a - k : ℝ) := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose a (k + 1)
  have hk := Ring.descPochhammer_eq_factorial_smul_choose a k
  rw [descPochhammer_succ_right, Polynomial.smeval_mul, hk, Nat.factorial_succ] at h
  apply (mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) : (k ! : ℝ) ≠ 0))
  simpa [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast,
    nsmul_eq_mul, Nat.cast_succ, Nat.factorial_ne_zero,
    mul_comm, mul_left_comm, mul_assoc] using h.symm

lemma dsc (p : ℕ) : d (p + 1) * (2 * (p + 1 : ℝ)) = d p * (2 * p - 3 : ℝ) := by
  have h := choose_mul_succ (3 / 2 : ℝ) p
  simp only [d, pow_succ]
  linear_combination -2 * (-1 : ℝ) ^ p * h

lemma esc (p : ℕ) : e (p + 1) * (2 * (p + 1 : ℝ)) = e p * (2 * p + 1 : ℝ) := by
  have h := choose_mul_succ (-(1 / 2) : ℝ) p
  simp only [e, pow_succ]
  linear_combination -2 * (-1 : ℝ) ^ p * h

private lemma qCoeff_succ_mul {p : ℕ} (hp : 2 ≤ p) :
    qCoeff (p + 1) * (2 * (p + 1 : ℝ)) = qCoeff p * (2 * p - 3 : ℝ) := by
  have h := zClosed_succ_mul hp
  unfold qCoeff
  rw [pow_succ]
  calc
    zClosed (p + 1) / (12 ^ p * 12) * (2 * (p + 1 : ℝ)) =
        zClosed (p + 1) * (p + 1 : ℝ) / (6 * 12 ^ p) := by ring
    _ = 6 * (2 * p - 3 : ℝ) * zClosed p / (6 * 12 ^ p) := by rw [h]
    _ = zClosed p / 12 ^ p * (2 * p - 3 : ℝ) := by ring

lemma d_zero : d 0 = 1 := by simp [d]
lemma d_one : d 1 = -(3 / 2 : ℝ) := by simp [d]

lemma d_two : d 2 = 3 / 8 := by
  have h := dsc 1
  rw [d_one] at h
  norm_num at h ⊢
  linarith

lemma e_zero : e 0 = 1 := by simp [e]
lemma e_one : e 1 = 1 / 2 := by simp [e]

lemma e_two : e 2 = 3 / 8 := by
  have h := esc 1
  rw [e_one] at h
  norm_num at h ⊢
  linarith

lemma qCoeff_one : qCoeff 1 = (2 - √3) / 48 := by
  rw [qCoeff, zClosed_one]
  norm_num
  ring

lemma qCoeff_two : qCoeff 2 = 1 / (64 * √3) := by
  rw [qCoeff, zClosed_two]
  norm_num
  field_simp [sqrtThree_ne']
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

private lemma qCoeff_pos {p : ℕ} (hp : 1 ≤ p) : 0 < qCoeff p := by
  unfold qCoeff
  exact div_pos (zClosed_pos hp) (by positivity)

lemma qCoeff_two_eq_d : qCoeff 2 = d 2 / (24 * √3) := by
  rw [qCoeff_two, d_two]
  ring

private lemma qCoeff_next_eq_d {p : ℕ} (hp : 2 ≤ p)
    (h : qCoeff p = d p / (24 * √3)) : qCoeff (p + 1) = d (p + 1) / (24 * √3) := by
  have hq := qCoeff_succ_mul hp
  have hd := dsc p
  calc
    qCoeff (p + 1) = qCoeff p * (2 * p - 3 : ℝ) / (2 * (p + 1 : ℝ)) := by
      apply (eq_div_iff (by positivity : (2 * (p + 1 : ℝ)) ≠ 0)).2
      exact hq
    _ = d p / (24 * √3) * (2 * p - 3 : ℝ) / (2 * (p + 1 : ℝ)) := by rw [h]
    _ = d (p + 1) / (24 * √3) := by
      field_simp [sqrtThree_ne']
      nlinarith [hd]

/-- At perimeter at least two, `qCoeff` is the signed three-halves coefficient, up to `24 * √3`. -/
lemma qCoeff_eq_d {p : ℕ} (hp : 2 ≤ p) : qCoeff p = d p / (24 * √3) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hp
  induction n with
  | zero => simpa using qCoeff_two_eq_d
  | succ n ih =>
      rw [show 2 + (n + 1) = (2 + n) + 1 by omega]
      exact qCoeff_next_eq_d (by omega) (ih (by omega))

/-- The exceptional coefficient differs from the generic one by exactly `1 / 24`. -/
lemma qCoeff_one_sub_d : qCoeff 1 - d 1 / (24 * √3) = 1 / 24 := by
  rw [qCoeff_one, d_one]
  field_simp [sqrtThree_ne']
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

lemma uCoeff_one : uCoeff 1 = 1 / (48 * √3) := by
  rw [uCoeff, qCoeff_one]
  simp only [volumeWeight, Nat.cast_one, one_mul, ↓reduceIte]
  field_simp [sqrtThree_ne']
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

lemma uCoeff_two : uCoeff 2 = 1 / (32 * √3) := by
  rw [uCoeff, qCoeff_two]
  simp only [volumeWeight, show ¬2 = 1 by norm_num, ↓reduceIte]
  norm_num
  ring

lemma uCoeff_one_eq_v : uCoeff 1 = v 1 := by
  rw [uCoeff_one, v, e_one]
  norm_num
  ring

lemma uCoeff_two_eq_v : uCoeff 2 = v 2 := by
  rw [uCoeff_two, v, e_two]
  norm_num
  ring

private lemma uCoeff_succ_mul {p : ℕ} (hp : 2 ≤ p) :
    uCoeff (p + 1) * (2 * p : ℝ) = uCoeff p * (2 * p + 1 : ℝ) := by
  have hq := qCoeff_succ_mul hp
  simp only [uCoeff, volumeWeight, show p ≠ 1 by omega, show p + 1 ≠ 1 by omega, ↓reduceIte]
  push_cast at hq ⊢
  calc
    _ = (qCoeff (p + 1) * (2 * ((p : ℝ) + 1))) *
          ((p : ℝ) * (2 * p - 1) * (2 * p + 1) / 3) := by ring
    _ = (qCoeff p * (2 * (p : ℝ) - 3)) *
          ((p : ℝ) * (2 * p - 1) * (2 * p + 1) / 3) := by rw [hq]
    _ = _ := by ring

private lemma v_succ_mul {p : ℕ} (_hp : 1 ≤ p) :
    v (p + 1) * (2 * p : ℝ) = v p * (2 * p + 1 : ℝ) := by
  have he := esc p
  simp only [v]
  push_cast at he ⊢
  calc
    _ = (e (p + 1) * (2 * ((p : ℝ) + 1))) * (p / (24 * √3)) := by ring
    _ = (e p * (2 * (p : ℝ) + 1)) * (p / (24 * √3)) := by rw [he]
    _ = _ := by ring

private lemma uCoeff_next_eq_v {p : ℕ} (hp : 2 ≤ p)
    (h : uCoeff p = v p) : uCoeff (p + 1) = v (p + 1) := by
  have hu := uCoeff_succ_mul hp
  have hv := v_succ_mul (by omega : 1 ≤ p)
  calc
    uCoeff (p + 1) = uCoeff p * (2 * p + 1 : ℝ) / (2 * p : ℝ) := by
      apply (eq_div_iff (by positivity : (2 * (p : ℝ)) ≠ 0)).2
      exact hu
    _ = v p * (2 * p + 1 : ℝ) / (2 * p : ℝ) := by rw [h]
    _ = v (p + 1) := by
      apply (div_eq_iff (by positivity : (2 * (p : ℝ)) ≠ 0)).2
      exact hv.symm

/-- The coefficient with weight `p * g(p)` is `p` times the minus-one-half coefficient. -/
lemma uCoeff_eq_e {p : ℕ} (hp : 1 ≤ p) :
    uCoeff p = p * e p / (24 * √3) := by
  change uCoeff p = v p
  by_cases h1 : p = 1
  · subst p
    exact uCoeff_one_eq_v
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ p by omega)
    induction n with
    | zero => simpa using uCoeff_two_eq_v
    | succ n ih =>
        rw [show 2 + (n + 1) = (2 + n) + 1 by omega]
        exact uCoeff_next_eq_v (by omega) (ih (by omega) (by omega))

lemma qCoeff_ne_zero {p : ℕ} (hp : 1 ≤ p) : qCoeff p ≠ 0 := (qCoeff_pos hp).ne'

lemma e_pos (p : ℕ) : 0 < e p := by
  have he : e p = Nat.centralBinom p / 4 ^ p := by
    induction p with
    | zero => simp [e_zero]
    | succ p ih =>
        have h := esc p
        have hn : (0 : ℝ) < 2 * (p + 1 : ℝ) := by positivity
        apply (mul_left_cancel₀ hn.ne')
        calc
          2 * (p + 1 : ℝ) * e (p + 1) = e (p + 1) * (2 * (p + 1 : ℝ)) := by ring
          _ = e p * (2 * p + 1 : ℝ) := h
          _ = (Nat.centralBinom p / 4 ^ p : ℝ) * (2 * p + 1 : ℝ) := by rw [ih]
          _ = 2 * (p + 1 : ℝ) * (Nat.centralBinom (p + 1) / 4 ^ (p + 1) : ℝ) := by
            have hc : (((p + 1 : ℕ) : ℝ) * Nat.centralBinom (p + 1)) =
                2 * (2 * p + 1 : ℝ) * Nat.centralBinom p := by
              exact_mod_cast Nat.succ_mul_centralBinom_succ p
            rw [pow_succ]
            push_cast at hc ⊢
            field_simp
            nlinarith [hc]
  rw [he]
  exact div_pos (by exact_mod_cast Nat.centralBinom_pos p) (by positivity)

lemma e_ne_zero (p : ℕ) : e p ≠ 0 := (e_pos p).ne'

end K1Weights
end PlanarMapsGrowthFragmentations
