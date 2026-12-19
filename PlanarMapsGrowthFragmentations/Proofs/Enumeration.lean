/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Counting.BGWTransport
public import PlanarMapsGrowthFragmentations.Statements.Discrete

import all BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxGenerating

/-!
# Enumeration of triangulations with a simple boundary
-/

@[expose] public section

open scoped Nat

namespace PlanarMapsGrowthFragmentations
namespace Enumeration
open BGW.RandomMaps

private theorem choose_mul_factorial_sq (p : ℕ) :
    (2 * p).choose p * p ! ^ 2 = (2 * p)! := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * p) (k := p) (by omega)
  rw [show 2 * p - p = p by omega] at h
  simpa only [pow_two, mul_assoc] using h

private theorem zero_volume (p : ℕ) (hp : 2 ≤ p) :
    4 * p ! ^ 2 * (2 * p - 1)‼ * catalan (p - 2) =
      p * (2 * p)! * (2 * p - 5)‼ := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  cases q with
  | zero => norm_num [catalan_zero, Nat.doubleFactorial, Nat.factorial]
  | succ q =>
    let k := q + 1
    change 4 * (k + 2)! ^ 2 * (2 * (k + 2) - 1)‼ * catalan (k + 2 - 2) =
      (k + 2) * (2 * (k + 2))! * (2 * (k + 2) - 5)‼
    have hk : 1 ≤ k := by omega
    have hcat : (k + 1) * catalan k * k ! ^ 2 = (2 * k)! := by
      rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom]
      exact choose_mul_factorial_sq k
    rw [show k + 2 - 2 = k by omega, show 2 * (k + 2) - 1 = ((2 * k - 1) + 2) + 2 by omega,
      Nat.doubleFactorial_add_two, Nat.doubleFactorial_add_two,
      show 2 * k - 1 + 2 = 2 * k + 1 by omega, show 2 * (k + 2) - 5 = 2 * k - 1 by omega,
      show 2 * (k + 2) = 2 * k + 4 by omega, Nat.factorial_succ (k + 1), Nat.factorial_succ k,
      Nat.factorial_succ (2 * k + 3), Nat.factorial_succ (2 * k + 2),
      Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k), ← hcat]
    ring

private theorem positive_volume (n p : ℕ) (hn : 1 ≤ n) (hp : 1 ≤ p) :
    simpleBoundaryTriangulationCount n p * n ! * (2 * p + n - 1)‼ =
      4 ^ (n - 1) * (2 * p + 3 * n - 5)‼ * p * (2 * p).choose p := by
  have hm : (simpleBoundaryTriangulationCount n p : ℤ) = simpleBoundaryCoefficient n p := by
    rw [simpleBoundaryTriangulationCount_def,
      simpleBoundaryTriangulationCount_eq_krikunSimpleBoundaryCoefficient,
      simpleBoundaryCoefficient_eq_formula, krikunSimpleBoundaryCoefficient_def]
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  rcases Nat.eq_or_lt_of_le hp with rfl | hp
  · have h := simpleBoundaryCoefficient_succ_one i
    rw [← hm] at h
    rw [show 2 * 1 + (i + 1) - 1 = i + 2 by omega,
      show 2 * 1 + 3 * (i + 1) - 5 = 3 * i by omega, Nat.add_sub_cancel,
      show (2 * 1 : ℕ).choose 1 = 2 by decide, mul_one]
    exact_mod_cast h
  · obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
    have h := simpleBoundaryCoefficient_succ_add_two i q
    rw [← hm] at h
    rw [show 2 * (q + 2) + (i + 1) - 1 = 2 * q + i + 4 by omega,
      show 2 * (q + 2) + 3 * (i + 1) - 5 = 2 * q + 3 * i + 2 by omega,
      Nat.add_sub_cancel]
    exact_mod_cast h

/-- Krikun's denominator-cleared count transported to the frozen dart-map census. -/
theorem main : Enumeration := by
  intro n p hp hnp
  rw [ncard_triangulations]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hp' : 2 ≤ p := by
      by_contra! h
      have : p = 1 := by omega
      exact hnp (by simp [this])
    rw [simpleBoundaryTriangulationCount_def,
      simpleBoundaryTriangulationCount_eq_krikunSimpleBoundaryCoefficient,
      krikunSimpleBoundaryCoefficient_def]
    rw [ite_eq_right (show ¬(p = 0 ∨ (0 = 0 ∧ p = 1)) by omega), ite_eq_left rfl]
    simpa only [Nat.factorial_zero, mul_one, add_zero, pow_zero, one_mul, Nat.mul_zero]
      using zero_volume p hp'
  · calc
      _ = 4 * p ! ^ 2 *
          (simpleBoundaryTriangulationCount n p * n ! * (2 * p + n - 1)‼) := by ring
      _ = (4 ^ (n - 1) * 4) * p * ((2 * p).choose p * p ! ^ 2) *
          (2 * p + 3 * n - 5)‼ := by rw [positive_volume n p hn hp]; ring
      _ = _ := by
        rw [choose_mul_factorial_sq, ← pow_succ, show n - 1 + 1 = n by omega]

end Enumeration
end PlanarMapsGrowthFragmentations
