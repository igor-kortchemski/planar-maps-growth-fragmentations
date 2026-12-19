/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Weights.Kernels

/-!
# Global bounds from the sharp partition-function limit

A positive sequence with a positive limit has global two-sided bounds; the finite initial segment is
handled explicitly. Application to the scaled closed partition function gives the bounds used for
the peeling tail estimates.
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations

open Filter Topology
open scoped Real

namespace K1Weights

private lemma positive_bounds_of_tendsto {u : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (hu : ∀ p, 1 ≤ p → 0 < u p) (hlim : Tendsto u atTop (𝓝 a)) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ p, 1 ≤ p → c ≤ u p ∧ u p ≤ C := by
  have hev : ∀ᶠ p in atTop, a / 2 < u p ∧ u p < 2 * a :=
    (tendsto_order.1 hlim).1 (a / 2) (by linarith) |>.and
      ((tendsto_order.1 hlim).2 (2 * a) (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  obtain ⟨M, hM⟩ := Finset.exists_le ((Finset.Ico 1 N).image u)
  have huM {p : ℕ} (hp : p ∈ Finset.Ico 1 N) : u p ≤ M := by
    apply hM
    exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
  by_cases hN1 : N ≤ 1
  · refine ⟨a / 2, by linarith, max (2 * a) M, lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
    intro p hp
    have h := hN p (by omega)
    exact ⟨h.1.le, h.2.le.trans (le_max_left _ _)⟩
  · have hne : (Finset.Ico 1 N).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    obtain ⟨q, hq, hqmin⟩ := Finset.exists_min_image (Finset.Ico 1 N) u hne
    have hqpos : 1 ≤ q := (Finset.mem_Ico.1 hq).1
    refine ⟨min (a / 2) (u q), lt_min (by linarith) (hu q hqpos),
      max (2 * a) M, lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
    intro p hp
    by_cases hpN : p < N
    · constructor
      · exact (min_le_right _ _).trans (hqmin p (Finset.mem_Ico.mpr ⟨hp, hpN⟩))
      · exact (huM (Finset.mem_Ico.mpr ⟨hp, hpN⟩)).trans (le_max_right _ _)
    · have h := hN p (by omega)
      exact ⟨(min_le_left _ _).trans h.1.le, h.2.le.trans (le_max_left _ _)⟩

private lemma scaled_mul (z : ℝ) {p : ℕ} (hp : 1 ≤ p) :
    (z / 12 ^ p * (p : ℝ) ^ (5 / 2 : ℝ)) * (12 ^ p * (p : ℝ) ^ (-(5 / 2) : ℝ)) = z := by
  rw [Real.rpow_neg (by positivity)]
  have hp' : (p : ℝ) ^ (5 / 2 : ℝ) ≠ 0 := by positivity
  have h12 : (12 : ℝ) ^ p ≠ 0 := by positivity
  field_simp [hp', h12]

/-- Global two-sided `12^p p^(-5/2)` bounds for the closed coefficients. -/
theorem zClosed_bounds :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, 1 ≤ p →
      c * (12 : ℝ) ^ p * (p : ℝ) ^ (-(5 / 2) : ℝ) ≤ zClosed p ∧
      zClosed p ≤ C * (12 : ℝ) ^ p * (p : ℝ) ^ (-(5 / 2) : ℝ) := by
  let u : ℕ → ℝ := fun p => zClosed p / 12 ^ p * (p : ℝ) ^ (5 / 2 : ℝ)
  have hA : (0 : ℝ) < 1 / (32 * √(3 * Real.pi)) := by positivity
  obtain ⟨c, hc, C, hC, h⟩ := positive_bounds_of_tendsto hA
    (fun p hp => by exact mul_pos (div_pos (zClosed_pos hp) (by positivity)) (by positivity))
    tendsto_zClosed_scaled
  refine ⟨c, hc, C, hC, fun p hp => ?_⟩
  have hupos : 0 < u p := by
    unfold u
    exact mul_pos (div_pos (zClosed_pos hp) (by positivity)) (by positivity)
  have hvpos : 0 < 12 ^ p * (p : ℝ) ^ (-(5 / 2) : ℝ) := by positivity
  constructor
  · have hm := mul_le_mul_of_nonneg_right (h p hp).1 hvpos.le
    rw [scaled_mul (zClosed p) hp] at hm
    simpa only [mul_assoc] using hm
  · have hm := mul_le_mul_of_nonneg_right (h p hp).2 hvpos.le
    rw [scaled_mul (zClosed p) hp] at hm
    simpa only [mul_assoc] using hm

/-- Global two-sided `12^p p^(-5/2)` bounds for the partition function. -/
theorem Z_bounds (hZ : PartitionFunction) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, 1 ≤ p →
      c * (12 : ℝ) ^ p * (p : ℝ) ^ (-(5 / 2) : ℝ) ≤ Z p ∧
      Z p ≤ C * (12 : ℝ) ^ p * (p : ℝ) ^ (-(5 / 2) : ℝ) := by
  obtain ⟨c, hc, C, hC, h⟩ := zClosed_bounds
  exact ⟨c, hc, C, hC, fun p hp => by simpa only [z_eq_zClosed hZ hp] using h p hp⟩

end K1Weights
end PlanarMapsGrowthFragmentations
