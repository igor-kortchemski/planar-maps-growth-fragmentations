/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFTrial
public import PlanarMapsGrowthFragmentations.Weights.Transitions

/-!
# The harmonic function for the infinite-boundary active exploration
-/

@[expose] public section

open scoped BigOperators

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

/-- The normalized enumeration constant used for the walk killed at a nonpositive perimeter.
On natural numbers the cemetery value is zero. -/
noncomputable def walkPotential (p : ℕ) : ℝ := C p / 12 ^ p

/-- The weight of one orientation of an independent downward or zero increment. -/
noncomputable def orientedJumpWeight (k : ℕ) : ℝ := Z (k + 1) / 12 ^ k

theorem walkPotential_zero : walkPotential 0 = 0 := by
  simp [walkPotential, C]

theorem walkPotential_pos {p : ℕ} (hp : 0 < p) : 0 < walkPotential p :=
  div_pos (K1Weights.C_pos hp) (by positivity)

private theorem C_succ_mul_all {p : ℕ} (hp : 1 ≤ p) :
    C (p + 1) * (p : ℝ) = 6 * (2 * p + 1 : ℝ) * C p := by
  by_cases h : p = 1
  · subst p
    have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    rw [K1Weights.C_one, K1Weights.C_two]
    norm_num
    field_simp
    norm_num
  · exact K1Weights.C_succ_mul (by omega)

/-- The harmonic function has consecutive ratio `(2p + 1) / (2p)` for every
positive perimeter, including the monogon. -/
theorem walkPotential_succ {p : ℕ} (hp : 1 ≤ p) :
    walkPotential (p + 1) = ((2 * p + 1 : ℝ) / (2 * p)) * walkPotential p := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h12 (n : ℕ) : (12 : ℝ) ^ n ≠ 0 := by positivity
  have h := C_succ_mul_all hp
  unfold walkPotential
  rw [pow_succ]
  field_simp
  linarith

/-- The active-length comparison can be passed through the killed-walk potential. -/
theorem walkPotential_monotone : Monotone walkPotential := by
  apply monotone_nat_of_le_succ
  intro p
  cases p with
  | zero => rw [walkPotential_zero]; exact (walkPotential_pos (by decide)).le
  | succ p =>
    rw [walkPotential_succ (by omega : 1 ≤ p + 1)]
    have hp : (0 : ℝ) < (↑(p + 1) : ℝ) := by positivity
    have hr : 1 ≤ (2 * ((p + 1 : ℕ) : ℝ) + 1) / (2 * ((p + 1 : ℕ) : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    exact le_mul_of_one_le_left (walkPotential_pos (by omega)).le hr

/-- Dividing the enumeration constant by its exponential factor equals the product
of the normalized partition function and the cubic cycle weight. -/
theorem walkPotential_eq_mul {m : ℕ} (hm : 0 < m) :
    walkPotential m = perimeterWeight m * cycleWeight m := by
  have hz := (Proposition3Finite.Z_pos hm).ne'
  unfold walkPotential perimeterWeight cycleWeight
  field_simp

private theorem grow_potential {p : ℕ} (hp : 0 < p) :
    perimeterWeight p * (bNew p * cycleWeight (p + 1)) =
      (1 / Real.sqrt 3) * walkPotential (p + 1) := by
  rw [grow_weight_ratio hp, walkPotential_eq_mul (by omega)]
  have hw := (perimeterWeight_pos hp).ne'
  field_simp

private theorem split_potential {p k : ℕ} (hk : k < p) :
    perimeterWeight p * (bSplit p k * cycleWeight (p - k)) =
      orientedJumpWeight k * walkPotential (p - k) := by
  rw [split_weight_ratio hk, walkPotential_eq_mul (by omega)]
  have hw := (perimeterWeight_pos (Nat.zero_lt_of_lt hk)).ne'
  unfold orientedJumpWeight
  field_simp

/-- Exact harmonicity for the independent walk killed at zero, with both orientations of
zero and negative increments counted. The omitted jumps land at nonpositive perimeter. -/
theorem walkPotential_harmonic {p : ℕ} (hp : 1 ≤ p) :
    (1 / Real.sqrt 3) * walkPotential (p + 1) +
      2 * ∑ k ∈ Finset.range p, orientedJumpWeight k * walkPotential (p - k) =
        walkPotential p := by
  have h := congrArg (perimeterWeight p * ·)
    (K1Weights.cycleWeight_mean partitionFunction hp)
  rw [mul_add, Finset.mul_sum, grow_potential hp, ← walkPotential_eq_mul hp] at h
  have hreflect :
      (∑ k ∈ Finset.range p, perimeterWeight p * (bSplit p k * cycleWeight (k + 1))) =
        ∑ k ∈ Finset.range p, perimeterWeight p * (bSplit p k * cycleWeight (p - k)) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro k hk
    have hkp := Finset.mem_range.mp hk
    rw [split_opposite_weight hkp, show p - 1 - k + 1 = p - k by omega]
  have hsum :
      (∑ k ∈ Finset.range p,
        perimeterWeight p * (bSplit p k * (cycleWeight (k + 1) + cycleWeight (p - k)))) =
        2 * ∑ k ∈ Finset.range p, orientedJumpWeight k * walkPotential (p - k) := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [hreflect, ← two_mul]
    congr 1
    exact Finset.sum_congr rfl fun _ hk => split_potential (Finset.mem_range.mp hk)
  rwa [hsum] at h

/-- Truncating the negative jumps at any cutoff at least the active length retains
the harmonic lower bound. On a central step the additional contributions from jumps
of size at least the active length are available in full. -/
theorem walkPotential_drift_truncated {a m : ℕ} (ha : 1 ≤ a) (hm : a ≤ m)
    (left right : ℕ → ℕ)
    (hl : ∀ k < a, a - k ≤ left k) (hr : ∀ k < a, a - k ≤ right k) :
    walkPotential a + (∑ k ∈ Finset.Ico a m,
        orientedJumpWeight k * (walkPotential (left k) + walkPotential (right k))) ≤
      (1 / Real.sqrt 3) * walkPotential (a + 1) +
        ∑ k ∈ Finset.range m,
          orientedJumpWeight k * (walkPotential (left k) + walkPotential (right k)) := by
  rw [← Finset.sum_range_add_sum_Ico _ hm, ← add_assoc, ← walkPotential_harmonic ha]
  apply add_le_add_left
  apply add_le_add_right
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  have hka := Finset.mem_range.mp hk
  have hq : 0 ≤ orientedJumpWeight k :=
    div_nonneg (Proposition3Finite.Z_pos (by omega)).le (by positivity)
  have he := add_le_add (walkPotential_monotone (hl k hka)) (walkPotential_monotone (hr k hka))
  rw [← two_mul] at he
  calc
    _ = orientedJumpWeight k * (2 * walkPotential (a - k)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he hq

end LemmaF
end PlanarMapsGrowthFragmentations
