/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaE2Increments

/-!
# Ordinary peeling moments below the small-hole cutoff
-/

@[expose] public section

open scoped Real
open Finset

namespace PlanarMapsGrowthFragmentations
namespace StageB
namespace LemmaE2

open K1Weights HeightTail

theorem stepMean_mono_possible {z : ℕ} (hz : 1 ≤ z) {F G : List ℕ → ℝ}
    (h : ∀ l, Possible z l → F l ≤ G l) : stepMean z F ≤ stepMean z G := by
  unfold stepMean
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact mul_le_mul_of_nonneg_left (h _ (Or.inl rfl)) (bNew_nonneg partitionFunction hz)
  · apply sum_le_sum
    intro k hk
    have hk' := mem_range.mp hk
    exact mul_le_mul_of_nonneg_left (h _ (Or.inr (Or.inl ⟨k, hk', rfl⟩)))
      (bSplit_nonneg partitionFunction hz hk')
  · split_ifs with h₂
    · exact mul_le_mul_of_nonneg_left (h _ (Or.inr (Or.inr ⟨h₂, rfl⟩)))
        (bClose_pos partitionFunction).le
    · simp

theorem stepMean_add (z : ℕ) (F G : List ℕ → ℝ) :
    stepMean z (fun l => F l + G l) = stepMean z F + stepMean z G := by
  simp only [stepMean, mul_add, sum_add_distrib]
  ring

theorem stepMean_smul (z : ℕ) (c : ℝ) (F : List ℕ → ℝ) :
    stepMean z (fun l => c * F l) = c * stepMean z F := by
  have h : ∑ k ∈ range z, bSplit z k * (c * F [k + 1, z - k]) =
      c * ∑ k ∈ range z, bSplit z k * F [k + 1, z - k] := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [stepMean, h]
  ring

theorem stepMean_const {z : ℕ} (hz : 1 ≤ z) (c : ℝ) : stepMean z (fun _ => c) = c := by
  simp only [stepMean, ← sum_mul, ← add_mul, peeling_probabilities partitionFunction hz, one_mul]

theorem stepMean_sub (z : ℕ) (F G : List ℕ → ℝ) :
    stepMean z (fun l => F l - G l) = stepMean z F - stepMean z G := by
  rw [show (fun l => F l - G l) = (fun l => F l + -1 * G l) by funext l; ring,
    stepMean_add, stepMean_smul]
  ring

private lemma sum_inverse_sqrt (n : ℕ) :
    (∑ k ∈ range n, ((k + 1 : ℕ) : ℝ) ^ (-(1 / 2) : ℝ)) ≤ 2 * √(n : ℝ) := by
  calc
    _ ≤ ∑ k ∈ range n, (2 * √((k + 1 : ℕ) : ℝ) - 2 * √(k : ℝ)) := by
      apply sum_le_sum
      intro k _
      have hp : (0 : ℝ) < (↑(k + 1) : ℝ) := by positivity
      have hs := Real.sqrt_pos.mpr hp
      rw [Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow, inv_eq_one_div, div_le_iff₀ hs]
      have hmono := Real.sqrt_le_sqrt (show (k : ℝ) ≤ ↑(k + 1) by exact_mod_cast Nat.le_succ k)
      have hs₁ := Real.sq_sqrt hp.le
      have hs₀ := Real.sq_sqrt (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      push_cast at hs₁ ⊢
      nlinarith [sq_nonneg (√((k : ℝ) + 1) - √(k : ℝ))]
    _ = _ := by
      simpa using sum_range_sub (fun k : ℕ => 2 * √(k : ℝ)) n

/-- The expected square of the smaller perimeter is at most a constant times `√z`. -/
theorem smallerChild_sq_mean :
    ∃ B : ℝ, 0 < B ∧ ∀ z : ℕ, 1 ≤ z →
      stepMean z (fun l => (smallerChild l : ℝ) ^ 2) ≤ B * √(z : ℝ) := by
  obtain ⟨B, hB, hsplit⟩ := split_bound partitionFunction
  refine ⟨1 + 4 * B, by positivity, fun z hz => ?_⟩
  let w (a : ℕ) : ℝ := (a : ℝ) ^ (-(1 / 2) : ℝ)
  have he : (∑ k ∈ range z, w (z - k)) = ∑ k ∈ range z, w (k + 1) := by
    rw [← sum_range_reflect (fun k => w (z - k))]
    apply sum_congr rfl
    intro k hk
    congr 1
    have := mem_range.mp hk
    omega
  have hsum : (∑ k ∈ range z,
      bSplit z k * ((min (k + 1) (z - k) : ℕ) : ℝ) ^ 2) ≤ 4 * B * √(z : ℝ) := by
    calc
      _ ≤ ∑ k ∈ range z, B * (w (k + 1) + w (z - k)) := by
        apply sum_le_sum
        intro k hk
        have hk' := mem_range.mp hk
        let d := min (k + 1) (z - k)
        have hd : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by dsimp [d]; omega)
        have hpow : (d : ℝ) ^ (-(5 / 2) : ℝ) * (d : ℝ) ^ (2 : ℕ) = w d := by
          unfold w
          rw [← Real.rpow_natCast, ← Real.rpow_add hd]
          norm_num
        have hw : w d ≤ w (k + 1) + w (z - k) := by
          dsimp [d]
          by_cases h : k + 1 ≤ z - k
          · rw [min_eq_left h]
            exact le_add_of_nonneg_right (by dsimp [w]; positivity)
          · rw [min_eq_right (by omega : z - k ≤ k + 1)]
            exact le_add_of_nonneg_left (by dsimp [w]; positivity)
        calc
          _ ≤ (B * (d : ℝ) ^ (-(5 / 2) : ℝ)) * (d : ℝ) ^ (2 : ℕ) :=
            mul_le_mul_of_nonneg_right (hsplit z hz k hk') (by positivity)
          _ = B * w d := by rw [mul_assoc, hpow]
          _ ≤ _ := mul_le_mul_of_nonneg_left hw hB.le
      _ = 2 * B * (∑ k ∈ range z, w (k + 1)) := by
        rw [← mul_sum, sum_add_distrib, he]
        ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (sum_inverse_sqrt z) (by positivity : 0 ≤ 2 * B)
        nlinarith only [h]
  have hc : bNew z + (if z = 2 then bClose else 0) ≤ 1 := by
    have h := peeling_probabilities partitionFunction hz
    have hs : 0 ≤ ∑ k ∈ range z, bSplit z k :=
      sum_nonneg fun k hk => bSplit_nonneg partitionFunction hz (mem_range.mp hk)
    linarith
  have hs : 1 ≤ √(z : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hz)
  simp only [stepMean, smallerChild, Nat.cast_one, one_pow, mul_one]
  linarith only [hsum, hs, hc]

theorem increment_mean :
    ∃ a : ℝ, 0 < a ∧ ∀ m z : ℕ, 1 ≤ m → 1 ≤ z →
      stepMean z (increment m z) ≤ -a * z / ((m : ℝ) ^ 2 * √(m : ℝ)) := by
  obtain ⟨a, ha, hdrop⟩ := weight_drift partitionFunction
  refine ⟨a, ha, fun m z hm hz => ?_⟩
  have hvol : stepMean z (fun l => (l.map volumeWeight).sum) ≤ volumeWeight z := by
    have h := volumeWeight_mean partitionFunction hz
    have h0 := bNew_nonneg partitionFunction hz
    simp only [stepMean, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, mul_zero] at h ⊢
    linarith
  have hd : stepMean z (fun l => (l.map driftWeight).sum) ≤ driftWeight z - a * z := by
    simpa [stepMean, offspringMean] using hdrop z hz
  have he (l : List ℕ) : (l.map (potential m)).sum =
      ((m : ℝ) ^ 2)⁻¹ * (l.map volumeWeight).sum +
      ((m : ℝ) ^ 2 * √(m : ℝ))⁻¹ * (l.map driftWeight).sum := by
    induction l with
    | nil => simp
    | cons q l ih => simp only [List.map_cons, List.sum_cons, ih, potential]; ring
  unfold increment
  rw [stepMean_sub, stepMean_const hz]
  simp only [he, stepMean_add, stepMean_smul]
  have h1 := mul_le_mul_of_nonneg_left hvol (show 0 ≤ ((m : ℝ) ^ 2)⁻¹ by positivity)
  have h2 := mul_le_mul_of_nonneg_left hd
    (show 0 ≤ ((m : ℝ) ^ 2 * √(m : ℝ))⁻¹ by positivity)
  unfold potential
  simp only [div_eq_mul_inv] at ⊢
  linarith only [h1, h2]

end LemmaE2
end StageB
end PlanarMapsGrowthFragmentations
