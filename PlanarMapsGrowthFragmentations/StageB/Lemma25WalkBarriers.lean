/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.Lemma25WalkMoments

/-!
# Barriers for the two locally largest walk trials

A linear test controls upward passage. A quadratic test controls the chance of
a jump that produces a daughter of the required size.
-/

@[expose] public section

open scoped BigOperators Real

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

/-- The transition sum retaining creation and jumps of size strictly below the cutoff. -/
noncomputable def walkStep (t : ℕ) (g : ℤ → ℝ) (z : ℤ) : ℝ :=
  (1 / √3) * g (z + 1) + 2 * ∑ k ∈ Finset.range t, spineDown k * g (z - k)

theorem walkStep_mono {f g : ℤ → ℝ} (h : ∀ z, f z ≤ g z) (t : ℕ) (z : ℤ) :
    walkStep t f z ≤ walkStep t g z := by
  unfold walkStep
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (h _) (by positivity)
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (h _) (spineDown_nonneg k))

private theorem walkStep_quad {t : ℕ} (ht : 1 ≤ t) (z : ℤ) (a b c : ℝ) :
    walkStep t (fun y => a + b * (y : ℝ) + c * (y : ℝ) ^ 2) z =
      (1 - walkTail t) * (a + b * (z : ℝ) + c * (z : ℝ) ^ 2) +
        ((3 * t - 1 : ℝ) * walkTail t) * (b + 2 * c * (z : ℝ)) +
        ((3 * (t : ℝ) ^ 2 - 1) * walkTail t) * c := by
  let A := a + b * (z : ℝ) + c * (z : ℝ) ^ 2
  let B := b + 2 * c * (z : ℝ)
  have he (j : ℤ) : a + b * ((z + j : ℤ) : ℝ) + c * ((z + j : ℤ) : ℝ) ^ 2 =
      A + B * (j : ℝ) + c * (j : ℝ) ^ 2 := by
    dsimp [A, B]
    push_cast
    ring
  simp only [walkStep]
  rw [he 1]
  simp only [Int.cast_one, mul_one, one_pow]
  have hs : (∑ k ∈ Finset.range t, spineDown k *
      (a + b * ((z - (k : ℤ) : ℤ) : ℝ) + c * ((z - (k : ℤ) : ℤ) : ℝ) ^ 2)) =
        (∑ k ∈ Finset.range t, spineDown k) * A -
          (∑ k ∈ Finset.range t, (k : ℝ) * spineDown k) * B +
          (∑ k ∈ Finset.range t, (k : ℝ) ^ 2 * spineDown k) * c := by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [sub_eq_add_neg, he]
    push_cast
    ring
  rw [hs]
  change _ = (1 - walkTail t) * A + _ * B + _ * c
  rw [← walkTail_mass ht, ← walk_truncated_first ht, ← walk_truncated_second ht]
  ring

/-- The positive part of the linear test has nonnegative drift for the walk whose
cutoff is half the current perimeter. -/
theorem walk_linear_barrier {z : ℕ} (hz : 4 ≤ z) (a : ℝ)
    (ha : 0 ≤ a) (haz : a ≤ z) :
    max 0 ((z : ℝ) - a) ≤
      walkStep (z / 2) (fun y => max 0 ((y : ℝ) - a)) z := by
  let t := z / 2
  have ht : 1 ≤ t := by dsimp [t]; omega
  have he : (z : ℝ) ≤ 3 * t - 1 := by
    have hz' : z + 1 ≤ 3 * t := by dsimp [t]; omega
    have h : (z : ℝ) + 1 ≤ 3 * t := by exact_mod_cast hz'
    linarith
  have hlin := walkStep_quad ht (z : ℤ) (-a) 1 0
  simp only [Int.cast_natCast, one_mul, zero_mul, add_zero, mul_zero] at hlin
  rw [max_eq_right (sub_nonneg.mpr haz)]
  calc
    _ ≤ walkStep t (fun y => -a + (y : ℝ)) z := by
      rw [hlin]
      have h := mul_nonneg (show 0 ≤ (3 * t - 1 : ℝ) - ((z : ℝ) - a) by linarith)
        (walkTail_pos t).le
      linarith
    _ ≤ _ := walkStep_mono (fun y => by
      rw [add_comm, ← sub_eq_add_neg]
      exact le_max_right _ _) _ _

/-- The test is supported in the band between 18p and 46p, with peak at 32p. -/
noncomputable def daughterBarrier (p : ℕ) (y : ℤ) : ℝ :=
  max 0 ((14 * (p : ℝ)) ^ 2 - ((y : ℝ) - 32 * (p : ℝ)) ^ 2)

/-- The quadratic test loses at most twice its maximal value times the discarded
probability. The mass of steps producing the prescribed daughter pays for this loss. -/
theorem walk_daughter_barrier {p z : ℕ} (hp : 1 ≤ p) (hz₀ : 18 * p ≤ z) (hz₁ : z ≤ 46 * p) :
    daughterBarrier p z ≤ walkStep p (daughterBarrier p) z +
      4 * (14 * (p : ℝ)) ^ 2 * (2 * ∑ k ∈ Finset.Ico p (2 * p + 1), spineDown k) := by
  let A := (14 * (p : ℝ)) ^ 2
  let m := 32 * (p : ℝ)
  let f (y : ℤ) := A - ((y : ℝ) - m) ^ 2
  have hz₀' : 18 * (p : ℝ) ≤ z := by exact_mod_cast hz₀
  have hz₁' : (z : ℝ) ≤ 46 * (p : ℝ) := by exact_mod_cast hz₁
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hfm : 0 ≤ f z := by
    dsimp [f, A, m]
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hz₀') (sub_nonneg.mpr hz₁')]
  have he : walkStep p f z =
      (1 - walkTail p) * f z -
        2 * ((z : ℝ) - m) * ((3 * p - 1 : ℝ) * walkTail p) -
        (3 * (p : ℝ) ^ 2 - 1) * walkTail p := by
    have h := walkStep_quad hp (z : ℤ) (A - m ^ 2) (2 * m) (-1)
    have hf : f = fun y : ℤ => A - m ^ 2 + 2 * m * (y : ℝ) + (-1) * (y : ℝ) ^ 2 := by
      funext y
      dsimp [f]
      ring
    rw [hf]
    push_cast at h ⊢
    rw [h]
    ring
  change max 0 (f z) ≤ _
  rw [max_eq_right hfm]
  have hbound : f z + 2 * ((z : ℝ) - m) * (3 * p - 1) +
      (3 * (p : ℝ) ^ 2 - 1) ≤ 2 * A := by
    dsimp [f, A, m]
    push_cast
    nlinarith [sq_nonneg ((z : ℝ) - 32 * p),
      mul_nonneg (show 0 ≤ 3 * (p : ℝ) - 1 by linarith) (sub_nonneg.mpr hz₁')]
  calc
    _ ≤ walkStep p f z + 2 * A * walkTail p := by
      rw [he]
      nlinarith [mul_nonneg (sub_nonneg.mpr hbound) (walkTail_pos p).le]
    _ ≤ walkStep p (daughterBarrier p) z + 2 * A * walkTail p :=
      add_le_add_left (walkStep_mono (fun y => le_max_right _ _) _ _) _
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (walk_daughter_band_mass hp)
        (show 0 ≤ 4 * A by dsimp [A]; positivity)
      linarith

end Lemma25Node
end PlanarMapsGrowthFragmentations
