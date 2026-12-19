/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.Lemma25Trial

/-!
# Uniform bounds for the truncated walk trials

The first trial stops on hitting the target perimeter. The second stops on a
jump of the required size while in a band about the starting perimeter.
-/

@[expose] public section

open scoped BigOperators Real

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

/-- The upcrossing trial kills steps below its band and large downward jumps. -/
noncomputable def hitTrial (p : ℕ) : WalkTrial where
  live z := (p : ℝ) / 4 < z ∧ z < p
  cutoff z := z / 2
  terminal z := if z = p then 1 else 0
  jumpSuccess _ := 0

/-- The daughter trial uses a fixed cutoff and stops at the first successful large jump. -/
noncomputable def daughterTrial (p : ℕ) : WalkTrial where
  live z := 18 * p < z ∧ z < 46 * p
  cutoff _ := p
  terminal _ := 0
  jumpSuccess _ := 2 * ∑ k ∈ Finset.Ico p (2 * p + 1), spineDown k

private theorem continuation_eq {R : WalkTrial} {z : ℕ} (htz : R.cutoff z ≤ z)
    (g : ℕ → ℝ) (f : ℤ → ℝ) (hg : ∀ y ≤ z + 1, g y = f y) :
    R.continuation g z = walkStep (R.cutoff z) f z := by
  unfold WalkTrial.continuation walkStep
  rw [hg _ le_rfl]
  push_cast
  congr 2
  apply Finset.sum_congr rfl
  intro k hk
  have hkz := (Finset.mem_range.mp hk).le.trans htz
  rw [hg _ (by omega), Int.natCast_sub hkz]

/-- At one finite horizon the independent walk has a uniform chance of hitting the
target, for every starting perimeter between half the target and the target. -/
theorem hitTrial_success {p : ℕ} (hp : 16 ≤ p) :
    ∃ n : ℕ, ∀ b : ℕ, p ≤ 2 * b → b ≤ p → (1 / 8 : ℝ) ≤ (hitTrial p).success n b := by
  let R := hitTrial p
  let a := (p : ℝ) / 4
  let g (z : ℤ) := max 0 ((z : ℝ) - a)
  let V (z : ℕ) := if z ≤ p then g z / p else 0
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hθ₀ := sub_nonneg.mpr (walkTail_le_one (by omega : 1 ≤ p))
  have hθ₁ := sub_lt_self 1 (walkTail_pos p)
  have hV (z : ℕ) : V z ≤ 1 := by
    by_cases hz : z ≤ p
    · have hzp : (z : ℝ) ≤ p := by exact_mod_cast hz
      simp only [V, ite_eq_left hz]
      apply (div_le_one hp').mpr
      exact max_le hp'.le (by dsimp [a]; push_cast; linarith)
    · simp [V, hz]
  have hrow (z : ℕ) (hz : R.live z) : R.continuation (fun _ => 1) z ≤
      1 - walkTail p := by
    change a < (z : ℝ) ∧ z < p at hz
    have hz4 : 4 ≤ z := by
      have hp16 : (16 : ℝ) ≤ p := by exact_mod_cast hp
      have hz4' : (4 : ℝ) ≤ z := by dsimp [a] at hz; linarith [hz.1]
      exact_mod_cast hz4'
    have htz : 1 ≤ z / 2 := by omega
    rw [R.continuation_const (z := z) htz]
    exact sub_le_sub_left (walkTail_antitone_of_pos htz (by omega : z / 2 ≤ p)) _
  have hout (z : ℕ) (hz : ¬R.live z) : V z ≤ R.terminal z := by
    change ¬(a < (z : ℝ) ∧ z < p) at hz
    change V z ≤ if z = p then 1 else 0
    by_cases h : z = p
    · simp only [h, ↓reduceIte]
      exact hV p
    · simp only [ite_eq_right h]
      by_cases hzp : z ≤ p
      · have hz' : (z : ℝ) ≤ a := le_of_not_gt (fun hza => hz ⟨hza, by omega⟩)
        simp only [V, ite_eq_left hzp, g, Int.cast_natCast, max_eq_left (sub_nonpos.mpr hz'),
          zero_div, le_rfl]
      · simp [V, hzp]
  have hin (z : ℕ) (hz : R.live z) :
      V z ≤ R.jumpSuccess z + R.continuation V z := by
    change a < (z : ℝ) ∧ z < p at hz
    have hz4 : 4 ≤ z := by
      have hp16 : (16 : ℝ) ≤ p := by exact_mod_cast hp
      have hz4' : (4 : ℝ) ≤ z := by dsimp [a] at hz; linarith [hz.1]
      exact_mod_cast hz4'
    have heq : R.continuation V z = R.continuation (fun y => g y * (p : ℝ)⁻¹) z := by
      unfold WalkTrial.continuation
      have hh (y : ℕ) (hy : y ≤ z + 1) : V y = g y * (p : ℝ)⁻¹ := by
        simp [V, show y ≤ p by omega, div_eq_mul_inv]
      rw [hh _ le_rfl]
      congr 2
      exact Finset.sum_congr rfl (fun k _ => by rw [hh _ (by omega)])
    rw [heq, R.continuation_scale, continuation_eq (R := R) (by change z / 2 ≤ z; omega)
      (fun y => g y) g (fun _ _ => rfl)]
    change V z ≤ 0 + _
    rw [zero_add, show V z = g z * (p : ℝ)⁻¹ by simp [V, hz.2.le, div_eq_mul_inv]]
    exact mul_le_mul_of_nonneg_right (walk_linear_barrier hz4 a (by dsimp [a]; positivity)
      hz.1.le) (by positivity)
  obtain ⟨n, hn⟩ := R.exists_horizon V hθ₀ hθ₁ (by norm_num : (0 : ℝ) < 1 / 8)
    hrow hV hout hin
  refine ⟨n, fun b hb₁ hb₂ => hn b ?_⟩
  have hbp : (p : ℝ) ≤ 2 * b := by exact_mod_cast hb₁
  simp only [V, ite_eq_left hb₂]
  apply (le_div_iff₀ hp').mpr
  change _ ≤ max 0 ((b : ℝ) - a)
  exact le_trans (by dsimp [a]; linarith) (le_max_right _ _)

/-- The trial from 32p has a uniform chance to produce a daughter with size between
p+1 and 2p+1 while inside the live band. -/
theorem daughterTrial_success {p : ℕ} (hp : 1 ≤ p) :
    ∃ n : ℕ, (1 / 8 : ℝ) ≤ (daughterTrial p).success n (32 * p) := by
  let R := daughterTrial p
  let A := (14 * (p : ℝ)) ^ 2
  let s := (4 * A)⁻¹
  let V (z : ℕ) := daughterBarrier p z * s
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hA : 0 < A := by dsimp [A]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have hnorm : A * s = 1 / 4 := by dsimp [s]; field_simp
  have hV (z : ℕ) : V z ≤ 1 := by
    have h : daughterBarrier p z ≤ A := max_le hA.le (by
      push_cast
      apply sub_le_self
      positivity)
    exact (mul_le_mul_of_nonneg_right h hs.le).trans (hnorm ▸ (by norm_num))
  have hout (z : ℕ) (hz : ¬R.live z) : V z ≤ R.terminal z := by
    change ¬(18 * p < z ∧ z < 46 * p) at hz
    have hzero : (14 * (p : ℝ)) ^ 2 - ((z : ℝ) - 32 * (p : ℝ)) ^ 2 ≤ 0 := by
      by_cases hl : z ≤ 18 * p
      · have h : (z : ℝ) ≤ 18 * p := by exact_mod_cast hl
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 46 * (p : ℝ) - z by linarith)]
      · have h : 46 * (p : ℝ) ≤ z := by
          exact_mod_cast (show 46 * p ≤ z by omega)
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (z : ℝ) - 18 * p by linarith)]
    change max 0 _ * s ≤ 0
    simp only [Int.cast_natCast, max_eq_left hzero, zero_mul, le_rfl]
  have hin (z : ℕ) (hz : R.live z) :
      V z ≤ R.jumpSuccess z + R.continuation V z := by
    change 18 * p < z ∧ z < 46 * p at hz
    change daughterBarrier p z * s ≤ R.jumpSuccess z + R.continuation
      (fun y => daughterBarrier p y * s) z
    rw [R.continuation_scale, continuation_eq (R := R) (by change p ≤ z; omega)
      (fun y => daughterBarrier p y) (daughterBarrier p) (fun _ _ => rfl)]
    have hb := walk_daughter_barrier hp hz.1.le hz.2.le
    have hh := mul_le_mul_of_nonneg_right hb hs.le
    change _ ≤ (2 * ∑ k ∈ Finset.Ico p (2 * p + 1), spineDown k) + _
    have hs' : 4 * (14 * (p : ℝ)) ^ 2 * s = 1 := by
      dsimp [s, A]
      field_simp
    rw [add_mul] at hh
    rwa [mul_right_comm _ _ s, hs', one_mul, add_comm] at hh
  obtain ⟨n, hn⟩ := R.exists_horizon V (sub_nonneg.mpr (walkTail_le_one hp))
    (sub_lt_self 1 (walkTail_pos p)) (by norm_num : (0 : ℝ) < 1 / 8)
    (fun z _ => (R.continuation_const (z := z) hp).le) hV hout hin
  refine ⟨n, hn _ ?_⟩
  have hpeak : daughterBarrier p (↑(32 * p) : ℤ) = A := by
    unfold daughterBarrier
    push_cast
    rw [sub_self, zero_pow (by decide), sub_zero, max_eq_right hA.le]
  change _ ≤ daughterBarrier p (↑(32 * p) : ℤ) * s
  rw [hpeak, hnorm]
  norm_num

end Lemma25Node
end PlanarMapsGrowthFragmentations
