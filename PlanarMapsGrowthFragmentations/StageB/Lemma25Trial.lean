/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.Lemma25WalkBarriers
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Finite-horizon stopped trials

The success probability is formed by iterating the continuation weights.
A nonnegative subsolution gives a uniform lower bound once the remaining
continuation mass is small.
-/

@[expose] public section

open Filter
open scoped BigOperators Classical Real Topology

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

/-- An exploration trial ends either on a terminal perimeter or on a selected jump. -/
structure WalkTrial where
  live : ℕ → Prop
  cutoff : ℕ → ℕ
  terminal : ℕ → ℝ
  jumpSuccess : ℕ → ℝ

namespace WalkTrial

variable (R : WalkTrial)

/-- The weighted continuation sum for the truncated walk on natural perimeters. -/
noncomputable def continuation (q : ℕ → ℝ) (z : ℕ) : ℝ :=
  (1 / √3) * q (z + 1) + 2 * ∑ k ∈ Finset.range (R.cutoff z), spineDown k * q (z - k)

/-- Total success weight with the given number of steps available. -/
noncomputable def success (R : WalkTrial) : ℕ → ℕ → ℝ
  | 0 => fun z => if R.live z then 0 else R.terminal z
  | n + 1 => fun z =>
    if R.live z then R.jumpSuccess z + R.continuation (success R n) z else R.terminal z

theorem continuation_mono {f g : ℕ → ℝ} (h : ∀ z, f z ≤ g z) (z : ℕ) :
    R.continuation f z ≤ R.continuation g z := by
  unfold continuation
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (h _) (by positivity)
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (h _) (spineDown_nonneg k))

theorem continuation_add_const (g : ℕ → ℝ) (e : ℝ) (z : ℕ) :
    R.continuation (fun y => g y + e) z =
      R.continuation g z + R.continuation (fun _ => 1) z * e := by
  simp only [continuation, mul_add, Finset.sum_add_distrib, mul_one]
  rw [← Finset.sum_mul]
  ring

theorem continuation_scale (g : ℕ → ℝ) (e : ℝ) (z : ℕ) :
    R.continuation (fun y => g y * e) z = R.continuation g z * e := by
  simp only [continuation, add_mul, Finset.sum_mul, mul_assoc]

theorem continuation_const {z : ℕ} (ht : 1 ≤ R.cutoff z) :
    R.continuation (fun _ => 1) z = 1 - walkTail (R.cutoff z) := by
  simpa only [continuation, mul_one] using walkTail_mass ht

/-- Comparison with a subsolution, with an explicit finite-horizon error. -/
theorem subsolution_bound (V : ℕ → ℝ) {θ : ℝ} (hθ₀ : 0 ≤ θ)
    (hθ : ∀ z, R.live z → R.continuation (fun _ => 1) z ≤ θ)
    (hV : ∀ z, V z ≤ 1) (hout : ∀ z, ¬ R.live z → V z ≤ R.terminal z)
    (hin : ∀ z, R.live z → V z ≤ R.jumpSuccess z + R.continuation V z)
    (n z : ℕ) : V z ≤ R.success n z + θ ^ n := by
  induction n generalizing z with
  | zero =>
    by_cases hz : R.live z
    · simpa [success, hz] using hV z
    · simpa [success, hz] using (hout z hz).trans (le_add_of_nonneg_right zero_le_one)
  | succ n ih =>
    by_cases hz : R.live z
    · simp only [success, ite_eq_left hz]
      have h := (R.continuation_mono ih z)
      rw [R.continuation_add_const] at h
      have hh := mul_le_mul_of_nonneg_right (hθ z hz) (pow_nonneg hθ₀ n)
      rw [pow_succ]
      nlinarith [hin z hz]
    · simp only [success, ite_eq_right hz]
      exact (hout z hz).trans (le_add_of_nonneg_right (pow_nonneg hθ₀ _))

/-- A fixed fraction of a positive subsolution is reached at a sufficiently long
finite horizon, uniformly over starting points where the subsolution is bounded below. -/
theorem exists_horizon (V : ℕ → ℝ) {θ ε : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (hε : 0 < ε)
    (hθ : ∀ z, R.live z → R.continuation (fun _ => 1) z ≤ θ)
    (hV : ∀ z, V z ≤ 1) (hout : ∀ z, ¬ R.live z → V z ≤ R.terminal z)
    (hin : ∀ z, R.live z → V z ≤ R.jumpSuccess z + R.continuation V z) :
    ∃ n : ℕ, ∀ z, 2 * ε ≤ V z → ε ≤ R.success n z := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀ hθ₁
  obtain ⟨n, hn⟩ := ((tendsto_order.mp ht).2 ε hε).exists
  refine ⟨n, fun z hz => ?_⟩
  have hi := R.subsolution_bound V hθ₀ hθ hV hout hin n z
  linarith

end WalkTrial

/-- The missing mass decreases as the cutoff increases. -/
theorem walkTail_antitone_of_pos {u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) :
    walkTail v ≤ walkTail u := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono huv)
    (fun k _ _ => spineDown_nonneg k)
  linarith [walkTail_mass hu, walkTail_mass (hu.trans huv)]

theorem walkTail_le_one {p : ℕ} (hp : 1 ≤ p) : walkTail p ≤ 1 := by
  have h : 0 ≤ ∑ k ∈ Finset.range p, spineDown k :=
    Finset.sum_nonneg fun k _ => spineDown_nonneg k
  have h' : (0 : ℝ) ≤ 1 / √3 := by positivity
  linarith [walkTail_mass hp]

end Lemma25Node
end PlanarMapsGrowthFragmentations
