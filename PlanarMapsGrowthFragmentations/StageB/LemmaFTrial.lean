/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Algebra.Order.Floor.Semiring
public import PlanarMapsGrowthFragmentations.StageB.LemmaF

/-!
# Deterministic estimates and likelihood factors for a finite-cycle trial
-/

@[expose] public section

open scoped BigOperators

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

/-- The partition function with its exponential growth removed. -/
noncomputable def perimeterWeight (p : ℕ) : ℝ := Z p / 12 ^ p

theorem perimeterWeight_pos {p : ℕ} (hp : 0 < p) : 0 < perimeterWeight p :=
  div_pos (Proposition3Finite.Z_pos hp) (by positivity)

/-- The finite creation weight is the independent creation weight times the ratio of
normalized partition functions. -/
theorem grow_weight_ratio {p : ℕ} (hp : 0 < p) :
    bNew p = (1 / Real.sqrt 3) * (perimeterWeight (p + 1) / perimeterWeight p) := by
  have hz := (Proposition3Finite.Z_pos hp).ne'
  have h12 (n : ℕ) : (12 : ℝ) ^ n ≠ 0 := by positivity
  have h3 : Real.sqrt (3 : ℝ) ≠ 0 := by positivity
  unfold bNew criticalWeight perimeterWeight
  rw [pow_succ]
  field_simp

/-- The finite split weight for the orientation swallowing the first child, divided by
the normalized partition-function ratio, is the independent weight of that orientation. -/
theorem split_weight_ratio {p k : ℕ} (hk : k < p) :
    bSplit p k = (Z (k + 1) / 12 ^ k) *
      (perimeterWeight (p - k) / perimeterWeight p) := by
  have hz := (Proposition3Finite.Z_pos (Nat.zero_lt_of_lt hk)).ne'
  have h12 (n : ℕ) : (12 : ℝ) ^ n ≠ 0 := by positivity
  unfold bSplit perimeterWeight
  have hp : (12 : ℝ) ^ p = 12 ^ k * 12 ^ (p - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk.le]
  rw [hp]
  field_simp

/-- The opposite orientation has the same weight when the swallowed child has the same
perimeter. This uses the ordered split parameter of the peeling API. -/
theorem split_opposite_weight {p k : ℕ} (hk : k < p) :
    bSplit p (p - 1 - k) = bSplit p k := by
  unfold bSplit
  have hleft : p - 1 - k + 1 = p - k := by omega
  have hright : p - (p - 1 - k) = k + 1 := by omega
  rw [hleft, hright, mul_comm]

/-- Multiplying valid stepwise likelihood ratios leaves only the ratio at the two endpoints.
The factorization can be used on events of oriented increments regardless of how the
active interval is represented on the finite contour. -/
theorem path_weight_ratio {m : ℕ} (p : ℕ → ℕ) (b q : ℕ → ℝ)
    (hp : ∀ j ≤ m, 0 < p j)
    (hstep : ∀ j < m, b j = q j * (perimeterWeight (p (j + 1)) / perimeterWeight (p j))) :
    (∏ j ∈ Finset.range m, b j) =
      (∏ j ∈ Finset.range m, q j) * (perimeterWeight (p m) / perimeterWeight (p 0)) := by
  induction m with
  | zero => simp [(perimeterWeight_pos (hp 0 le_rfl)).ne']
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ,
      ih (fun j hj => hp j (by omega)) (fun j hj => hstep j (by omega)), hstep m (by omega)]
    have h₀ := (perimeterWeight_pos (hp 0 (by omega))).ne'
    have hm := (perimeterWeight_pos (hp m (by omega))).ne'
    field_simp
  
/-- At every time the active length dominates its initial value plus the continuing
perimeter displacement when losses of active vertices are bounded by losses of perimeter.
This comparison also permits the active length to reach the full perimeter. -/
theorem active_length_comparison (A L : ℕ → ℕ) {m : ℕ}
    (hstep : ∀ j < m, A j + L (j + 1) ≤ A (j + 1) + L j) :
    A 0 + L m ≤ A m + L 0 := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    have h := ih (fun j hj => hstep j (by omega))
    have hj := hstep m (by omega)
    omega

/-- The rounded-up duration for phase 2 allows a jump even at scale one. -/
theorem phaseTwo_steps {a : ℝ} (ha : 0 < a) {s : ℕ} (hs : 1 ≤ s) :
    0 < ⌈a * (s : ℝ) ^ 3⌉₊ ∧ (⌈a * (s : ℝ) ^ 3⌉₊ : ℝ) ≤ (a + 1) * (s : ℝ) ^ 3 := by
  have hs' : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hpow : (1 : ℝ) ≤ (s : ℝ) ^ 3 := one_le_pow₀ hs'
  have hpos : 0 < a * (s : ℝ) ^ 3 := by positivity
  refine ⟨Nat.ceil_pos.mpr hpos, (Nat.ceil_lt_add_one hpos.le).le.trans ?_⟩
  rw [add_mul, one_mul]
  exact add_le_add_right hpow _

/-- Starting with no high labels, the number of high vertices is bounded by the number
of steps if each step introduces at most one high label. At layer completion this bounds
the active length by the duration of the layer. -/
theorem high_count_le_steps (high : ℕ → ℕ) {m : ℕ} (h₀ : high 0 = 0)
    (hstep : ∀ j < m, high (j + 1) ≤ high j + 1) : high m ≤ m := by
  induction m with
  | zero => simp [h₀]
  | succ m ih =>
    have h := ih (fun j hj => hstep j (by omega))
    exact (hstep m (by omega)).trans (Nat.add_le_add_right h 1)

/-- If every completed layer has duration at least `a`, their number times `a`
is bounded by the total time. The incomplete last layer is excluded. -/
theorem completed_layers_mul_le_steps (clock : ℕ → ℕ) {m a : ℕ}
    (hstep : ∀ j < m, clock j + a ≤ clock (j + 1)) :
    clock 0 + m * a ≤ clock m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := ih (fun j hj => hstep j (by omega))
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact (Nat.add_le_add_right h a).trans (hstep m (by omega))

/-- The larger child of a split has at least half the old perimeter, so the first crossing of a
lower perimeter barrier leaves a reservoir of at least half the barrier. -/
theorem largest_child_at_least_half {p k barrier : ℕ} (hk : k < p) (hb : barrier ≤ p) :
    barrier ≤ 2 * max (k + 1) (p - k) := by
  have h₁ := le_max_left (k + 1) (p - k)
  have h₂ := le_max_right (k + 1) (p - k)
  omega

end LemmaF
end PlanarMapsGrowthFragmentations
