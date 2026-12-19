/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Arithmetic of interpolated heights

An increment depends on the number of high vertices before and after the peel, both counted
relative to the old layer.
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations
namespace Lemma13Geometry

/-- The change of interpolated height when a high vertex is added. -/
noncomputable def growIncrement (m j : ℕ) : ℝ :=
  (1 - (j : ℝ) / m) / ((m : ℝ) + 1)

/-- The change of interpolated height in a split with ordered child perimeters `k+1,m-k`,
following the first child when the lengths agree. -/
noncomputable def splitIncrement (m j k : ℕ) : ℝ :=
  if m - k ≤ k + 1 then
    (min j (k + 1) : ℝ) / ((k : ℝ) + 1) - (j : ℝ) / m
  else
    ((j - k : ℕ) : ℝ) / ((m - k : ℕ) : ℝ) - (j : ℝ) / m

/-- A creation adds a high vertex to the current height word. -/
theorem growIncrement_eq {m j : ℕ} (hm : 0 < m) :
    growIncrement m j = ((j : ℝ) + 1) / ((m : ℝ) + 1) - (j : ℝ) / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  unfold growIncrement
  field_simp
  ring

/-- Retaining `n` vertices with `a` high vertices and omitting `k` vertices with `b` high
vertices changes the mean by at most the proportion of omitted vertices. -/
theorem abs_fraction_sub_le {n k a b : ℕ} (hn : 0 < n) (ha : a ≤ n) (hb : b ≤ k) :
    |(a : ℝ) / n - ((a : ℝ) + b) / ((n : ℝ) + k)| ≤ (k : ℝ) / ((n : ℝ) + k) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha' : (a : ℝ) ≤ n := by exact_mod_cast ha
  have hb' : (b : ℝ) ≤ k := by exact_mod_cast hb
  have hx : (0 : ℝ) < (n : ℝ) + k := by positivity
  have he : (a : ℝ) / n - ((a : ℝ) + b) / ((n : ℝ) + k) =
      (((a : ℝ) * k - n * b) / n) / ((n : ℝ) + k) := by
    field_simp
    ring
  rw [he, abs_le]
  constructor
  · rw [← neg_div, div_le_div_iff_of_pos_right hx, le_div_iff₀ hn']
    have h₁ := mul_le_mul_of_nonneg_right hb' hn'.le
    have h₂ : 0 ≤ (a : ℝ) * k := by positivity
    linarith
  · rw [div_le_div_iff_of_pos_right hx, div_le_iff₀ hn']
    have h₁ := mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    have h₂ : 0 ≤ (b : ℝ) * n := by positivity
    linarith

/-- A split changes the mean by at most the fraction of vertices omitted by the larger child. -/
theorem abs_splitIncrement_le {m j k : ℕ} (hk : k < m) (hj : j ≤ m) :
    |splitIncrement m j k| ≤ ((min k (m - k - 1) : ℕ) : ℝ) / m := by
  unfold splitIncrement
  split
  · rename_i hfirst
    have hm : k + 1 + (m - k - 1) = m := by omega
    have ha : min j (k + 1) ≤ k + 1 := min_le_right ..
    have hb : j - min j (k + 1) ≤ m - k - 1 := by omega
    have hab : min j (k + 1) + (j - min j (k + 1)) = j := by omega
    have hs := abs_fraction_sub_le (Nat.succ_pos k) ha hb
    norm_cast at hs
    rw [hm, hab] at hs
    simpa [min_eq_right (by omega : m - k - 1 ≤ k)] using hs
  · rename_i hsecond
    have hm : m - k + k = m := by omega
    have ha : j - k ≤ m - k := by omega
    have hb : min j k ≤ k := min_le_right ..
    have hab : (j - k) + min j k = j := by omega
    have hs := abs_fraction_sub_le (show 0 < m - k by omega) ha hb
    norm_cast at hs
    rw [hm, hab] at hs
    simpa [min_eq_left (by omega : k ≤ m - k - 1)] using hs

end Lemma13Geometry
end PlanarMapsGrowthFragmentations
