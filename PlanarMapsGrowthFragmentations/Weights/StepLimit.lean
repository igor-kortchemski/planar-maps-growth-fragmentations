/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Weights.StepLaw
public import PlanarMapsGrowthFragmentations.Defs.CellSystem

/-!
# Pointwise limit of the peeling probabilities on the rescaled split grid
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations
namespace K1Weights

open Filter Topology
open scoped Real

private lemma split_as_ratios {p k : ℕ} (hp : 1 ≤ p) (hk : k < p) :
    (p : ℝ) ^ (5 / 2 : ℝ) * bSplit p k =
      (12 * (scaledPartition (k + 1) * scaledPartition (p - k) / scaledPartition p)) *
        (((↑(k + 1) : ℝ) / p) * ((↑(p - k) : ℝ) / p)) ^ (-(5 / 2) : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hi : (0 : ℝ) < (↑(k + 1) : ℝ) := by positivity
  have hj : (0 : ℝ) < (↑(p - k) : ℝ) := by exact_mod_cast (show 0 < p - k by omega)
  rw [bSplit_scaled hp hk, Real.mul_rpow (by positivity) (by positivity),
    Real.div_rpow hi.le hp0.le, Real.div_rpow hj.le hp0.le,
    Real.rpow_neg hi.le, Real.rpow_neg hj.le, Real.rpow_neg hp0.le]
  by_cases h : k + 1 ≤ p - k
  · rw [min_eq_left h, max_eq_right h, Real.div_rpow hp0.le hj.le, Real.rpow_neg hi.le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hp0 _),
      ne_of_gt (Real.rpow_pos_of_pos hi _), ne_of_gt (Real.rpow_pos_of_pos hj _)]
  · have h' : p - k ≤ k + 1 := by omega
    rw [min_eq_right h', max_eq_left h', Real.div_rpow hp0.le hi.le, Real.rpow_neg hj.le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hp0 _),
      ne_of_gt (Real.rpow_pos_of_pos hi _), ne_of_gt (Real.rpow_pos_of_pos hj _) ]

private lemma scaled_constant :
    12 * ((1 / (32 * √(3 * Real.pi))) * (1 / (32 * √(3 * Real.pi))) /
      (1 / (32 * √(3 * Real.pi)))) = (tTri : ℝ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h : (0 : ℝ) < √3 := by positivity
  unfold tTri
  push_cast
  change _ = √3 / (8 * √Real.pi)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  field_simp [h.ne', ne_of_gt (Real.sqrt_pos.2 hpi)]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- The rescaled probability of a split converges to the density at its limiting fraction,
provided that both child fractions have positive limits. -/
theorem tendsto_bSplit_scaled (hZ : PartitionFunction) {k : ℕ → ℕ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hk : ∀ᶠ p in atTop, k p < p)
    (hiTop : Tendsto (fun p => k p + 1) atTop atTop)
    (hjTop : Tendsto (fun p => p - k p) atTop atTop)
    (hi : Tendsto (fun p : ℕ => (↑(k p + 1) : ℝ) / p) atTop (𝓝 a))
    (hj : Tendsto (fun p : ℕ => (↑(p - k p) : ℝ) / p) atTop (𝓝 b)) :
    Tendsto (fun p : ℕ => (p : ℝ) ^ (5 / 2 : ℝ) * bSplit p (k p)) atTop
      (𝓝 ((tTri : ℝ) * (a * b) ^ (-(5 / 2) : ℝ))) := by
  have hs : Tendsto scaledPartition atTop (𝓝 (1 / (32 * √(3 * Real.pi)))) :=
    tendsto_Z_scaled hZ
  have hh := ((((hs.comp hiTop).mul (hs.comp hjTop)).div hs (by positivity)).const_mul 12).mul
    ((hi.mul hj).rpow_const (p := -(5 / 2 : ℝ)) (Or.inl (mul_pos ha hb).ne'))
  rw [scaled_constant] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 1, hk] with p hp hkp
  exact (split_as_ratios hp hkp).symm

/-- The split index of the grid cell containing a point. -/
noncomputable def splitIndex (p : ℕ) (x : ℝ) : ℕ := ⌊x * p⌋₊

/-- Interior grid points index splits with two positive child perimeters. -/
lemma splitIndex_lt {x : ℝ} (hx : x ∈ Set.Ioo 0 1) {p : ℕ} (hp : 1 ≤ p) :
    splitIndex p x < p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  exact (Nat.floor_lt (mul_nonneg hx.1.le hp0.le)).mpr
    (by nlinarith [mul_pos (sub_pos.mpr hx.2) hp0])

private lemma index_fraction {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun p : ℕ => (splitIndex p x : ℝ) / p) atTop (𝓝 x) :=
  (tendsto_nat_floor_mul_div_atTop hx).comp tendsto_natCast_atTop_atTop

private lemma left_fraction {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun p : ℕ => (↑(splitIndex p x + 1) : ℝ) / p) atTop (𝓝 x) := by
  have hz : Tendsto (fun p : ℕ => (p : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa only [add_zero, Nat.cast_add, Nat.cast_one, add_div, one_div] using
    (index_fraction hx).add hz

private lemma right_fraction {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    Tendsto (fun p : ℕ => (↑(p - splitIndex p x) : ℝ) / p) atTop (𝓝 (1 - x)) := by
  apply (tendsto_const_nhds.sub (index_fraction hx.1.le)).congr'
  filter_upwards [eventually_ge_atTop 1] with p hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  rw [Nat.cast_sub (splitIndex_lt hx hp).le, sub_div, div_self hp0.ne']

/-- The continuing perimeter fraction on a grid cell converges to the larger split fraction. -/
theorem tendsto_max_fraction {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    Tendsto (fun p : ℕ => (↑(max (splitIndex p x + 1) (p - splitIndex p x)) : ℝ) / p)
      atTop (𝓝 (max x (1 - x))) := by
  simpa only [Nat.cast_max, max_div_div_right, Nat.cast_nonneg] using
    (left_fraction hx.1.le).max (right_fraction hx)

private lemma atTop_of_fraction {n : ℕ → ℕ} {a : ℝ} (ha : 0 < a)
    (h : Tendsto (fun p : ℕ => (n p : ℝ) / p) atTop (𝓝 a)) : Tendsto n atTop atTop := by
  have hpos : ∀ᶠ p in atTop, a / 2 < (n p : ℝ) / p :=
    h.eventually (lt_mem_nhds (half_lt_self ha))
  have hmul := tendsto_natCast_atTop_atTop (R := ℝ) |>.const_mul_atTop (half_pos ha)
  apply tendsto_atTop.2
  intro N
  filter_upwards [hpos, (tendsto_atTop.1 hmul (N : ℝ)), eventually_ge_atTop 1] with p hp hN hp₁
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hle := hN.trans (lt_div_iff₀ hp0 |>.mp hp).le
  exact_mod_cast hle

/-- Pointwise density limit at every interior point of the split grid. -/
theorem tendsto_grid_bSplit (hZ : PartitionFunction) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    Tendsto (fun p : ℕ => (p : ℝ) ^ (5 / 2 : ℝ) * bSplit p (splitIndex p x)) atTop
      (𝓝 ((tTri : ℝ) * (x * (1 - x)) ^ (-(5 / 2) : ℝ))) := by
  have hi := left_fraction hx.1.le
  have hj := right_fraction hx
  have hb : 0 < 1 - x := sub_pos.mpr hx.2
  exact tendsto_bSplit_scaled hZ hx.1 hb
    ((eventually_ge_atTop 1).mono (fun _ hp => splitIndex_lt hx hp))
    (atTop_of_fraction hx.1 hi) (atTop_of_fraction hb hj) hi hj

end K1Weights
end PlanarMapsGrowthFragmentations
