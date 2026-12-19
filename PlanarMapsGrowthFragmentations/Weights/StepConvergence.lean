/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.Floor
public import PlanarMapsGrowthFragmentations.Weights.StepLimit
public import PlanarMapsGrowthFragmentations.Limit.Exponents

/-!
# Dominated convergence for rescaled ordered split sums
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations
namespace K1Weights

open Filter MeasureTheory Set Topology intervalIntegral
open scoped ENNReal

noncomputable def splitRatio (p k : ℕ) : ℝ :=
  (↑(max (k + 1) (p - k)) : ℝ) / p

private noncomputable def splitCell (p k : ℕ) : Set ℝ :=
  Ico ((k : ℝ) / p) (((k : ℝ) + 1) / p)

private lemma splitCell_subset {p k : ℕ} (hk : k < p) :
    splitCell p k ⊆ Ico (0 : ℝ) 1 := by
  intro x hx
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hk' : (k : ℝ) + 1 ≤ p := by exact_mod_cast (show k + 1 ≤ p by omega)
  exact ⟨(by positivity : 0 ≤ (k : ℝ) / p).trans hx.1,
    hx.2.trans_le ((div_le_one hp0).mpr hk')⟩

private lemma splitIndex_eq {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    splitIndex p x = k ↔ x ∈ splitCell p k := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  rw [splitIndex, Nat.floor_eq_iff (mul_nonneg hx hp0.le)]
  exact and_congr (div_le_iff₀ hp0).symm (lt_div_iff₀ hp0).symm

private lemma integral_grid (F : ℝ → ℝ) {p : ℕ} (hp : 1 ≤ p) :
    (∫ x in Ioo (0 : ℝ) 1,
      (p : ℝ) ^ (5 / 2 : ℝ) * bSplit p (splitIndex p x) * F (splitRatio p (splitIndex p x))) =
      (p : ℝ) ^ (3 / 2 : ℝ) * ∑ k ∈ Finset.range p, bSplit p k * F (splitRatio p k) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  let A (k : ℕ) := (p : ℝ) ^ (5 / 2 : ℝ) * bSplit p k * F (splitRatio p k)
  let f (k : ℕ) := (splitCell p k).indicator (fun _ => A k)
  have hcell (k : ℕ) : MeasurableSet (splitCell p k) := measurableSet_Ico
  have heq : ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1),
      A (splitIndex p x) = ∑ k ∈ Finset.range p, f k x := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    have hk : splitIndex p x < p :=
      (Nat.floor_lt (mul_nonneg hx.1 hp0.le)).mpr
        (by simpa only [one_mul] using mul_lt_mul_of_pos_right hx.2 hp0)
    simp only [f, Set.indicator, ← splitIndex_eq hp hx.1]
    simp [Finset.sum_ite_eq, hk]
  rw [← integral_Ico_eq_integral_Ioo, integral_congr_ae heq]
  rw [MeasureTheory.integral_finsetSum]
  · have hwidth (k : ℕ) : ((k : ℝ) + 1) / p - (k : ℝ) / p = 1 / p := by ring
    have hmass (k : ℕ) : volume.real (splitCell p k) = 1 / (p : ℝ) := by
      unfold splitCell
      rw [Real.volume_real_Ico, hwidth, max_eq_left (by positivity)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hs := splitCell_subset (Finset.mem_range.mp hk)
    rw [show f k = (splitCell p k).indicator (fun _ => A k) from rfl,
      setIntegral_indicator (hcell k), inter_eq_right.mpr hs, MeasureTheory.integral_const,
      measureReal_restrict_apply MeasurableSet.univ, univ_inter, hmass, smul_eq_mul]
    have hpow : (p : ℝ) ^ (5 / 2 : ℝ) = (p : ℝ) ^ (3 / 2 : ℝ) * p := by
      rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.rpow_add hp0, Real.rpow_one]
    dsimp [A]
    rw [hpow]
    field_simp
  · intro k _
    exact (integrableOn_const (by
      unfold splitCell
      exact measure_Ico_lt_top.ne)).integrable_indicator (hcell k)

private lemma grid_bound (hZ : PartitionFunction) {F : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ y ∈ Icc (1 / 2 : ℝ) 1, |F y| ≤ M * (1 - y) ^ 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (p : ℕ), 1 ≤ p → ∀ x ∈ Ioo (0 : ℝ) 1,
      ‖(p : ℝ) ^ (5 / 2 : ℝ) * bSplit p (splitIndex p x) *
        F (splitRatio p (splitIndex p x))‖ ≤
        B * (x ^ (-(1 / 2) : ℝ) + (1 - x) ^ (-(1 / 2) : ℝ)) := by
  obtain ⟨C, hC, hCbound⟩ := split_bound hZ
  refine ⟨C * M, by positivity, fun p hp x hx => ?_⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  let k := splitIndex p x
  let s : ℝ := ↑(min (k + 1) (p - k))
  let l : ℝ := ↑(max (k + 1) (p - k))
  have hk : k < p := splitIndex_lt hx hp
  have hk0 : (0 : ℝ) ≤ x * p := mul_nonneg hx.1.le hp0.le
  obtain ⟨hka, hkb⟩ := (Nat.floor_eq_iff hk0).mp (rfl : splitIndex p x = k)
  have hleft : x ≤ (↑(k + 1) : ℝ) / p := by
    apply (le_div_iff₀ hp0).mpr
    simpa only [Nat.cast_add, Nat.cast_one] using hkb.le
  have hright : 1 - x ≤ (↑(p - k) : ℝ) / p := by
    rw [Nat.cast_sub hk.le]
    apply (le_div_iff₀ hp0).mpr
    linarith
  have hs : min x (1 - x) ≤ s / p := by
    dsimp [s]
    rw [Nat.cast_min, ← min_div_div_right hp0.le]
    exact min_le_min hleft hright
  have hs0 : 0 < s / (p : ℝ) := (lt_min hx.1 (sub_pos.mpr hx.2)).trans_le hs
  have hspos : 0 < s := (div_pos_iff_of_pos_right hp0).mp hs0
  have hill : l ≤ p ∧ (p : ℝ) ≤ 2 * l := by
    have hl := le_max_left (k + 1) (p - k)
    have hr := le_max_right (k + 1) (p - k)
    dsimp [l]
    constructor
    · exact_mod_cast (max_le (by omega) (by omega) : max (k + 1) (p - k) ≤ p)
    · exact_mod_cast (show p ≤ 2 * max (k + 1) (p - k) by omega)
  have hy : l / p ∈ Icc (1 / 2 : ℝ) 1 :=
    ⟨(le_div_iff₀ hp0).mpr (by linarith [hill.2]), (div_le_one hp0).mpr hill.1⟩
  have hsl : s + l = p + 1 := by
    have h := min_add_max (k + 1) (p - k)
    rw [show k + 1 + (p - k) = p + 1 by omega] at h
    dsimp [s, l]
    exact_mod_cast h
  have hdiff : 1 - l / p ≤ s / p := by
    rw [← add_le_add_iff_right (l / p), sub_add_cancel, ← add_div, hsl]
    exact (one_le_div hp0).mpr (by linarith)
  have hrpow : (p : ℝ) ^ (5 / 2 : ℝ) * s ^ (-(5 / 2) : ℝ) =
      (s / p) ^ (-(5 / 2) : ℝ) := by
    rw [Real.div_rpow hspos.le hp0.le, Real.rpow_neg hp0.le]
    rw [div_inv_eq_mul, mul_comm]
  have hnorm : |F (l / p)| ≤ M * (s / p) ^ 2 :=
    (hF _ hy).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr hy.2) hdiff 2) hM)
  change ‖(p : ℝ) ^ (5 / 2 : ℝ) * bSplit p k * F (l / p)‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
    (mul_nonneg (by positivity) (bSplit_nonneg hZ hp hk))]
  calc
    _ ≤ ((p : ℝ) ^ (5 / 2 : ℝ) * (C * s ^ (-(5 / 2) : ℝ))) * (M * (s / p) ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hCbound p hp k hk) (by positivity))
        hnorm (abs_nonneg _) (by positivity)
    _ = C * M * (s / p) ^ (-(1 / 2) : ℝ) := by
      rw [show -(1 / 2 : ℝ) = -(5 / 2) + 2 by norm_num, Real.rpow_add hs0, Real.rpow_two,
        ← hrpow]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hd := Real.rpow_le_rpow_of_nonpos (lt_min hx.1 (sub_pos.mpr hx.2)) hs
        (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      apply hd.trans
      rcases le_total x (1 - x) with h | h
      · rw [min_eq_left h]
        exact le_add_of_nonneg_right (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)
      · rw [min_eq_right h]
        exact le_add_of_nonneg_left (Real.rpow_nonneg hx.1.le _)

/-- A continuous test function with a quadratic bound at the unit ratio has a rescaled
ordered-split limit given by dominated convergence. -/
theorem tendsto_splitSum (hZ : PartitionFunction) (F : ℝ → ℝ)
    (hF : ∀ y ∈ Ioo (0 : ℝ) 1, ContinuousAt F y)
    {M : ℝ} (hM : 0 ≤ M)
    (hquad : ∀ y ∈ Icc (1 / 2 : ℝ) 1, |F y| ≤ M * (1 - y) ^ 2) :
    Tendsto (fun p : ℕ =>
      (p : ℝ) ^ (3 / 2 : ℝ) * ∑ k ∈ Finset.range p, bSplit p k * F (splitRatio p k))
      atTop (𝓝 (∫ x in Ioo (0 : ℝ) 1,
        ((tTri : ℝ) * (x * (1 - x)) ^ (-(5 / 2) : ℝ)) * F (max x (1 - x)))) := by
  obtain ⟨B, _, hB⟩ := grid_bound hZ hM hquad
  have hbound : IntegrableOn
      (fun x : ℝ => B * (x ^ (-(1 / 2) : ℝ) + (1 - x) ^ (-(1 / 2) : ℝ))) (Ioo 0 1) := by
    have hleft := intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
      (r := -(1 / 2 : ℝ)) (by norm_num)
    have hright := K2.intervalIntegrable_one_sub_rpow (a := (0 : ℝ)) (b := 1)
      (r := -(1 / 2 : ℝ)) (by norm_num)
    have h := ((hleft.add hright).const_mul B).1
    exact h.mono_set Ioo_subset_Ioc_self
  apply (tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (F := fun (p : ℕ) x => (p : ℝ) ^ (5 / 2 : ℝ) * bSplit p (splitIndex p x) *
      F (splitRatio p (splitIndex p x)))
    (f := fun x => ((tTri : ℝ) * (x * (1 - x)) ^ (-(5 / 2) : ℝ)) * F (max x (1 - x)))
    _ ?_ ?_ hbound ?_).congr'
  · filter_upwards [eventually_ge_atTop 1] with p hp
    exact integral_grid F hp
  · filter_upwards with p
    have hm : Measurable (splitIndex p) := (measurable_id.mul_const (p : ℝ)).nat_floor
    have hstep : Measurable fun k : ℕ => bSplit p k * F (splitRatio p k) :=
      measurable_of_countable _
    have h := (hstep.comp hm).const_mul ((p : ℝ) ^ (5 / 2 : ℝ))
    simpa only [Function.comp_def, mul_assoc] using h.aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 1] with p hp
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hB p hp x hx
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hy : max x (1 - x) ∈ Ioo (0 : ℝ) 1 :=
      ⟨hx.1.trans_le (le_max_left _ _), max_lt hx.2 (by linarith [hx.1])⟩
    exact (tendsto_grid_bSplit hZ hx).mul
      ((hF _ hy).tendsto.comp (tendsto_max_fraction hx))

end K1Weights
end PlanarMapsGrowthFragmentations
