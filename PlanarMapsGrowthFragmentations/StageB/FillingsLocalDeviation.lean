/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.FillingsLargeDeviations

/-!
# The local large-deviation estimate B3

The maximum of a finite family is either large or lies in a dyadic interval. The uniform dyadic
sum is bounded by a finite geometric series using only elementary exponential inequalities.
-/

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal BigOperators Real

namespace PlanarMapsGrowthFragmentations
namespace StageB
namespace FillingsLocalDeviation

open FillingsLargeDeviations

private def C₀ : ℝ := 393216

private lemma C₀_pos : 0 < C₀ := by norm_num [C₀]

private lemma cubic_exp_bound {x : ℝ} (hx : 0 ≤ x) : x ^ 3 * Real.exp (-x / 16) ≤ 24576 := by
  have h := Real.pow_div_factorial_le_exp (x / 16) (by positivity) 3
  have h' : x ^ 3 / 24576 ≤ Real.exp (x / 16) := by
    calc
      x ^ 3 / 24576 = (x / 16) ^ 3 / (Nat.factorial 3 : ℝ) := by norm_num [Nat.factorial]; ring
      _ ≤ Real.exp (x / 16) := h
  calc
    x ^ 3 * Real.exp (-x / 16) = 24576 * ((x ^ 3 / 24576) * Real.exp (-x / 16)) := by ring
    _ ≤ 24576 * (Real.exp (x / 16) * Real.exp (-x / 16)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le
    _ = 24576 := by rw [← Real.exp_add]; ring_nf; simp

private lemma rpow_exp_bound {x : ℝ} (hx : 0 ≤ x) :
    x ^ (5 / 2 : ℝ) * Real.exp (-x / 16) ≤ 24576 := by
  by_cases hx1 : x ≤ 1
  · have hr : x ^ (5 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hx hx1 (by norm_num)
    calc
      x ^ (5 / 2 : ℝ) * Real.exp (-x / 16) ≤ 1 * 1 :=
        mul_le_mul hr (Real.exp_le_one_iff.mpr (by linarith)) (Real.exp_pos _).le zero_le_one
      _ ≤ 24576 := by norm_num
  · have hx1' : 1 ≤ x := le_of_not_ge hx1
    have hr : x ^ (5 / 2 : ℝ) ≤ x ^ 3 := by
      calc
        x ^ (5 / 2 : ℝ) ≤ x ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1' (by norm_num)
        _ = x ^ 3 := Real.rpow_natCast x 3
    exact (mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le).trans (cubic_exp_bound hx)

private lemma exp_rpow_div_bound {x : ℝ} (hx : 1 ≤ x) :
    x ^ (5 / 2 : ℝ) * Real.exp (-x / 8) ≤ C₀ / x := by
  have hx0 : 0 < x := by linarith
  have he : Real.exp (-x / 16) * x ≤ 16 := by
    have h := Real.add_one_le_exp (x / 16)
    have hx' : x ≤ 16 * Real.exp (x / 16) := by nlinarith [Real.exp_pos (x / 16)]
    calc
      Real.exp (-x / 16) * x ≤ Real.exp (-x / 16) * (16 * Real.exp (x / 16)) :=
        mul_le_mul_of_nonneg_left hx' (Real.exp_pos _).le
      _ = 16 * (Real.exp (-x / 16) * Real.exp (x / 16)) := by ring
      _ = 16 := by rw [← Real.exp_add]; ring_nf; simp
  have hpow := rpow_exp_bound (show 0 ≤ x by linarith)
  have heq : x ^ (5 / 2 : ℝ) * Real.exp (-x / 8) =
      (x ^ (5 / 2 : ℝ) * Real.exp (-x / 16)) * Real.exp (-x / 16) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [le_div_iff₀ hx0]
  calc
    x ^ (5 / 2 : ℝ) * Real.exp (-x / 8) * x =
        (x ^ (5 / 2 : ℝ) * Real.exp (-x / 16)) * (Real.exp (-x / 16) * x) := by
      rw [heq]
      ring
    _ ≤ 24576 * 16 :=
      mul_le_mul hpow he (by positivity) (by positivity)
    _ = C₀ := by norm_num [C₀]

private lemma dyadic_sum_bound {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ (Finset.range (n + 1)).filter (fun j => 4 * 2 ^ j ≤ n),
      ((n : ℝ) / (2 ^ j : ℕ)) ^ (5 / 2 : ℝ) * Real.exp (-(n : ℝ) / (8 * (2 ^ j : ℕ))) ≤
        2 * C₀ := by
  let L := Nat.log 2 n
  let S := (Finset.range (n + 1)).filter (fun j => 4 * 2 ^ j ≤ n)
  have hS : S ⊆ Finset.range (L + 1) := by
    intro j hj
    have hj' := Finset.mem_filter.mp hj
    have h2n : 2 ^ j ≤ n := by have := (Finset.mem_filter.mp hj).2; omega
    have hjL : j ≤ L := Nat.le_log_of_pow_le (by norm_num) h2n
    exact Finset.mem_range.mpr (by omega)
  have hterm (j : ℕ) (hj : j ∈ Finset.range (L + 1)) :
      ((n : ℝ) / (2 ^ j : ℕ)) ^ (5 / 2 : ℝ) * Real.exp (-(n : ℝ) / (8 * (2 ^ j : ℕ))) ≤
        C₀ * (2 : ℝ) ^ j / (2 : ℝ) ^ L := by
    have hjL : j ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h2n : 2 ^ j ≤ n := (Nat.pow_log_le_self 2 (by omega : n ≠ 0)).trans'
      (Nat.pow_le_pow_right (by norm_num) hjL)
    have hx : 1 ≤ (n : ℝ) / (2 ^ j : ℕ) := by
      rw [le_div_iff₀ (by positivity)]
      have h2nR : ((2 ^ j : ℕ) : ℝ) ≤ n := by exact_mod_cast h2n
      simpa only [one_mul, Nat.cast_pow] using h2nR
    have h := exp_rpow_div_bound hx
    have hexp : -(n : ℝ) / (8 * (2 ^ j : ℕ)) = -((n : ℝ) / (2 ^ j : ℕ)) / 8 := by ring
    rw [hexp] at *
    have hLpow : (2 : ℝ) ^ L ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    calc
      _ ≤ C₀ / ((n : ℝ) / (2 ^ j : ℕ)) := h
      _ = C₀ * (2 : ℝ) ^ j / n := by
        rw [Nat.cast_pow]
        field_simp
        norm_num
      _ ≤ C₀ * (2 : ℝ) ^ j / (2 : ℝ) ^ L := by
        exact div_le_div_of_nonneg_left
          (mul_nonneg C₀_pos.le (pow_nonneg (by norm_num) _)) (by positivity) hLpow
  calc
    _ ≤ ∑ j ∈ Finset.range (L + 1),
        ((n : ℝ) / (2 ^ j : ℕ)) ^ (5 / 2 : ℝ) * Real.exp (-(n : ℝ) / (8 * (2 ^ j : ℕ))) :=
      Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)
    _ ≤ ∑ j ∈ Finset.range (L + 1), C₀ * (2 : ℝ) ^ j / (2 : ℝ) ^ L := by
      exact Finset.sum_le_sum hterm
    _ = C₀ / (2 : ℝ) ^ L * ∑ j ∈ Finset.range (L + 1), (2 : ℝ) ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = C₀ / (2 : ℝ) ^ L * ((2 : ℝ) ^ (L + 1) - 1) := by
      rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
      norm_num
    _ ≤ 2 * C₀ := by
      have hpos : 0 < (2 : ℝ) ^ L := by positivity
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hpos).2
      rw [pow_succ]
      nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) L, C₀_pos]

private noncomputable def largeEvent {Ω ι : Type*} [Fintype ι]
    (Y : ι → Ω → ℕ) (n : ℕ) (i : ι) : Set Ω :=
  {ω | (∑ j, Y j ω) = n ∧ n / 4 ≤ Y i ω ∧ 1 ≤ Y i ω}

private noncomputable def smallEvent {Ω ι : Type*} [Fintype ι]
    (Y : ι → Ω → ℕ) (n b : ℕ) (i : ι) : Set Ω :=
  {ω | (∑ j, Y j ω) = n ∧ b ≤ Y i ω ∧ Y i ω ≤ 2 * b ∧
    ∀ j ≠ i, Y j ω ≤ 2 * b}

private lemma total_eq_cover {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι] [Fintype ι]
    [Nonempty ι] (Y : ι → Ω → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    {ω | (∑ j, Y j ω) = n} ⊆ (⋃ i ∈ (Finset.univ : Finset ι), largeEvent Y n i) ∪
      ⋃ i ∈ (Finset.univ : Finset ι), ⋃ j ∈ (Finset.range (n + 1)).filter (fun j => 4 * 2 ^ j ≤ n),
        smallEvent Y n (2 ^ j) i := by
  intro ω hω
  change (∑ j, Y j ω) = n at hω
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => Y i ω)
    (Finset.univ_nonempty : (Finset.univ : Finset ι).Nonempty)
  by_cases hlarge : n / 4 ≤ Y i ω
  · apply Or.inl
    simp only [mem_iUnion]
    refine ⟨i, by simp, hω, hlarge, ?_⟩
    by_contra hz
    have hzero : Y i ω = 0 := by omega
    have hall (j : ι) : Y j ω = 0 := by
        exact Nat.eq_zero_of_le_zero ((hi j (by simp)).trans_eq hzero)
    have : (∑ j, Y j ω) = 0 := Finset.sum_eq_zero fun j _ => hall j
    omega
  · apply Or.inr
    have hipos : 1 ≤ Y i ω := by
      by_contra hz
      have hzero : Y i ω = 0 := by omega
      have hall (j : ι) : Y j ω = 0 := by
        exact Nat.eq_zero_of_le_zero ((hi j (by simp)).trans_eq hzero)
      have : (∑ j, Y j ω) = 0 := Finset.sum_eq_zero fun j _ => hall j
      omega
    let j := Nat.log 2 (Y i ω)
    have hlo : 2 ^ j ≤ Y i ω := Nat.pow_log_le_self 2 (by omega)
    have hhi : Y i ω < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h4 : 4 * 2 ^ j ≤ n := by
      have hmax : Y i ω ≤ n := by
        have hle : Y i ω ≤ ∑ j, Y j ω := by
          simpa only [Finset.sum_apply] using
            Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => Nat.zero_le (Y j ω))
              (Finset.mem_univ i)
        omega
      have hn4 : 4 ≤ n := by omega
      omega
    have hjn : j < n + 1 := by
      have hle : j < 2 ^ j := Nat.lt_two_pow_self
      have hmax : Y i ω ≤ n := by
        have hle : Y i ω ≤ ∑ j, Y j ω := by
          simpa only [Finset.sum_apply] using
            Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => Nat.zero_le (Y j ω))
              (Finset.mem_univ i)
        omega
      omega
    simp only [mem_iUnion]
    refine ⟨i, by simp, j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjn, h4⟩,
      hω, hlo, by omega, ?_⟩
    intro k hk
    exact (hi k (by simp)).trans (by omega)

/-- Lemma B3: a local large-deviation bound for sums of independent filling volumes, uniform in
the finite number of summands. -/
private theorem local_largeDeviations_nonempty {K : ℝ} (hK : 0 < K) : ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      [DecidableEq ι] [Fintype ι] [Nonempty ι] (Y : ι → Ω → ℕ)
      (_hY : ∀ i, Measurable (Y i)) (_hindep : iIndepFun Y μ)
      (_hint : ∀ i, Integrable (fun ω => (Y i ω : ℝ)) μ) (f : ι → ℝ) (_hf : ∀ i, 0 ≤ f i)
      (_hlocal : ∀ (i : ι) (k : ℕ), 1 ≤ k →
        μ.real (Y i ⁻¹' {k}) ≤ K * f i * (k : ℝ) ^ (-(5 / 2 : ℝ))) {n : ℕ},
      C₁ * (∑ i, ∫ ω, (Y i ω : ℝ) ∂μ) ≤ n → 1 ≤ n →
        μ.real {ω | (∑ j, Y j ω) = n} ≤
          C₂ * (∑ i, f i) * (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
  let C₁ : ℝ := 32 * (Real.exp 1 - 1) + 1
  let C₂ : ℝ := (1024 + 2 * C₀) * K
  have hepos : 0 ≤ Real.exp 1 - 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 < C₂ :=
    mul_pos (add_pos (by norm_num) (mul_pos (by norm_num) C₀_pos)) hK
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro Ω ι _ μ _ _ _ _ Y hY hindep hint f hf hlocal n hn hn1
  have hmean0 (i : ι) : 0 ≤ ∫ ω, (Y i ω : ℝ) ∂μ := integral_nonneg fun ω => by positivity
  let G : ℝ := ∑ i, ∫ ω, (Y i ω : ℝ) ∂μ
  have hG : 0 ≤ G := Finset.sum_nonneg fun i _ => hmean0 i
  have hrest (i : ι) : (∑ j ∈ Finset.univ.erase i, ∫ ω, (Y j ω : ℝ) ∂μ) ≤ G := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
    intro j _ _
    exact hmean0 j
  have hexp {b : ℕ} (hb : 1 ≤ b) (hbn : 4 * b ≤ n) :
      -((n - 2 * b : ℕ) : ℝ) / (2 * b) + (Real.exp 1 - 1) * G / (2 * b) ≤
        -(n : ℝ) / (8 * b) := by
    have hcast : ((n - 2 * b : ℕ) : ℝ) = (n : ℝ) - 2 * b := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    have hGC1 : C₁ * G ≤ n := hn
    have he : (Real.exp 1 - 1) * G ≤ (n : ℝ) / 32 := by
      dsimp [C₁] at hGC1
      have hnR : (0 : ℝ) ≤ n := by positivity
      nlinarith
    rw [hcast]
    have hbR : (0 : ℝ) < b := by positivity
    apply (div_le_div_iff_of_pos_right (show (0 : ℝ) < 2 * b by positivity)).mp
    field_simp
    have hbnR : (4 : ℝ) * b ≤ n := by exact_mod_cast hbn
    nlinarith
  let S := (Finset.range (n + 1)).filter (fun j => 4 * 2 ^ j ≤ n)
  have hcover := total_eq_cover Y hn1
  have hlarge : μ.real (⋃ i ∈ (Finset.univ : Finset ι), largeEvent Y n i) ≤ 1024 * K * (∑ i, f i) *
      (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
    calc
      _ ≤ ∑ i, μ.real (largeEvent Y n i) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ i, 1024 * K * f i * (n : ℝ) ^ (-(5 / 2 : ℝ)) :=
        Finset.sum_le_sum fun i _ => large_coordinate_bound Y hY hindep hK.le f hf hlocal hn1 i
      _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hsmall : μ.real (⋃ i ∈ (Finset.univ : Finset ι), ⋃ j ∈ S, smallEvent Y n (2 ^ j) i) ≤
      (2 * C₀) * K * (∑ i, f i) * (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
    calc
      _ ≤ ∑ i, μ.real (⋃ j ∈ S, smallEvent Y n (2 ^ j) i) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ i, ∑ j ∈ S, μ.real (smallEvent Y n (2 ^ j) i) :=
        Finset.sum_le_sum fun i _ => measureReal_biUnion_finset_le _ _
      _ ≤ ∑ i, ∑ j ∈ S, K * f i * ((2 ^ j : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) *
          Real.exp (-(n : ℝ) / (8 * (2 ^ j : ℕ))) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_filter.mp hj
        have hj1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        have h := dyadic_coordinate_bound Y hY hindep hint hK.le f hf hlocal hj1 hj'.2 i (hrest i)
        exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hexp hj1 hj'.2))
          (mul_nonneg (mul_nonneg hK.le (hf i)) (Real.rpow_nonneg (by positivity) _)))
      _ = ∑ i, K * f i * (n : ℝ) ^ (-(5 / 2 : ℝ)) *
          ∑ j ∈ S, ((n : ℝ) / (2 ^ j : ℕ)) ^ (5 / 2 : ℝ) *
            Real.exp (-(n : ℝ) / (8 * (2 ^ j : ℕ))) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        have hn0 : 0 < (n : ℝ) := by positivity
        have hb0 : 0 < ((2 ^ j : ℕ) : ℝ) := by positivity
        have hpow : ((2 ^ j : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) =
            (n : ℝ) ^ (-(5 / 2 : ℝ)) * ((n : ℝ) / (2 ^ j : ℕ)) ^ (5 / 2 : ℝ) := by
          rw [Real.div_rpow hn0.le hb0.le, Real.rpow_neg hn0.le, Real.rpow_neg hb0.le]
          field_simp
        rw [hpow]
        ring
      _ ≤ ∑ i, K * f i * (n : ℝ) ^ (-(5 / 2 : ℝ)) * (2 * C₀) := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (dyadic_sum_bound hn1)
          (mul_nonneg (mul_nonneg hK.le (hf i)) (Real.rpow_nonneg (by positivity) _))
      _ = _ := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
        ring
  calc
    μ.real {ω | (∑ j, Y j ω) = n} ≤
        μ.real ((⋃ i ∈ (Finset.univ : Finset ι), largeEvent Y n i) ∪
          ⋃ i ∈ (Finset.univ : Finset ι), ⋃ j ∈ S, smallEvent Y n (2 ^ j) i) :=
      measureReal_mono hcover (measure_ne_top _ _)
    _ ≤ μ.real (⋃ i ∈ (Finset.univ : Finset ι), largeEvent Y n i) +
        μ.real (⋃ i ∈ (Finset.univ : Finset ι), ⋃ j ∈ S, smallEvent Y n (2 ^ j) i) :=
      measureReal_union_le _ _
    _ ≤ (1024 * K * (∑ i, f i)) * (n : ℝ) ^ (-(5 / 2 : ℝ)) +
        (2 * C₀ * K * (∑ i, f i)) * (n : ℝ) ^ (-(5 / 2 : ℝ)) :=
      add_le_add hlarge hsmall
    _ = C₂ * (∑ i, f i) * (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
      dsimp [C₂]
      ring

/-- Lemma B3 for every finite family, including the empty family. -/
theorem local_largeDeviations {K : ℝ} (hK : 0 < K) : ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      [DecidableEq ι] [Fintype ι] (Y : ι → Ω → ℕ)
      (_hY : ∀ i, Measurable (Y i)) (_hindep : iIndepFun Y μ)
      (_hint : ∀ i, Integrable (fun ω => (Y i ω : ℝ)) μ) (f : ι → ℝ) (_hf : ∀ i, 0 ≤ f i)
      (_hlocal : ∀ (i : ι) (k : ℕ), 1 ≤ k →
        μ.real (Y i ⁻¹' {k}) ≤ K * f i * (k : ℝ) ^ (-(5 / 2 : ℝ))) {n : ℕ},
      C₁ * (∑ i, ∫ ω, (Y i ω : ℝ) ∂μ) ≤ n → 1 ≤ n →
        μ.real {ω | (∑ j, Y j ω) = n} ≤
          C₂ * (∑ i, f i) * (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, h⟩ := local_largeDeviations_nonempty hK
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro Ω ι _ μ _ _ _ Y hY hindep hint f hf hlocal n hn hn1
  cases isEmpty_or_nonempty ι with
  | inl _ =>
      have he : μ.real {ω | (∑ j, Y j ω) = n} = 0 := by
        convert measureReal_empty
        ext ω
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        have hz : (∑ j, Y j ω) = 0 := by simp
        omega
      rw [he]
      exact mul_nonneg (mul_nonneg hC₂.le (Finset.sum_nonneg fun i _ => hf i))
        (Real.rpow_nonneg (by positivity) _)
  | inr _ => exact h Y hY hindep hint f hf hlocal hn hn1

end FillingsLocalDeviation
end StageB
end PlanarMapsGrowthFragmentations
