/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Probability.Moments.Basic
public import PlanarMapsGrowthFragmentations.StageB.EnumerationProbability

/-!
# Local large deviations for independent filling volumes

This file contains the independence and exponential-truncation estimates used by Lemma B3.
-/

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal BigOperators Real

namespace PlanarMapsGrowthFragmentations
namespace StageB
namespace FillingsLargeDeviations

private lemma exp_min_div_le {B y : ℝ} (hB : 0 < B) (hy : 0 ≤ y) :
    Real.exp (min y B / B) ≤ 1 + (Real.exp 1 - 1) * y / B := by
  by_cases h : y ≤ B
  · have ht0 : 0 ≤ y / B := div_nonneg hy hB.le
    have ht1 : y / B ≤ 1 := (div_le_one hB).mpr h
    have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      (sub_nonneg.mpr ht1) ht0 (by ring : (1 - y / B) + y / B = 1)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hc
    rw [min_eq_left h]
    calc
      Real.exp (y / B) ≤ 1 - y / B + y / B * Real.exp 1 := by
        simpa only [Real.exp_zero, mul_one] using hc
      _ = 1 + (Real.exp 1 - 1) * y / B := by ring
  · have hBy : B ≤ y := le_of_not_ge h
    rw [min_eq_right hBy]
    have hyB : 1 ≤ y / B := (one_le_div hB).mpr hBy
    have he : 0 ≤ Real.exp 1 - 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    calc
      Real.exp (B / B) = Real.exp 1 := by rw [div_self hB.ne']
      _ ≤ 1 + (Real.exp 1 - 1) * (y / B) := by nlinarith
      _ = 1 + (Real.exp 1 - 1) * y / B := by ring

private lemma mgf_capped_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℕ} (hY : Measurable Y)
    (hint : Integrable (fun ω => (Y ω : ℝ)) μ) {B : ℝ} (hB : 0 < B) :
    mgf (fun ω => min (Y ω : ℝ) B) μ B⁻¹ ≤
      1 + (Real.exp 1 - 1) / B * ∫ ω, (Y ω : ℝ) ∂μ := by
  let Z : Ω → ℝ := fun ω => min (Y ω : ℝ) B
  have hZ : Measurable Z := by fun_prop
  have hexp : Integrable (fun ω => Real.exp (B⁻¹ * Z ω)) μ := by
    apply Integrable.of_bound (by fun_prop) (Real.exp 1)
    filter_upwards with ω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hcap : Z ω ≤ B := min_le_right _ _
    calc
      Real.exp (B⁻¹ * Z ω) ≤ Real.exp (B⁻¹ * B) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcap (inv_nonneg.mpr hB.le))
      _ = Real.exp 1 := by rw [inv_mul_cancel₀ hB.ne']
  have hpoint (ω : Ω) : Real.exp (B⁻¹ * Z ω) ≤
      1 + (Real.exp 1 - 1) / B * (Y ω : ℝ) := by
    have h := exp_min_div_le hB (Nat.cast_nonneg (Y ω))
    dsimp [Z]
    convert h using 1
    · congr 1
      field_simp
    · ring
  have hrhs : Integrable (fun ω => 1 + (Real.exp 1 - 1) / B * (Y ω : ℝ)) μ :=
    (integrable_const 1).add (hint.const_mul _)
  calc
    mgf Z μ B⁻¹ = ∫ ω, Real.exp (B⁻¹ * Z ω) ∂μ := rfl
    _ ≤ ∫ ω, (1 + (Real.exp 1 - 1) / B * (Y ω : ℝ)) ∂μ :=
      integral_mono_ae hexp hrhs (Filter.Eventually.of_forall hpoint)
    _ = 1 + (Real.exp 1 - 1) / B * ∫ ω, (Y ω : ℝ) ∂μ := by
      rw [integral_add (integrable_const 1) (hint.const_mul _), integral_const,
        integral_const_mul]
      simp

private lemma measureReal_fiber_union {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X Z : Ω → ℕ} (hXZ : IndepFun X Z μ)
    (hX : Measurable X) (hZ : Measurable Z) (n : ℕ) (u : Finset ℕ) :
    μ.real (⋃ k ∈ u, X ⁻¹' {k} ∩ Z ⁻¹' {n - k}) =
      ∑ k ∈ u, μ.real (X ⁻¹' {k}) * μ.real (Z ⁻¹' {n - k}) := by
  have hdis : PairwiseDisjoint (↑u : Set ℕ)
      (fun k => X ⁻¹' {k} ∩ Z ⁻¹' {n - k}) := by
    intro k _ l _ hkl
    apply Set.disjoint_left.mpr
    rintro ω ⟨hk, -⟩ ⟨hl, -⟩
    exact hkl (hk.symm.trans hl)
  have hm (k : ℕ) (_ : k ∈ u) : MeasurableSet (X ⁻¹' {k} ∩ Z ⁻¹' {n - k}) :=
    (hX (measurableSet_singleton k)).inter (hZ (measurableSet_singleton (n - k)))
  rw [measureReal_def, measure_biUnion_finset hdis hm,
    ENNReal.toReal_sum (fun k _ => measure_ne_top _ _)]
  apply Finset.sum_congr rfl
  intro k _
  rw [hXZ.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton k)
    (measurableSet_singleton (n - k)), ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]

private lemma fiber_measureReal_sum_le_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Z : Ω → ℕ} (hZ : Measurable Z) (n t : ℕ) (u : Finset ℕ)
    (hku : ∀ k ∈ u, k ≤ n) (ht : ∀ k ∈ u, t ≤ n - k) :
    ∑ k ∈ u, μ.real (Z ⁻¹' {n - k}) ≤ μ.real {ω | t ≤ Z ω} := by
  have hdis : PairwiseDisjoint (↑u : Set ℕ) (fun k => Z ⁻¹' {n - k}) := by
    intro k _ l _ hkl
    apply Set.disjoint_left.mpr
    intro ω hk hl
    apply hkl
    have heq : n - k = n - l := hk.symm.trans hl
    have hk := hku k ‹k ∈ (↑u : Set ℕ)›
    have hl := hku l ‹l ∈ (↑u : Set ℕ)›
    omega
  have hm (k : ℕ) (_ : k ∈ u) : MeasurableSet (Z ⁻¹' {n - k}) :=
    hZ (measurableSet_singleton _)
  have hsubset : (⋃ k ∈ u, Z ⁻¹' {n - k}) ⊆ {ω | t ≤ Z ω} := by
    intro ω hω
    simp only [mem_iUnion] at hω
    obtain ⟨k, hk, hmem⟩ := hω
    change t ≤ Z ω
    rw [show Z ω = n - k from hmem]
    exact ht k hk
  calc
    ∑ k ∈ u, μ.real (Z ⁻¹' {n - k}) = μ.real (⋃ k ∈ u, Z ⁻¹' {n - k}) := by
      rw [measureReal_def, measure_biUnion_finset hdis hm,
        ENNReal.toReal_sum (fun k _ => measure_ne_top _ _)]
      rfl
    _ ≤ μ.real {ω | t ≤ Z ω} := measureReal_mono hsubset (measure_ne_top _ _)

private lemma measureReal_fiber_union_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X Z : Ω → ℕ} (hXZ : IndepFun X Z μ)
    (hX : Measurable X) (hZ : Measurable Z) {L : ℝ} (hL : 0 ≤ L)
    (n t : ℕ) (u : Finset ℕ) (hlocal : ∀ k ∈ u, μ.real (X ⁻¹' {k}) ≤ L)
    (hku : ∀ k ∈ u, k ≤ n) (ht : ∀ k ∈ u, t ≤ n - k) :
    μ.real (⋃ k ∈ u, X ⁻¹' {k} ∩ Z ⁻¹' {n - k}) ≤ L * μ.real {ω | t ≤ Z ω} := by
  rw [measureReal_fiber_union hXZ hX hZ]
  calc
    ∑ k ∈ u, μ.real (X ⁻¹' {k}) * μ.real (Z ⁻¹' {n - k}) ≤
        ∑ k ∈ u, L * μ.real (Z ⁻¹' {n - k}) := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_right (hlocal k hk) (measureReal_nonneg)
    _ = L * ∑ k ∈ u, μ.real (Z ⁻¹' {n - k}) := by rw [Finset.mul_sum]
    _ ≤ L * μ.real {ω | t ≤ Z ω} :=
      mul_le_mul_of_nonneg_left (fiber_measureReal_sum_le_tail hZ n t u hku ht) hL

private lemma neg_five_halves_div_four {x : ℝ} (hx : 0 < x) :
    (x / 4) ^ (-(5 / 2 : ℝ)) = 32 * x ^ (-(5 / 2 : ℝ)) := by
  have h₁ : (x / 4) ^ (-(5 / 2 : ℝ)) = (((x / 4) ^ 2 * √(x / 4))⁻¹) := by
    rw [show -(5 / 2 : ℝ) = -(2 + 1 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_add (by positivity), Real.rpow_two, ← Real.sqrt_eq_rpow]
  have h₂ : x ^ (-(5 / 2 : ℝ)) = ((x ^ 2 * √x)⁻¹) := by
    rw [show -(5 / 2 : ℝ) = -(2 + 1 / 2 : ℝ) by norm_num, Real.rpow_neg hx.le,
      Real.rpow_add hx, Real.rpow_two, ← Real.sqrt_eq_rpow]
  rw [h₁, h₂]
  have hs : √(x / 4) = √x / 2 := by
    rw [show x / 4 = (√x / 2) ^ 2 by
      rw [div_pow, Real.sq_sqrt hx.le]
      norm_num, Real.sqrt_sq (by positivity)]
  rw [hs]
  have hx2 : 0 < x ^ 2 * √x := by positivity
  field_simp
  norm_num

private lemma neg_five_halves_div {x q : ℝ} (hx : 0 < x) (hq : 0 < q) :
    (x / q) ^ (-(5 / 2 : ℝ)) = q ^ 2 * √q * x ^ (-(5 / 2 : ℝ)) := by
  have h₁ : (x / q) ^ (-(5 / 2 : ℝ)) = (((x / q) ^ 2 * √(x / q))⁻¹) := by
    rw [show -(5 / 2 : ℝ) = -(2 + 1 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_add (by positivity), Real.rpow_two, ← Real.sqrt_eq_rpow]
  have h₂ : x ^ (-(5 / 2 : ℝ)) = ((x ^ 2 * √x)⁻¹) := by
    rw [show -(5 / 2 : ℝ) = -(2 + 1 / 2 : ℝ) by norm_num, Real.rpow_neg hx.le,
      Real.rpow_add hx, Real.rpow_two, ← Real.sqrt_eq_rpow]
  rw [h₁, h₂, Real.sqrt_div hx.le q]
  have hx2 : 0 < x ^ 2 * √x := by positivity
  have hq2 : 0 < q ^ 2 := by positivity
  have hqs : 0 < √q := by positivity
  field_simp

theorem large_coordinate_bound {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [DecidableEq ι] [Fintype ι] (Y : ι → Ω → ℕ)
    (hY : ∀ i, Measurable (Y i)) (hindep : iIndepFun Y μ)
    {K : ℝ} (hK : 0 ≤ K) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hlocal : ∀ (i : ι) (k : ℕ), 1 ≤ k →
      μ.real (Y i ⁻¹' {k}) ≤ K * f i * (k : ℝ) ^ (-(5 / 2 : ℝ)))
    {n : ℕ} (hn : 1 ≤ n) (i : ι) :
    μ.real {ω | (∑ j, Y j ω) = n ∧ n / 4 ≤ Y i ω ∧ 1 ≤ Y i ω} ≤
      1024 * K * f i * (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
  let Z : Ω → ℕ := fun ω => ∑ j ∈ Finset.univ.erase i, Y j ω
  have hZ : Measurable Z := Finset.measurable_sum _ (fun j _ => hY j)
  have hXZ : IndepFun (Y i) Z μ := by
    have hfun : Z = ∑ j ∈ Finset.univ.erase i, Y j := by
      funext ω
      simp only [Z, Finset.sum_apply]
    rw [hfun]
    exact (hindep.indepFun_finsetSum_of_notMem hY
      (Finset.notMem_erase i (Finset.univ : Finset ι))).symm
  let L : ℝ := K * f i * ((n : ℝ) / 16) ^ (-(5 / 2 : ℝ))
  have hL : 0 ≤ L := mul_nonneg (mul_nonneg hK (hf i)) (Real.rpow_nonneg (by positivity) _)
  have hnR : (0 : ℝ) < n := by positivity
  have hlocal' (k : ℕ) (hk : k ∈ Finset.Icc (max 1 (n / 4)) n) : μ.real (Y i ⁻¹' {k}) ≤ L := by
    have hk' := Finset.mem_Icc.mp hk
    have hk1 : 1 ≤ k := by omega
    have hnk : n ≤ 16 * k := by omega
    have hnkR' : (n : ℝ) ≤ 16 * k := by exact_mod_cast hnk
    have hnkR : (n : ℝ) / 16 ≤ k := by linarith
    have hp : (k : ℝ) ^ (-(5 / 2 : ℝ)) ≤ ((n : ℝ) / 16) ^ (-(5 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hnkR (by norm_num)
    exact (hlocal i k hk1).trans (mul_le_mul_of_nonneg_left hp (mul_nonneg hK (hf i)))
  have hdecomp : {ω | (∑ j, Y j ω) = n ∧ n / 4 ≤ Y i ω ∧ 1 ≤ Y i ω} ⊆
      ⋃ k ∈ Finset.Icc (max 1 (n / 4)) n, Y i ⁻¹' {k} ∩ Z ⁻¹' {n - k} := by
    intro ω hω
    have htotal : (∑ j, Y j ω) = n := hω.1
    have hkn : Y i ω ≤ n := by
      have hle : Y i ω ≤ ∑ j, Y j ω := by
        simpa only [Finset.sum_apply] using
          Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => Nat.zero_le (Y j ω))
            (Finset.mem_univ i)
      exact hle.trans_eq htotal
    have hi1 : 1 ≤ Y i ω := hω.2.2
    have hZeq : Z ω = n - Y i ω := by
      have hs : (∑ j ∈ Finset.univ.erase i, Y j ω) + Y i ω = ∑ j, Y j ω :=
        Finset.sum_erase_add _ _ (Finset.mem_univ i)
      dsimp [Z]
      omega
    simp only [mem_iUnion]
    exact ⟨Y i ω, by simp [hω.2.1, hω.2.2, hkn], by simp, by simp [hZeq]⟩
  calc
    μ.real {ω | (∑ j, Y j ω) = n ∧ n / 4 ≤ Y i ω ∧ 1 ≤ Y i ω} ≤
        μ.real (⋃ k ∈ Finset.Icc (max 1 (n / 4)) n, Y i ⁻¹' {k} ∩ Z ⁻¹' {n - k}) :=
      measureReal_mono hdecomp (measure_ne_top _ _)
    _ ≤ L * μ.real {ω | 0 ≤ Z ω} :=
      measureReal_fiber_union_le hXZ (hY i) hZ hL n 0 _ hlocal'
        (fun k hk => (Finset.mem_Icc.mp hk).2) (by simp)
    _ = 1024 * K * f i * (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
      simp only [Nat.zero_le, ofPred_true, measureReal_def, measure_univ, ENNReal.toReal_one,
        mul_one]
      dsimp [L]
      rw [neg_five_halves_div hnR (by norm_num : (0 : ℝ) < 16)]
      rw [show √16 = (4 : ℝ) by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      ring

private lemma independent_sum_and_cap {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [DecidableEq ι] [Fintype ι] (Y : ι → Ω → ℕ)
    (hY : ∀ i, Measurable (Y i)) (hindep : iIndepFun Y μ) (i : ι) (b : ℕ) :
    IndepFun (Y i) (fun ω =>
      ((∑ j ∈ Finset.univ.erase i, Y j ω),
        if ∀ j ∈ Finset.univ.erase i, Y j ω ≤ 2 * b then 1 else 0)) μ := by
  have hd : Disjoint ({i} : Finset ι) (Finset.univ.erase i) :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i Finset.univ)
  have hj := hindep.indepFun_finset ({i} : Finset ι) (Finset.univ.erase i) hd hY
  have hc := hj.comp (measurable_of_countable
    (fun v : (j : {j // j ∈ ({i} : Finset ι)}) → ℕ => v ⟨i, Finset.mem_singleton_self i⟩))
    (measurable_of_countable (fun v : (j : {j // j ∈ Finset.univ.erase i}) → ℕ =>
      (∑ j, v j, if ∀ j, v j ≤ 2 * b then 1 else 0)))
  have hleft : (fun ω => (fun v : (j : {j // j ∈ ({i} : Finset ι)}) → ℕ =>
      v ⟨i, Finset.mem_singleton_self i⟩)
      (fun (j : {j // j ∈ ({i} : Finset ι)}) => Y j ω)) = Y i := by
    funext ω
    rfl
  have hright : (fun ω => (fun v : (j : {j // j ∈ Finset.univ.erase i}) → ℕ =>
      (∑ j, v j, if ∀ j, v j ≤ 2 * b then 1 else 0))
      (fun (j : {j // j ∈ Finset.univ.erase i}) => Y j ω)) =
      (fun ω => ((∑ j ∈ Finset.univ.erase i, Y j ω),
        if ∀ j ∈ Finset.univ.erase i, Y j ω ≤ 2 * b then 1 else 0)) := by
    funext ω
    dsimp only
    have hs : (∑ x : {j // j ∈ Finset.univ.erase i}, Y x ω) =
        ∑ j ∈ Finset.univ.erase i, Y j ω :=
      Finset.sum_coe_sort (Finset.univ.erase i) (fun j => Y j ω)
    have hc : (∀ x : {j // j ∈ Finset.univ.erase i}, Y x ω ≤ 2 * b) ↔
        ∀ j ∈ Finset.univ.erase i, Y j ω ≤ 2 * b := by
      simp only [Subtype.forall, Finset.mem_erase, Finset.mem_univ, and_true]
    simp only [hs, hc]
  rw [← hleft, ← hright]
  exact hc

/-- Exponential Markov bound for a sum of independent nonnegative integer variables after
capping every variable at `B`. Only a bound on the sum of the original first moments is needed. -/
theorem capped_sum_tail {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [DecidableEq ι] (Y : ι → Ω → ℕ)
    (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω => (Y i ω : ℝ)) μ)
    (hint : ∀ i, Integrable (fun ω => (Y i ω : ℝ)) μ)
    (s : Finset ι) {B target G : ℝ} (hB : 0 < B)
    (hG : ∑ i ∈ s, ∫ ω, (Y i ω : ℝ) ∂μ ≤ G) :
    μ.real {ω | target ≤ ∑ i ∈ s, min (Y i ω : ℝ) B} ≤
      Real.exp (-target / B + (Real.exp 1 - 1) * G / B) := by
  let Z : ι → Ω → ℝ := fun i ω => min (Y i ω : ℝ) B
  have hZ : ∀ i, Measurable (Z i) := fun i => by fun_prop
  have hZindep : iIndepFun Z μ := by
    have h := hindep.comp (fun _ x => min x B) (fun _ => measurable_id.min measurable_const)
    exact h.congr (fun i => Filter.Eventually.of_forall fun ω => rfl)
  have hexp (i : ι) : Integrable (fun ω => Real.exp (B⁻¹ * Z i ω)) μ := by
    apply Integrable.of_bound (by fun_prop) (Real.exp 1)
    filter_upwards with ω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      Real.exp (B⁻¹ * Z i ω) ≤ Real.exp (B⁻¹ * B) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right _ _)
          (inv_nonneg.mpr hB.le))
      _ = Real.exp 1 := by rw [inv_mul_cancel₀ hB.ne']
  have hsumint : Integrable (fun ω => Real.exp (B⁻¹ * (∑ i ∈ s, Z i) ω)) μ :=
    hZindep.integrable_exp_mul_sum hZ (fun i _ => hexp i)
  have hmean (i : ι) : mgf (Z i) μ B⁻¹ ≤
      1 + (Real.exp 1 - 1) / B * ∫ ω, (Y i ω : ℝ) ∂μ := mgf_capped_le (hY i) (hint i) hB
  have he : 0 ≤ Real.exp 1 - 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hmean0 (i : ι) : 0 ≤ ∫ ω, (Y i ω : ℝ) ∂μ :=
    integral_nonneg fun ω => Nat.cast_nonneg _
  have hmgf0 (i : ι) : 0 ≤ mgf (Z i) μ B⁻¹ :=
    integral_nonneg fun ω => (Real.exp_pos _).le
  have hprod : mgf (∑ i ∈ s, Z i) μ B⁻¹ ≤
      Real.exp ((Real.exp 1 - 1) / B * ∑ i ∈ s, ∫ ω, (Y i ω : ℝ) ∂μ) := by
    rw [hZindep.mgf_sum hZ]
    calc
      ∏ i ∈ s, mgf (Z i) μ B⁻¹ ≤
          ∏ i ∈ s, (1 + (Real.exp 1 - 1) / B * ∫ ω, (Y i ω : ℝ) ∂μ) :=
        Finset.prod_le_prod₀ (fun i _ => hmgf0 i) (fun i _ => hmean i)
      _ ≤ Real.exp (∑ i ∈ s, (Real.exp 1 - 1) / B * ∫ ω, (Y i ω : ℝ) ∂μ) :=
        Real.prod_one_add_le_exp_sum s (fun i => mul_nonneg (div_nonneg he hB.le) (hmean0 i))
      _ = Real.exp ((Real.exp 1 - 1) / B * ∑ i ∈ s, ∫ ω, (Y i ω : ℝ) ∂μ) := by
        rw [Finset.mul_sum]
  have hprod' : mgf (∑ i ∈ s, Z i) μ B⁻¹ ≤
      Real.exp ((Real.exp 1 - 1) / B * G) :=
    hprod.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hG (div_nonneg he hB.le)))
  have hcher := measure_ge_le_exp_mul_mgf (μ := μ) (X := ∑ i ∈ s, Z i)
    target (inv_nonneg.mpr hB.le) hsumint
  calc
    μ.real {ω | target ≤ ∑ i ∈ s, min (Y i ω : ℝ) B} =
        μ.real {ω | target ≤ (∑ i ∈ s, Z i) ω} := by
      congr 1
      ext ω
      simp only [Finset.sum_apply]
      rfl
    _ ≤ Real.exp (-B⁻¹ * target) * mgf (∑ i ∈ s, Z i) μ B⁻¹ := hcher
    _ ≤ Real.exp (-B⁻¹ * target) * Real.exp ((Real.exp 1 - 1) / B * G) :=
      mul_le_mul_of_nonneg_left hprod' (Real.exp_pos _).le
    _ = Real.exp (-target / B + (Real.exp 1 - 1) * G / B) := by
      rw [← Real.exp_add]
      congr 1
      field_simp


private lemma measureReal_marked_fiber_union_le {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℕ} {W : Ω → β}
    (hXW : IndepFun X W μ) (hX : Measurable X) (hW : Measurable W)
    {L : ℝ} (hL : 0 ≤ L) (u : Finset ℕ) (w : ℕ → β)
    (hw : ∀ k ∈ u, ∀ l ∈ u, w k = w l → k = l)
    (hlocal : ∀ k ∈ u, μ.real (X ⁻¹' {k}) ≤ L)
    {T : Set Ω} (hrest : (⋃ k ∈ u, W ⁻¹' {w k}) ⊆ T) :
    μ.real (⋃ k ∈ u, X ⁻¹' {k} ∩ W ⁻¹' {w k}) ≤ L * μ.real T := by
  have hdis : PairwiseDisjoint (↑u : Set ℕ) (fun k => X ⁻¹' {k} ∩ W ⁻¹' {w k}) := by
    intro k _ l _ hkl
    apply Set.disjoint_left.mpr
    rintro ω ⟨hk, -⟩ ⟨hl, -⟩
    exact hkl (hk.symm.trans hl)
  have hdisW : PairwiseDisjoint (↑u : Set ℕ) (fun k => W ⁻¹' {w k}) := by
    intro k _ l _ hkl
    apply Set.disjoint_left.mpr
    intro ω hk hl
    exact hkl (hw k ‹_› l ‹_› (hk.symm.trans hl))
  have hm (k : ℕ) (_ : k ∈ u) : MeasurableSet (X ⁻¹' {k} ∩ W ⁻¹' {w k}) :=
    (hX (measurableSet_singleton _)).inter (hW (measurableSet_singleton _))
  have hsumW : ∑ k ∈ u, μ.real (W ⁻¹' {w k}) ≤ μ.real T := by
    calc
      ∑ k ∈ u, μ.real (W ⁻¹' {w k}) = μ.real (⋃ k ∈ u, W ⁻¹' {w k}) := by
        rw [measureReal_def, measure_biUnion_finset hdisW
          (fun k _ => hW (measurableSet_singleton _)),
          ENNReal.toReal_sum (fun k _ => measure_ne_top _ _)]
        rfl
      _ ≤ μ.real T := measureReal_mono hrest (measure_ne_top _ _)
  have hsum : μ.real (⋃ k ∈ u, X ⁻¹' {k} ∩ W ⁻¹' {w k}) =
      ∑ k ∈ u, μ.real (X ⁻¹' {k}) * μ.real (W ⁻¹' {w k}) := by
    rw [measureReal_def, measure_biUnion_finset hdis hm,
      ENNReal.toReal_sum (fun k _ => measure_ne_top _ _)]
    apply Finset.sum_congr rfl
    intro k _
    rw [hXW.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _)
      (measurableSet_singleton _), ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  rw [hsum]
  calc
    ∑ k ∈ u, μ.real (X ⁻¹' {k}) * μ.real (W ⁻¹' {w k}) ≤
        ∑ k ∈ u, L * μ.real (W ⁻¹' {w k}) := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_right (hlocal k hk) measureReal_nonneg
    _ = L * ∑ k ∈ u, μ.real (W ⁻¹' {w k}) := by rw [Finset.mul_sum]
    _ ≤ L * μ.real T := mul_le_mul_of_nonneg_left hsumW hL

theorem dyadic_coordinate_bound {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [DecidableEq ι] [Fintype ι] (Y : ι → Ω → ℕ)
    (hY : ∀ i, Measurable (Y i)) (hindep : iIndepFun Y μ)
    (hint : ∀ i, Integrable (fun ω => (Y i ω : ℝ)) μ)
    {K : ℝ} (hK : 0 ≤ K) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hlocal : ∀ (i : ι) (k : ℕ), 1 ≤ k →
      μ.real (Y i ⁻¹' {k}) ≤ K * f i * (k : ℝ) ^ (-(5 / 2 : ℝ)))
    {G : ℝ} {b n : ℕ} (hb : 1 ≤ b) (hbn : 4 * b ≤ n)
    (i : ι) (hG : ∑ j ∈ Finset.univ.erase i, ∫ ω, (Y j ω : ℝ) ∂μ ≤ G) :
    μ.real {ω | (∑ j, Y j ω) = n ∧ b ≤ Y i ω ∧ Y i ω ≤ 2 * b ∧
        ∀ j ≠ i, Y j ω ≤ 2 * b} ≤
      K * f i * (b : ℝ) ^ (-(5 / 2 : ℝ)) *
        Real.exp (-((n - 2 * b : ℕ) : ℝ) / (2 * b) + (Real.exp 1 - 1) * G / (2 * b)) := by
  classical
  let Z : Ω → ℕ := fun ω => ∑ j ∈ Finset.univ.erase i, Y j ω
  let cap : Ω → ℕ := fun ω => if ∀ j ∈ Finset.univ.erase i, Y j ω ≤ 2 * b then 1 else 0
  let W : Ω → ℕ := fun ω => Nat.pair (Z ω) (cap ω)
  let T : Set Ω := {ω | n - 2 * b ≤ Z ω ∧ cap ω = 1}
  have hZ : Measurable Z := Finset.measurable_sum _ (fun j _ => hY j)
  have hcapset : MeasurableSet {ω | ∀ j ∈ Finset.univ.erase i, Y j ω ≤ 2 * b} := by
    have he : {ω | ∀ j ∈ Finset.univ.erase i, Y j ω ≤ 2 * b} =
        ⋂ j ∈ Finset.univ.erase i, Y j ⁻¹' Set.Iic (2 * b) := by ext; simp
    rw [he]
    exact Finset.measurableSet_biInter _ (fun j _ => hY j measurableSet_Iic)
  have hcap : Measurable cap := Measurable.ite hcapset measurable_const measurable_const
  have hW : Measurable W := by
    have hpair : Measurable (fun ω => ((Z ω, cap ω) : ℕ × ℕ)) := hZ.prod hcap
    have hp := (measurable_of_countable (fun z : ℕ × ℕ => Nat.pair z.1 z.2)).comp hpair
    change Measurable (fun ω => Nat.pair (Z ω) (cap ω))
    exact hp
  have hXW : IndepFun (Y i) W μ := by
    have h := independent_sum_and_cap Y hY hindep i b
    have hp := h.comp measurable_id (measurable_of_countable
      (fun z : ℕ × ℕ => Nat.pair z.1 z.2))
    exact hp.congr (Filter.Eventually.of_forall fun ω => rfl)
      (Filter.Eventually.of_forall fun ω => by simp [W, Z, cap])
  have hbR : (0 : ℝ) < b := by positivity
  let L : ℝ := K * f i * (b : ℝ) ^ (-(5 / 2 : ℝ))
  have hL : 0 ≤ L :=
    mul_nonneg (mul_nonneg hK (hf i)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hlocal' (k : ℕ) (hk : k ∈ Finset.Icc b (2 * b)) : μ.real (Y i ⁻¹' {k}) ≤ L := by
    have hk' := Finset.mem_Icc.mp hk
    have hk1 : 1 ≤ k := by omega
    have hkb : (b : ℝ) ≤ k := by exact_mod_cast hk'.1
    have hp : (k : ℝ) ^ (-(5 / 2 : ℝ)) ≤ (b : ℝ) ^ (-(5 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hbR hkb (by norm_num)
    exact (hlocal i k hk1).trans (mul_le_mul_of_nonneg_left hp (mul_nonneg hK (hf i)))
  have hrest : (⋃ k ∈ Finset.Icc b (2 * b), W ⁻¹' {Nat.pair (n - k) 1}) ⊆ T := by
    intro ω hω
    simp only [mem_iUnion] at hω
    obtain ⟨k, hk, hkval⟩ := hω
    have hk' := Finset.mem_Icc.mp hk
    have hp : Z ω = n - k ∧ cap ω = 1 := by
      exact Nat.pair_eq_pair.mp hkval
    exact ⟨by omega, hp.2⟩
  have hdecomp : {ω | (∑ j, Y j ω) = n ∧ b ≤ Y i ω ∧ Y i ω ≤ 2 * b ∧
      ∀ j ≠ i, Y j ω ≤ 2 * b} ⊆
      ⋃ k ∈ Finset.Icc b (2 * b), Y i ⁻¹' {k} ∩ W ⁻¹' {Nat.pair (n - k) 1} := by
    intro ω hω
    have htotal : (∑ j, Y j ω) = n := hω.1
    have hkn : Y i ω ≤ n := by
      have hle : Y i ω ≤ ∑ j, Y j ω := by
        simpa only [Finset.sum_apply] using
          Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => Nat.zero_le (Y j ω))
            (Finset.mem_univ i)
      omega
    have hZeq : Z ω = n - Y i ω := by
      have hs : (∑ j ∈ Finset.univ.erase i, Y j ω) + Y i ω = ∑ j, Y j ω :=
        Finset.sum_erase_add _ _ (Finset.mem_univ i)
      dsimp [Z]
      omega
    have hc : cap ω = 1 := by
      dsimp [cap]
      split_ifs with h
      · rfl
      · exact False.elim (h (fun j hj => hω.2.2.2 j (Finset.mem_erase.mp hj).1))
    simp only [mem_iUnion]
    exact ⟨Y i ω, by simp [hω.2.1, hω.2.2.1], by simp,
      by simp [W, hZeq, hc]⟩
  have hmarked := measureReal_marked_fiber_union_le hXW (hY i) hW hL
    (Finset.Icc b (2 * b)) (fun k => Nat.pair (n - k) 1)
    (fun k hk l hl h => by
      have hk' := Finset.mem_Icc.mp hk
      have hl' := Finset.mem_Icc.mp hl
      have he := (Nat.pair_eq_pair.mp h).1
      omega) hlocal' hrest
  have hmarked' : μ.real {ω | (∑ j, Y j ω) = n ∧ b ≤ Y i ω ∧ Y i ω ≤ 2 * b ∧
      ∀ j ≠ i, Y j ω ≤ 2 * b} ≤ L * μ.real T :=
    (measureReal_mono hdecomp (measure_ne_top _ _)).trans hmarked
  have hR : iIndepFun (fun i ω => (Y i ω : ℝ)) μ :=
    hindep.comp (fun _ => (fun n : ℕ => (n : ℝ))) (fun _ => by fun_prop)
  have htail0 := capped_sum_tail Y hY hR hint (Finset.univ.erase i)
    (B := 2 * (b : ℝ)) (target := ((n - 2 * b : ℕ) : ℝ)) (G := G)
    (by positivity) (by simpa using hG)
  have hTsub : T ⊆ {ω | ((n - 2 * b : ℕ) : ℝ) ≤
      ∑ j ∈ Finset.univ.erase i, min (Y j ω : ℝ) (2 * b)} := by
    intro ω hω
    have hc : ∀ j ∈ Finset.univ.erase i, Y j ω ≤ 2 * b := by
      by_cases h : ∀ j ∈ Finset.univ.erase i, Y j ω ≤ 2 * b
      · exact h
      · have hc0 : cap ω = 0 := by simp only [cap, h, ↓reduceIte]
        have hc1 : cap ω = 1 := hω.2
        rw [hc0] at hc1
        norm_num at hc1
    change ((n - 2 * b : ℕ) : ℝ) ≤ ∑ j ∈ Finset.univ.erase i, min (Y j ω : ℝ) (2 * b)
    rw [show (∑ j ∈ Finset.univ.erase i, min (Y j ω : ℝ) (2 * b)) =
        (Z ω : ℝ) by
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [min_eq_left (by exact_mod_cast hc j hj)]]
    exact_mod_cast hω.1
  have htail : μ.real T ≤ Real.exp
      (-((n - 2 * b : ℕ) : ℝ) / (2 * b) + (Real.exp 1 - 1) * G / (2 * b)) :=
    (measureReal_mono hTsub (measure_ne_top _ _)).trans htail0
  exact hmarked'.trans (mul_le_mul_of_nonneg_left htail hL)


end FillingsLargeDeviations
end StageB
end PlanarMapsGrowthFragmentations
