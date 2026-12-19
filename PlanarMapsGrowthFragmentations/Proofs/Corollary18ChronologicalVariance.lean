/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary18ChronologicalCutoff

/-!
# Quadratic variation for chronologically selected peels

The bound depends on the number of retained peels rather than the number of steps of the
full exploration.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical ENNReal

namespace PlanarMapsGrowthFragmentations.Corollary18Node

open Lemma13Geometry PeelingD2 Proposition3Finite

/-- On any predictable event on which the selected perimeter is above b, the conditional
second moment of the centered increment is bounded by a constant times b to the power −3/2. -/
theorem integral_sq_centeredSelectedStep_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : PeelingAlgorithm), A.IsLayers → ∀ (p : ℕ), 1 ≤ p →
      ∀ (b : ℝ), 2 ≤ b → ∀ (S : ℕ → Set Triangulation),
        (∀ n, MeasurableSet[A.filtration n] (S n)) →
        (∀ n T, T ∈ S n → b < (selectedCycle A T n).length) →
        ∀ n : ℕ, (∫ T, centeredSelectedStep A S n T ^ 2 ∂boltzmann p) ≤
          C * b ^ (-(3 / 2) : ℝ) * (boltzmann p).real (S n) := by
  obtain ⟨C, hC, hCd⟩ := drift_secondMoment_bounds partitionFunction
  refine ⟨2 * C + 2 * C ^ 2, by positivity, ?_⟩
  intro A hA p hp b hb S hS hSlarge n
  let μ := boltzmann p
  let := boltzmannProbability p hp
  let m (T : Triangulation) := (selectedCycle A T n).length
  let j (T : Triangulation) := highCount (selectedCycle A T n)
  let X (T : Triangulation) := selectedIncrement A T n
  let Y (T : Triangulation) := selectedDrift A n T
  let Z (T : Triangulation) := secondMoment (m T) (j T)
  have hlarge (i T) (hT : T ∈ S i) : 3 ≤ (selectedCycle A T i).length := by
    exact_mod_cast hb.trans_lt (hSlarge i T hT)
  have hmS : MeasurableSet (S n) := A.filtration.le _ _ (hS n)
  have ha := ae_restrict_mem (μ := μ) hmS
  have hτ := isStoppingTime_const A.filtration n
  have hSs : MeasurableSet[hτ.measurableSpace] (S n) := by
    have he : hτ.measurableSpace = A.filtration n :=
      IsStoppingTime.measurableSpace_const A.filtration n
    exact he.symm ▸ (hS n)
  have heZ : (∫ T in S n, X T ^ 2 ∂μ) = ∫ T in S n, Z T ∂μ :=
    (setIntegral_selectedStep_moments A hA p hp hτ hSs
      (fun _ _ => WithTop.coe_ne_top) (hlarge n)).2
  have hX : AEStronglyMeasurable X (μ.restrict (S n)) := by
    have hg : Measurable (fun T => if 3 ≤ m T then X T else 0) :=
      (measurable_selectedIncrement_large A hA n).mono (A.filtration.le _) le_rfl
    have he : (fun T => if 3 ≤ m T then X T else 0) =ᵐ[μ.restrict (S n)] X :=
      ha.mono fun T hT => ite_eq_left (hlarge n T hT)
    exact hg.aestronglyMeasurable.congr he
  have hpair : Measurable (fun T => (m T, j T)) :=
    (measurable_selectedCount A hA n).mono (A.filtration.le _) le_rfl
  have hY : Measurable Y := by
    change Measurable ((fun z : ℕ × ℕ => drift z.1 z.2) ∘ fun T => (m T, j T))
    exact (measurable_of_countable _).comp hpair
  have hZ : Measurable Z := by
    change Measurable ((fun z : ℕ × ℕ => secondMoment z.1 z.2) ∘ fun T => (m T, j T))
    exact (measurable_of_countable _).comp hpair
  have hXs : ∀ᵐ T ∂μ.restrict (S n), |X T| ≤ 1 :=
    ha.mono fun T hT => abs_selectedIncrement_le_one hA (hlarge n T hT)
  have hYs : ∀ᵐ T ∂μ.restrict (S n), |Y T| ≤ 1 :=
    ha.mono fun T hT => abs_drift_le_one (hlarge n T hT) (highCount_le_perimeter _)
  have hbound (T : Triangulation) (hT : T ∈ S n) :
      Z T ≤ C * b ^ (-(3 / 2) : ℝ) ∧ Y T ^ 2 ≤ C ^ 2 * b ^ (-(3 / 2) : ℝ) := by
    have hb' : 0 < b := by linarith
    have hmb : b ≤ (m T : ℝ) := (hSlarge n T hT).le
    have h := hCd (m T) (j T) (hlarge n T hT) (highCount_le_perimeter _)
    refine ⟨h.2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hb' hmb (by norm_num)) hC.le), ?_⟩
    have hY' : |Y T| ≤ C / b := h.1.trans (div_le_div_of_nonneg_left hC.le hb' hmb)
    calc
      Y T ^ 2 = |Y T| ^ 2 := (sq_abs _).symm
      _ ≤ (C / b) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hY' _
      _ = C ^ 2 * b ^ (-(2 : ℝ)) := by
        rw [div_pow, div_eq_mul_inv, Real.rpow_neg hb'.le, Real.rpow_two]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (sq_nonneg _)
  have hXi : IntegrableOn (fun T => X T ^ 2) (S n) μ := Integrable.of_bound (hX.pow 2) 1
    (hXs.mono fun T hT => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, ← one_pow 2]
      exact pow_le_pow_left₀ (abs_nonneg _) hT _)
  have hYi : IntegrableOn (fun T => Y T ^ 2) (S n) μ :=
    Integrable.of_bound (hY.pow_const 2).aestronglyMeasurable 1
      (hYs.mono fun T hT => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, ← one_pow 2]
        exact pow_le_pow_left₀ (abs_nonneg _) hT _)
  have hZi : IntegrableOn Z (S n) μ := by
    refine Integrable.of_bound hZ.aestronglyMeasurable (C * b ^ (-(3 / 2) : ℝ)) ?_
    exact ha.mono fun T hT => by
      rw [Real.norm_eq_abs, abs_of_nonneg (secondMoment_nonneg (hlarge n T hT) _)]
      exact (hbound T hT).1
  have hXYi : IntegrableOn (fun T => (X T - Y T) ^ 2) (S n) μ :=
    Integrable.of_bound ((hX.sub hY.aestronglyMeasurable).pow 2) 4 (by
      filter_upwards [hXs, hYs] with T hx hy
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, show (4 : ℝ) = 2 ^ 2 by norm_num]
      apply pow_le_pow_left₀ (abs_nonneg _)
      linarith [abs_sub (X T) (Y T)])
  have he : (fun T => centeredSelectedStep A S n T ^ 2) =
      (S n).indicator (fun T => (X T - Y T) ^ 2) := by
    funext T
    by_cases hT : T ∈ S n <;> simp [centeredSelectedStep, hT, X, Y]
  rw [he, integral_indicator hmS]
  calc
    _ ≤ ∫ T in S n, 2 * X T ^ 2 + 2 * Y T ^ 2 ∂μ :=
      integral_mono hXYi ((hXi.const_mul 2).add (hYi.const_mul 2)) fun T => by
        nlinarith [sq_nonneg (X T + Y T)]
    _ = ∫ T in S n, 2 * Z T + 2 * Y T ^ 2 ∂μ := by
      rw [integral_add (hXi.const_mul 2) (hYi.const_mul 2),
        integral_add (hZi.const_mul 2) (hYi.const_mul 2)]
      simp only [integral_const_mul, heZ]
    _ ≤ ∫ _ in S n, (2 * C + 2 * C ^ 2) * b ^ (-(3 / 2) : ℝ) ∂μ := by
      apply integral_mono_ae ((hZi.const_mul 2).add (hYi.const_mul 2)) (integrable_const _)
      exact ha.mono fun T hT => by
        have h := add_le_add (mul_le_mul_of_nonneg_left (hbound T hT).1 zero_le_two)
          (mul_le_mul_of_nonneg_left (hbound T hT).2 zero_le_two)
        convert h using 1
        ring
    _ = _ := by
      rw [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_comm]
      rfl

end PlanarMapsGrowthFragmentations.Corollary18Node
