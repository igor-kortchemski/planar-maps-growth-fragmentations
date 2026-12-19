/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.Martingale.OptionalStopping

/-!
# Orthogonality and a maximal estimate for bounded martingale differences
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma13Geometry

section Martingale

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω)} {M : ℕ → Ω → ℝ}

private theorem integral_old_mul_increment (hM : Martingale M ℱ μ) (n : ℕ)
    (C : ℝ) (hC : ∀ᵐ ω ∂μ, ‖M n ω‖ ≤ C) :
    (∫ ω, M n ω * (M (n + 1) ω - M n ω) ∂μ) = 0 := by
  let D := fun ω => M (n + 1) ω - M n ω
  have hd : Integrable D μ := (hM.integrable (n + 1)).sub (hM.integrable n)
  have hc : μ[D | ℱ n] =ᵐ[μ] 0 := by
    have h := condExp_sub (hM.integrable (n + 1)) (hM.integrable n) (ℱ n)
    filter_upwards [h, hM.condExp_ae_eq (Nat.le_succ n)] with ω he hω
    change μ[M (n + 1) - M n | ℱ n] ω = 0
    rw [he, Pi.sub_apply, hω,
      condExp_of_stronglyMeasurable (ℱ.le n) (hM.stronglyMeasurable n) (hM.integrable n)]
    exact sub_self _
  have h := condExp_stronglyMeasurable_mul_of_bound (ℱ.le n) (hM.stronglyMeasurable n) hd C hC
  have hzero : μ[(M n * D : Ω → ℝ) | ℱ n] =ᵐ[μ] 0 := by
    filter_upwards [h, hc] with ω h₁ h₂
    simp [h₁, h₂]
  change ∫ ω, (M n * D) ω ∂μ = 0
  rw [← integral_condExp (ℱ.le n), integral_congr_ae hzero, Pi.zero_def, integral_zero]

/-- The expected square of a bounded martingale started at zero is the sum of its
increment second moments. The bound can depend on the deterministic index. -/
theorem integral_sq_martingale_eq_sum (hM : Martingale M ℱ μ) (h0 : M 0 = 0)
    (hbound : ∀ n, ∃ C : ℝ, ∀ ω, |M n ω| ≤ C) (N : ℕ) :
    (∫ ω, M N ω ^ 2 ∂μ) =
      ∑ i ∈ Finset.range N, ∫ ω, (M (i + 1) ω - M i ω) ^ 2 ∂μ := by
  have hint (n : ℕ) : Integrable (fun ω => M n ω ^ 2) μ := by
    obtain ⟨C, hC⟩ := hbound n
    exact Integrable.of_bound ((hM.stronglyMeasurable n).measurable.mono (ℱ.le n) le_rfl
      |>.pow_const 2).aestronglyMeasurable (C ^ 2) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hC ω) 2)
  induction N with
  | zero => simp [h0]
  | succ n ih =>
    let D := fun ω => M (n + 1) ω - M n ω
    have hd : Integrable D μ := (hM.integrable (n + 1)).sub (hM.integrable n)
    obtain ⟨C, hC⟩ := hbound n
    obtain ⟨C', hC'⟩ := hbound (n + 1)
    have hDb (ω : Ω) : |D ω| ≤ C' + C :=
      (abs_sub _ _).trans (add_le_add (hC' ω) (hC ω))
    have hDs : Integrable (fun ω => D ω ^ 2) μ :=
      Integrable.of_bound ((hd.aestronglyMeasurable.mul hd.aestronglyMeasurable).congr
        (ae_of_all _ fun ω => (pow_two (D ω)).symm)) ((C' + C) ^ 2)
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hDb ω) 2)
    have hproduct : Integrable (fun ω => M n ω * D ω) μ :=
      Integrable.of_bound ((hM.integrable n).aestronglyMeasurable.mul hd.aestronglyMeasurable)
        (C * (C' + C)) (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hC ω) (hDb ω) (abs_nonneg _) ((abs_nonneg _).trans (hC ω)))
    have he (ω : Ω) : M (n + 1) ω ^ 2 = M n ω ^ 2 + 2 * (M n ω * D ω) + D ω ^ 2 := by
      dsimp [D]
      ring
    simp_rw [he]
    rw [integral_add (f := fun ω => M n ω ^ 2 + 2 * (M n ω * D ω))
      (g := fun ω => D ω ^ 2) ((hint n).add (hproduct.const_mul 2)) hDs,
      integral_add (f := fun ω => M n ω ^ 2) (g := fun ω => 2 * (M n ω * D ω))
        (hint n) (hproduct.const_mul 2), integral_const_mul,
      integral_old_mul_increment hM n C
        (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hC ω),
      mul_zero, add_zero, ih, Finset.sum_range_succ]

/-- A finite-horizon martingale maximum is bounded by the terminal first absolute moment. -/
theorem measure_martingale_max_le (hM : Martingale M ℱ μ) (N : ℕ) {r : ℝ} (hr : 0 < r) :
    μ {ω | ∃ i ≤ N, r ≤ |M i ω|} ≤
      ENNReal.ofReal ((∫ ω, |M N ω| ∂μ) / r) := by
  let c : ℝ≥0 := ⟨r, hr.le⟩
  let D := fun i ω => |M i ω|
  have hD : Submartingale D ℱ μ := by
    have hh := hM.submartingale.sup hM.neg.submartingale
    convert hh using 1
    ext i ω
    exact abs_eq_max_neg
  have hn : 0 ≤ D := fun _ _ => abs_nonneg _
  let S := {ω | (c : ℝ) ≤ (Finset.range (N + 1)).sup'
    Finset.nonempty_range_add_one fun i => D i ω}
  have he : {ω | ∃ i ≤ N, r ≤ |M i ω|} = S := by
    ext ω
    change (∃ i ≤ N, r ≤ |M i ω|) ↔
      r ≤ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun i => |M i ω|)
    simp [Finset.le_sup'_iff]
  have hle : (∫ ω in S, D N ω ∂μ) ≤ ∫ ω, D N ω ∂μ := by
    apply setIntegral_le_integral (hD.integrable N)
    exact ae_of_all _ (fun ω => abs_nonneg _)
  have h := (maximal_ineq hD hn (ε := c) N).trans (ENNReal.ofReal_le_ofReal hle)
  rw [he, ENNReal.ofReal_div_of_pos hr]
  apply (ENNReal.le_div_iff_mul_le (by exact Or.inl (by positivity))
    (by exact Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [mul_comm]
  rw [show ENNReal.ofReal r = (c : ℝ≥0∞) from @ENNReal.ofReal_coe_nnreal c]
  exact h

end Martingale

end Lemma13Geometry
end PlanarMapsGrowthFragmentations
