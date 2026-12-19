/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma13Orthogonality
public import Mathlib.Probability.CondVar

/-!
# A finite-block estimate for a martingale with bounded differences
-/

@[expose] public section

open MeasureTheory Set Finset ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma13Geometry

/-- The maximum absolute value over a finite horizon, including the endpoints. -/
noncomputable def blockMaximum {Ω : Type*} (X : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  (range (N + 1)).sup' nonempty_range_add_one fun i => |X i ω|

theorem le_blockMaximum {Ω : Type*} (X : ℕ → Ω → ℝ) {i N : ℕ} (hi : i ≤ N) (ω : Ω) :
    |X i ω| ≤ blockMaximum X N ω :=
  le_sup' (fun k => |X k ω|) (mem_range.mpr (Nat.lt_succ_of_le hi))

theorem measurable_blockMaximum {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (N : ℕ) : Measurable (blockMaximum X N) :=
  measurable_range_sup'' fun i _ => continuous_abs.measurable.comp (hX i)

theorem blockMaximum_nonneg {Ω : Type*} (X : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    0 ≤ blockMaximum X N ω :=
  (abs_nonneg _).trans (le_blockMaximum X (Nat.zero_le N) ω)

/-- The maximum of finitely many integrable absolute values is integrable. -/
theorem integrable_blockMaximum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hI : ∀ i, Integrable (X i) μ)
    (N : ℕ) : Integrable (blockMaximum X N) μ := by
  apply (integrable_finsetSum (range (N + 1)) (fun i _ => (hI i).abs)).mono'
    (measurable_blockMaximum hX N).aestronglyMeasurable
  apply ae_of_all
  intro ω
  rw [Real.norm_eq_abs, abs_of_nonneg (blockMaximum_nonneg X N ω)]
  apply sup'_le
  intro i hi
  exact single_le_sum (f := fun j => |X j ω|) (fun j _ => abs_nonneg _) hi

private theorem martingale_sq_submartingale {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω)}
    {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ)
    (hL : ∀ i, MemLp (X i) 2 μ) : Submartingale (fun i ω => X i ω ^ 2) ℱ μ := by
  refine ⟨fun i => (hX.stronglyMeasurable i).pow _, ?_, fun i => (hL i).integrable_sq⟩
  intro i j hij
  have hnon : 0 ≤ᵐ[μ] condVar (ℱ i) (X j) μ :=
    condExp_nonneg (ae_of_all _ fun ω => sq_nonneg _)
  filter_upwards [condVar_ae_eq_condExp_sq_sub_sq_condExp (ℱ.le i) (hL j),
    hX.condExp_ae_eq hij, hnon] with ω he hj hn
  change (0 : ℝ) ≤ condVar (ℱ i) (X j) μ ω at hn
  simp only [Pi.sub_apply, Pi.pow_apply] at he
  rw [hj] at he
  change X i ω ^ 2 ≤ μ[(X j) ^ 2 | ℱ i] ω
  linarith

/-- When differences are bounded by `D`, the maximum on a block of length `N` has expectation
at most `δ N + D³ / δ²`. This form suffices for sublinear expected oscillation. -/
theorem integral_blockMaximum_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω)}
    {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ) (h0 : X 0 = 0)
    {D : ℝ} (hD : 0 ≤ D) (hstep : ∀ i ω, |X (i + 1) ω - X i ω| ≤ D)
    {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ) :
    (∫ ω, blockMaximum X N ω ∂μ) ≤ δ * N + D ^ 3 / δ ^ 2 := by
  have hb (i : ℕ) (ω : Ω) : |X i ω| ≤ D * i := by
    induction i with
    | zero => simp [h0]
    | succ i ih =>
      calc
        _ = |(X (i + 1) ω - X i ω) + X i ω| := by rw [sub_add_cancel]
        _ ≤ D + D * i := (abs_add_le ..).trans (add_le_add (hstep i ω) ih)
        _ = _ := by push_cast; ring
  have hme (i : ℕ) : Measurable (X i) := (hX.stronglyMeasurable i).measurable.le (ℱ.le i)
  have hL (i : ℕ) : MemLp (X i) 2 μ := MemLp.of_bound (hme i).aestronglyMeasurable (D * i)
    (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hb i ω)
  have hsq := martingale_sq_submartingale hX hL
  have hterm : (∫ ω, X N ω ^ 2 ∂μ) ≤ (N : ℝ) * D ^ 2 := by
    rw [integral_sq_martingale_eq_sum hX h0 (fun i => ⟨_, hb i⟩)]
    calc
      _ ≤ ∑ _i ∈ range N, D ^ 2 := by
        apply sum_le_sum
        intro i _
        have hi : Integrable (fun ω => (X (i + 1) ω - X i ω) ^ 2) μ :=
          ((hL (i + 1)).sub (hL i)).integrable_sq
        simpa using integral_mono hi (integrable_const (D ^ 2)) (fun ω => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hstep i ω) _)
      _ = _ := by simp [nsmul_eq_mul]
  let r := δ * (N : ℝ)
  have hr : 0 < r := by dsimp [r]; positivity
  let S := {ω | r ≤ blockMaximum X N ω}
  have hS : MeasurableSet S := measurableSet_le measurable_const (measurable_blockMaximum hme N)
  let c : ℝ≥0 := ⟨r ^ 2, sq_nonneg _⟩
  have hsub : S ⊆ {ω | (c : ℝ) ≤ (range (N + 1)).sup' nonempty_range_add_one
      fun i => X i ω ^ 2} := by
    intro ω hω
    change r ≤ (range (N + 1)).sup' nonempty_range_add_one (fun i => |X i ω|) at hω
    obtain ⟨i, hi, hri⟩ := (le_sup'_iff nonempty_range_add_one).mp hω
    exact (pow_le_pow_left₀ hr.le hri 2).trans
      (by rw [sq_abs]; exact le_sup' (fun k => X k ω ^ 2) hi)
  have hprob : (c : ℝ≥0∞) * μ S ≤ ENNReal.ofReal ((N : ℝ) * D ^ 2) := by
    refine (mul_le_mul_right (measure_mono hsub) _).trans
      ((maximal_ineq hsq (fun _ _ => sq_nonneg _) (ε := c) N).trans ?_)
    apply ENNReal.ofReal_le_ofReal
    exact (setIntegral_le_integral (hsq.integrable N)
      (ae_of_all _ fun ω => sq_nonneg _)).trans hterm
  have hprob' : r ^ 2 * μ.real S ≤ N * D ^ 2 := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hprob
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (by positivity)] at hh
  have hmax (ω : Ω) : blockMaximum X N ω ≤ D * N := by
    apply sup'_le
    intro i hi
    exact (hb i ω).trans (mul_le_mul_of_nonneg_left (by
      exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)) hD)
  have hI : Integrable (blockMaximum X N) μ := Integrable.of_bound
    (measurable_blockMaximum hme N).aestronglyMeasurable (D * N)
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (blockMaximum_nonneg X N ω)]
      exact hmax ω)
  have hcast : 0 < (N : ℝ) := by exact_mod_cast hN
  calc
    _ ≤ ∫ ω, r + S.indicator (fun _ => D * (N : ℝ)) ω ∂μ := by
      apply integral_mono hI ((integrable_const r).add ((integrable_const _).indicator hS))
      intro ω
      change blockMaximum X N ω ≤ r + S.indicator (fun _ => D * (N : ℝ)) ω
      by_cases hw : ω ∈ S
      · simpa only [indicator_of_mem hw] using (hmax ω).trans (le_add_of_nonneg_left hr.le)
      · have hlt : blockMaximum X N ω < r := lt_of_not_ge hw
        simpa [hw] using hlt.le
    _ = r + μ.real S * (D * N) := by
      rw [integral_add (integrable_const r) ((integrable_const _).indicator hS),
        integral_indicator hS, integral_const, integral_const, probReal_univ, one_smul,
        smul_eq_mul, Measure.real, Measure.restrict_apply_univ]
      rfl
    _ ≤ _ := by
      have hh : μ.real S ≤ (N : ℝ) * D ^ 2 / r ^ 2 :=
        (le_div_iff₀ (sq_pos_of_pos hr)).mpr (by rwa [mul_comm])
      have hmul := mul_le_mul_of_nonneg_right hh (mul_nonneg hD hcast.le)
      have he : ((N : ℝ) * D ^ 2 / r ^ 2) * (D * N) = D ^ 3 / δ ^ 2 := by
        dsimp [r]
        field_simp
      rw [he] at hmul
      exact add_le_add_right hmul r

end Lemma13Geometry
end PlanarMapsGrowthFragmentations
