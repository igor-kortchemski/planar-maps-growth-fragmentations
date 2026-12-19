/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Uniqueness from smooth tests of the jump mark
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace PlanarMapsGrowthFragmentations.Xi

private theorem eq_of_nnreal_product_tests {A : Type*} [TopologicalSpace A]
    [HasOuterApproxClosed A] [MeasurableSpace A] [BorelSpace A]
    {M N : Measure (A × ℝ)} [IsFiniteMeasure M]
    (he : ∀ (F : A →ᵇ ℝ≥0) (g : ℝ →ᵇ ℝ≥0),
      ∫⁻ p, ((F p.1 : ℝ≥0∞) * (g p.2 : ℝ≥0∞)) ∂M =
        ∫⁻ p, ((F p.1 : ℝ≥0∞) * (g p.2 : ℝ≥0∞)) ∂N) : M = N := by
  let e : (A × ℝ) ≃ᵐ ((Unit → A) × (Unit → ℝ)) :=
    .symm (.prodCongr (.funUnique Unit A) (.funUnique Unit ℝ))
  rw [← e.map_measurableEquiv_injective.eq_iff]
  apply Measure.ext_of_lintegral_prod_mul_prod_boundedContinuousFunction
  intro F g
  rw [lintegral_map_equiv, lintegral_map_equiv]
  simp only [Finset.univ_unique, Finset.prod_singleton]
  change (∫⁻ p : A × ℝ, ((F ()) p.1 : ℝ≥0∞) * ((g ()) p.2 : ℝ≥0∞) ∂M) =
      ∫⁻ p : A × ℝ, ((F ()) p.1 : ℝ≥0∞) * ((g ()) p.2 : ℝ≥0∞) ∂N
  exact he (F ()) (g ())

/-- Smooth compactly supported mark tests determine the finite measures obtained by weighting
with a smooth nonnegative cutoff. -/
theorem withDensity_eq_of_smooth_product_tests {A : Type*} [TopologicalSpace A]
    [HasOuterApproxClosed A] [MeasurableSpace A] [BorelSpace A]
    {M N : Measure (A × ℝ)} {b : ℝ → ℝ}
    (hb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b) (hbc : HasCompactSupport b)
    (hbz : b =ᶠ[𝓝 0] 0) (hbn : ∀ z, 0 ≤ b z)
    (hfin : (∫⁻ p, ENNReal.ofReal (b p.2) ∂M) ≠ ∞)
    (he : ∀ (F : A →ᵇ ℝ≥0) (g : ℝ → ℝ),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g → HasCompactSupport g → g =ᶠ[𝓝 0] 0 →
      (∀ z, 0 ≤ g z) →
      ∫⁻ p, ((F p.1 : ℝ≥0∞) * ENNReal.ofReal (g p.2)) ∂M =
        ∫⁻ p, ((F p.1 : ℝ≥0∞) * ENNReal.ofReal (g p.2)) ∂N) :
    M.withDensity (fun p => ENNReal.ofReal (b p.2)) =
      N.withDensity (fun p => ENNReal.ofReal (b p.2)) := by
  classical
  let w (p : A × ℝ) := ENNReal.ofReal (b p.2)
  have hw : Measurable w := (hb.continuous.measurable.comp measurable_snd).ennreal_ofReal
  let P := M.withDensity w
  let Q := N.withDensity w
  have hmass : (∫⁻ p, w p ∂M) = ∫⁻ p, w p ∂N := by simpa [w] using he 1 b hb hbc hbz hbn
  let : IsFiniteMeasure P := isFiniteMeasure_withDensity hfin
  let : IsFiniteMeasure Q := isFiniteMeasure_withDensity (hmass ▸ hfin)
  change P = Q
  apply eq_of_nnreal_product_tests
  intro F g
  let ε (n : ℕ) : ℝ := 1 / (n + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε₁ (n : ℕ) : ε n ≤ 1 := by
    dsimp [ε]
    rw [div_le_one (by positivity)]
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let r (z : ℝ) := Real.sqrt (g z : ℝ)
  have hr : Continuous r := Real.continuous_sqrt.comp (NNReal.continuous_coe.comp g.continuous)
  choose a ha hclose _ using fun n =>
    hr.exists_contDiff_approx ⊤ (ε := fun _ => ε n) continuous_const (fun _ => hε n)
  have halim (z : ℝ) : Tendsto (fun n => a n z) atTop (𝓝 (r z)) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun n => (hclose n z).le) hεlim)
  let G (n : ℕ) (p : A × ℝ) := (F p.1 : ℝ≥0∞) * ENNReal.ofReal (a n p.2 ^ 2)
  have hG (n : ℕ) : Measurable (G n) :=
    (F.continuous.measurable.comp measurable_fst).coe_nnreal_ennreal.mul
      (((ha n).continuous.measurable.comp measurable_snd).pow_const _).ennreal_ofReal
  have hlim (p : A × ℝ) : Tendsto (fun n => G n p) atTop
      (𝓝 ((F p.1 : ℝ≥0∞) * (g p.2 : ℝ≥0∞))) := by
    have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((halim p.2).pow 2)
    have hsq : r p.2 ^ 2 = (g p.2 : ℝ) := Real.sq_sqrt (g p.2).2
    simpa [G, Function.comp_def, hsq] using
      ENNReal.Tendsto.const_mul (a := (F p.1 : ℝ≥0∞)) hh (Or.inr ENNReal.coe_ne_top)
  let gR := g.comp ((↑) : ℝ≥0 → ℝ) NNReal.isometry_coe.lipschitzWith
  let FR := F.comp ((↑) : ℝ≥0 → ℝ) NNReal.isometry_coe.lipschitzWith
  let C := ENNReal.ofReal ‖FR‖ * ENNReal.ofReal ((Real.sqrt ‖gR‖ + 1) ^ 2)
  have hbound (n : ℕ) (p : A × ℝ) : G n p ≤ C := by
    have hh : ‖a n p.2‖ ≤ Real.sqrt ‖gR‖ + 1 := by
      calc
        ‖a n p.2‖ ≤ dist (a n p.2) (r p.2) + ‖r p.2‖ := by
          simpa only [dist_zero_right] using dist_triangle (a n p.2) (r p.2) 0
        _ ≤ 1 + Real.sqrt ‖gR‖ := add_le_add ((hclose n p.2).le.trans (hε₁ n))
          (by
            change |Real.sqrt (g p.2 : ℝ)| ≤ _
            rw [abs_of_nonneg (Real.sqrt_nonneg _)]
            apply Real.sqrt_le_sqrt
            exact (le_abs_self _).trans (gR.norm_coe_le_norm _))
        _ = _ := add_comm _ _
    apply mul_le_mul'
    · rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (FR.norm_coe_le_norm _))
    · apply ENNReal.ofReal_le_ofReal
      rw [← sq_abs (a n p.2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hh 2
  have hdomFin (R : Measure (A × ℝ)) [IsFiniteMeasure R] :
      ∫⁻ _ : A × ℝ, C ∂R ≠ ∞ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (measure_ne_top _ _)
  have hP := tendsto_lintegral_of_dominated_convergence (μ := P) (fun _ => C)
    hG (fun n => ae_of_all _ (hbound n)) (hdomFin P) (ae_of_all _ hlim)
  have hQ := tendsto_lintegral_of_dominated_convergence (μ := Q) (fun _ => C)
    hG (fun n => ae_of_all _ (hbound n)) (hdomFin Q) (ae_of_all _ hlim)
  apply tendsto_nhds_unique hP
  refine hQ.congr fun n => ?_
  have hbn' (z : ℝ) : 0 ≤ b z * a n z ^ 2 := mul_nonneg (hbn _) (sq_nonneg _)
  have htest := he F (fun z => b z * a n z ^ 2) (hb.mul ((ha n).pow 2)) hbc.mul_right
    (by filter_upwards [hbz] with x hx; simp [show b x = 0 from hx]) hbn'
  rw [lintegral_withDensity_eq_lintegral_mul _ hw (hG n),
    lintegral_withDensity_eq_lintegral_mul _ hw (hG n)]
  simpa only [w, G, ENNReal.ofReal_mul (hbn _), Pi.mul_apply, mul_left_comm, mul_comm, mul_assoc]
    using htest.symm

end PlanarMapsGrowthFragmentations.Xi
