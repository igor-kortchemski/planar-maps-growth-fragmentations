/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.TailAtomlessCutInputs
public import PlanarMapsGrowthFragmentations.Limit.XiMarginal

/-!
# Atomlessness of the limiting tail supremum

The probabilistic part of Lemma B5.1: an independent continuous multiplicative factor removes
positive atoms from every cut tail, and the small-cut identification transfers this property to
the original tail supremum.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

universe u

namespace PlanarMapsGrowthFragmentations.TailAtomless

private theorem section_mul_exp_subset_singleton (δ y : ℝ) (hδ : 0 < δ) :
    {x | Real.exp (3 * x) * y = δ} ⊆ {Real.log (δ / y) / 3} := by
  intro x hx
  change Real.exp (3 * x) * y = δ at hx
  have hy : 0 < y := by
    by_contra hy
    have hy' : y ≤ 0 := le_of_not_gt hy
    have : Real.exp (3 * x) * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      (Real.exp_pos _).le hy'
    linarith
  have hexp : Real.exp (3 * x) = δ / y := (eq_div_iff hy.ne').2 hx
  have hlog := congrArg Real.log hexp
  rw [Real.log_exp] at hlog
  simp only [mem_singleton_iff]
  linarith

/-- An exponential of an independent atomless real random variable removes positive atoms from a
real product. -/
private theorem measure_mul_exp_singleton_eq_zero {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) (hind : IndepFun X Y μ)
    [NullSingletonClass (μ.map X)] {δ : ℝ} (hδ : 0 < δ) :
    μ {ω | Real.exp (3 * X ω) * Y ω = δ} = 0 := by
  let A : Set (ℝ × ℝ) := {p | Real.exp (3 * p.1) * p.2 = δ}
  have hA : MeasurableSet A := by
    change MeasurableSet {p : ℝ × ℝ | Real.exp (3 * p.1) * p.2 = δ}
    apply measurableSet_eq_fun
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).measurable.mul
        continuous_snd.measurable
    · exact measurable_const
  have hpair : AEMeasurable (fun ω => (X ω, Y ω)) μ := hX.prodMk hY
  have hpre : {ω | Real.exp (3 * X ω) * Y ω = δ} =
      (fun ω => (X ω, Y ω)) ⁻¹' A := rfl
  rw [hpre, ← Measure.map_apply_of_aemeasurable hpair hA, hind.map_prod_eq_prod_map_map hX hY,
    Measure.prod_apply_symm hA]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [] with y
  apply measure_mono_null (section_mul_exp_subset_singleton δ y hδ)
  exact measure_singleton _

private theorem measure_cutTail_singleton_eq_zero {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ}
    (hξ : IsDriving ξ μ) {γ : ℝ} {c : ℝ≥0} {k : ℕ}
    (h : RestartInputs μ ξ γ c k) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    μ {ω | h.cutTail n ω = ENNReal.ofReal δ} = 0 := by
  have hXi := hξ.isXi ([] : Ulam)
  let _ : NullSingletonClass (μ.map (fun ω => ξ ω [] (h.cutTime n))) :=
    Xi.noAtoms_time hXi (h.cutTime n) (h.cutTime_pos n)
  have hind : IndepFun (fun ω => ξ ω [] (h.cutTime n))
      (fun ω => (h.restartedTail n ω).toReal) μ :=
    (h.indep n).comp measurable_id ENNReal.measurable_toReal
  have hzero := measure_mul_exp_singleton_eq_zero
    (hXi.measurable (h.cutTime n)).aemeasurable
    (h.restartedTail_aemeasurable n).ennreal_toReal hind hδ
  rw [measure_eq_zero_iff_ae_notMem] at hzero ⊢
  filter_upwards [hzero, h.cutTail_eq n] with ω hω hcut_eq
  intro hcut
  apply hω
  have hreal := congrArg ENNReal.toReal (hcut_eq ▸ hcut)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal hδ.le] using hreal

/-- **Lemma B5.1, probabilistic conclusion.** Under the explicit restart interface, the limiting
cubic tail supremum has no atom at any positive real level. -/
theorem measure_tailSup_singleton_eq_zero {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ}
    (hξ : IsDriving ξ μ) {γ : ℝ} {c : ℝ≥0} {k : ℕ}
    (h : RestartInputs μ ξ γ c k) {δ : ℝ} (hδ : 0 < δ) :
    μ {ω | tailSup γ c ξ k ω = ENNReal.ofReal δ} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  have hcuts : ∀ᵐ ω ∂μ, ∀ n, h.cutTail n ω ≠ ENNReal.ofReal δ := by
    rw [ae_all_iff]
    intro n
    exact measure_eq_zero_iff_ae_notMem.1 (measure_cutTail_singleton_eq_zero hξ h n hδ)
  filter_upwards [hcuts, h.eventually_eq] with ω hω hevent
  intro htail
  have hpos : 0 < tailSup γ c ξ k ω := by
    rw [htail]
    exact ENNReal.ofReal_pos.mpr hδ
  obtain ⟨n, hn⟩ := (hevent hpos).exists
  exact hω n (hn.symm.trans htail)


/-- **Lemma B5.1** for the cell system of Theorem 1. Every positive real level is a null set for
its limiting cubic tail supremum. -/
theorem lemmaB5_1 {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ}
    (hξ : IsDriving ξ μ) {k : ℕ}
    {δ : ℝ} (hδ : 0 < δ) :
    μ {ω | tailSup (1 / 2) 1 ξ k ω = ENNReal.ofReal δ} = 0 :=
  measure_tailSup_singleton_eq_zero hξ (restartInputs hξ zero_lt_one k) hδ

end PlanarMapsGrowthFragmentations.TailAtomless
