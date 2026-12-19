/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import PlanarMapsGrowthFragmentations.Paths.LawApprox
public import PlanarMapsGrowthFragmentations.Proofs.Lemma13Inputs

/-!
# Continuity and measurability of the reciprocal integral

The reciprocal integrand is bounded before entrance. The value at the entrance point has
no effect on the integral.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma13Geometry

/-- At every time strictly before lower entrance, the path exceeds the threshold. -/
theorem lt_value_before_entrance {ε : ℝ} {f : ℝ≥0 → ℝ} {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < lowerEntrance ε f) :
    ε < f t := by
  by_contra! h
  exact (not_le_of_gt ht) (iInf_le_of_le t (iInf_le _ h))

/-- The stopped reciprocal integral of a càdlàg path is continuous when the threshold is
positive, even if the entrance itself is a discontinuity. -/
theorem continuous_stoppedReciprocal_of_before {ε : ℝ} (hε : 0 < ε)
    {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (τ : ℝ≥0∞)
    (hbefore : ∀ t : ℝ≥0, (t : ℝ≥0∞) < τ → ε < f t) :
    Continuous (stoppedReciprocal f τ) := by
  let g (s : ℝ) := if (s.toNNReal : ℝ≥0∞) < τ then 1 / f s.toNNReal else 0
  have hmf : Measurable fun s : ℝ => f s.toNNReal :=
    CadlagPath.measurable_eval₂.comp
      ((measurable_const (a := (⟨f, hf⟩ : CadlagPath ℝ))).prodMk
        measurable_real_toNNReal)
  have hc : Continuous (fun s : ℝ => (s.toNNReal : ℝ≥0∞)) :=
    ENNReal.continuous_coe.comp continuous_real_toNNReal
  have hmg : Measurable g :=
    Measurable.ite (measurableSet_lt hc.measurable measurable_const) (measurable_const.div hmf)
      measurable_const
  have hg (s : ℝ) : ‖g s‖ ≤ 1 / ε := by
    by_cases h : (s.toNNReal : ℝ≥0∞) < τ
    · have hpos := hbefore _ h
      dsimp only [g]
      rw [ite_eq_left h, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg zero_le_one (hε.trans hpos).le)]
      exact one_div_le_one_div_of_le hε hpos.le
    · dsimp only [g]
      rw [ite_eq_right h, norm_zero]
      positivity
  have hi (a b : ℝ) : IntervalIntegrable g volume a b := by
    rw [intervalIntegrable_iff]
    apply Measure.integrableOn_of_bounded ?_ hmg.aestronglyMeasurable (ae_of_all _ hg)
    exact (measure_Ioc_lt_top).ne
  have hmin : Continuous fun t : ℝ≥0 => (min (t : ℝ≥0∞) τ).toReal := by
    apply ENNReal.continuousOn_toReal.comp_continuous (ENNReal.continuous_coe.min continuous_const)
    intro t
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
  have hcont := (intervalIntegral.continuous_primitive hi 0).comp hmin
  convert hcont using 1
  ext t
  apply intervalIntegral.integral_congr_Ioo_of_le ENNReal.toReal_nonneg
  intro s hs
  have hfin : min (t : ℝ≥0∞) τ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
  have hlt : (s.toNNReal : ℝ≥0∞) < min (t : ℝ≥0∞) τ := by
    refine (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hfin).mp ?_
    simpa [Real.toNNReal_of_nonneg hs.1.le] using hs.2
  dsimp only [g]
  rw [ite_eq_left (hlt.trans_le (min_le_right _ _))]

/-- The reciprocal integral stopped at lower entrance is continuous. -/
theorem continuous_stoppedReciprocal {ε : ℝ} (hε : 0 < ε) {f : ℝ≥0 → ℝ} (hf : IsCadlag f) :
    Continuous (stoppedReciprocal f (lowerEntrance ε f)) :=
  continuous_stoppedReciprocal_of_before hε hf _ fun _ ht => lt_value_before_entrance ht

/-- Joint evaluation of the stopped integral is measurable in the path, the mark, and the
evaluation time. -/
theorem measurable_stoppedReciprocal :
    Measurable fun p : (CadlagPath ℝ × ℝ≥0∞) × ℝ≥0 =>
      stoppedReciprocal p.1.1 p.1.2 p.2 := by
  let b (p : (CadlagPath ℝ × ℝ≥0∞) × ℝ≥0) := (min (p.2 : ℝ≥0∞) p.1.2).toReal
  have hbm : Measurable b :=
    ENNReal.measurable_toReal.comp ((ENNReal.continuous_coe.measurable.comp measurable_snd).min
      (measurable_snd.comp measurable_fst))
  let C := (CadlagPath ℝ × ℝ≥0∞) × ℝ≥0
  let S : Set (C × ℝ) := {q | 0 < q.2 ∧ q.2 ≤ b q.1}
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (hbm.comp measurable_fst))
  let F (q : C × ℝ) := 1 / q.1.1.1 q.2.toNNReal
  have hF : Measurable F := measurable_const.div
    (CadlagPath.measurable_eval₂.comp
      (((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk
        (measurable_real_toNNReal.comp measurable_snd)))
  have he := (hF.indicator hS).stronglyMeasurable.integral_prod_right' (ν := volume)
  convert he.measurable using 1
  ext p
  rw [stoppedReciprocal, intervalIntegral.integral_of_le ENNReal.toReal_nonneg,
    ← integral_indicator measurableSet_Ioc]
  congr 1

end Lemma13Geometry
end PlanarMapsGrowthFragmentations
