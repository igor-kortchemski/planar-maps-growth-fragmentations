/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma13Convergence
public import PlanarMapsGrowthFragmentations.Proofs.Lemma13EntranceMeasurable

/-!
# Continuous mapping with the measurable entrance representative
-/

@[expose] public section

open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma13Geometry

/-- At a strict passage path, the rational entrance and stopped-integral coordinates converge
jointly with the perimeter path. -/
theorem j1Tendsto_rationalStopped {ε : ℝ} (hε : 0 < ε)
    {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ}
    (hf : ∀ n, IsCadlag (f n)) (hg : IsCadlag g) (hp : StrictPassage ε g)
    (hJ : J1Tendsto f g) :
    J1Tendsto (fun n t => (f n t,
      (aTri : ℝ) * stoppedReciprocal (f n) (rationalEntrance ε (f n)) t))
      (fun t => (g t, (aTri : ℝ) * stoppedReciprocal g (rationalEntrance ε g) t)) ∧
    Tendsto (fun n => rationalEntrance ε (f n)) atTop (𝓝 (rationalEntrance ε g)) := by
  have he := rationalEntrance_eq_of_strictPassage hg hp
  have hτ := tendsto_rationalEntrance hf hg hp hJ
  rw [he]
  refine ⟨j1Tendsto_pair_of_uniformOn hJ
    (continuous_const.mul (continuous_stoppedReciprocal hε hg)) (fun T => ?_), hτ⟩
  have before {q : ℝ≥0 → ℝ} {τ : ℝ≥0∞} (hτ : τ ≤ lowerEntrance ε q)
      {t : ℝ≥0} (ht : t < τ.toNNReal) : ε < q t := by
    by_contra! h
    have hh : lowerEntrance ε q ≤ (t : ℝ≥0∞) := iInf_le_of_le t (iInf_le _ h)
    exact (not_le_of_gt ht) (ENNReal.toNNReal_mono ENNReal.coe_ne_top (hτ.trans hh))
  have hi := K11StoppedIntegral.tendstoUniformlyOn_stoppedIntegral hε hf hg hJ
    ((ENNReal.tendsto_toNNReal hp.1).comp hτ)
    (fun n _ ht => before (rationalEntrance_le_lowerEntrance (hf n).isRightContinuous) ht)
    (fun _ ht => before (τ := lowerEntrance ε g) le_rfl ht) T
  have hi' : TendstoUniformlyOn
      (fun n => stoppedReciprocal (f n) (rationalEntrance ε (f n)))
      (stoppedReciprocal g (lowerEntrance ε g)) atTop (Iic T) := by
    rw [show stoppedReciprocal g (lowerEntrance ε g) = _ from
      funext (stoppedReciprocal_of_finite g hp.1)]
    refine hi.congr ?_
    have hfin := hτ.eventually (gt_mem_nhds (lt_top_iff_ne_top.mpr hp.1))
    filter_upwards [hfin] with n hn t _
    exact (stoppedReciprocal_of_finite (f n) hn.ne t).symm
  rw [Metric.tendstoUniformlyOn_iff] at hi' ⊢
  intro η hη
  let C := (aTri : ℝ)
  have hC : 0 ≤ C := NNReal.coe_nonneg _
  filter_upwards [hi' (η / (C + 1)) (div_pos hη (by positivity))] with n hn t ht
  have hd := hn t ht
  rw [Real.dist_eq] at hd ⊢
  rw [← mul_sub, abs_mul, abs_of_nonneg hC]
  calc
    _ ≤ (C + 1) * |stoppedReciprocal g (lowerEntrance ε g) t -
        stoppedReciprocal (f n) (rationalEntrance ε (f n)) t| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (C + 1) * (η / (C + 1)) := mul_lt_mul_of_pos_left hd (by positivity)
    _ = η := by field_simp

section Law

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω' : Type*} [MeasurableSpace Ω']
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
  {ν : Measure Ω'} [IsProbabilityMeasure ν]
  {Y : ∀ n, Ω n → ℝ≥0 → ℝ} {Z : Ω' → ℝ≥0 → ℝ}

-- Keep the rational entrance definition folded when composing measurable maps.
set_option maxHeartbeats 800000 in
private theorem measurable_rationalStopped (ε : ℝ) :
    Measurable fun f : CadlagPath ℝ =>
      ((fun t => (f t, (aTri : ℝ) * stoppedReciprocal f (rationalEntrance ε f) t)),
        rationalEntrance ε f) := by
  let τ : CadlagPath ℝ → ℝ≥0∞ := fun f => rationalEntrance ε f
  have ht : Measurable τ := measurable_rationalEntrance ε
  have hm (t : ℝ≥0) : Measurable fun f : CadlagPath ℝ => stoppedReciprocal f (τ f) t := by
    let j : CadlagPath ℝ → (CadlagPath ℝ × ℝ≥0∞) × ℝ≥0 := fun f => ((f, τ f), t)
    have harg : Measurable j := (measurable_id.prodMk ht).prodMk (measurable_const (a := t))
    have hj := measurable_stoppedReciprocal.comp harg
    exact hj
  have hy : Measurable (fun (f : CadlagPath ℝ) (t : ℝ≥0) =>
      (f t, (aTri : ℝ) * stoppedReciprocal f (τ f) t)) := by
    apply Measurable.of_eval
    intro t
    have hc : Measurable fun f : CadlagPath ℝ =>
        (aTri : ℝ) * stoppedReciprocal f (τ f) t :=
      (measurable_const (a := (aTri : ℝ))).mul (hm t)
    exact (CadlagPath.measurable_eval t).prodMk hc
  exact hy.prodMk ht

/-- The perimeter law lifts to the joint stopped-integral and entrance-mark law. -/
theorem joint_rationalStopped_of_law {ε : ℝ} (hε : 0 < ε) (h : TendstoInLaw atTop μ Y ν Z)
    (hpass : ∀ᵐ ω ∂ν, StrictPassage ε (Z ω)) :
    TendstoInLawJoint atTop μ
      (fun n ω t => (Y n ω t, (aTri : ℝ) *
        stoppedReciprocal (Y n ω) (rationalEntrance ε (Y n ω)) t))
      (fun n ω => rationalEntrance ε (Y n ω)) ν
      (fun ω t => (Z ω t, (aTri : ℝ) * stoppedReciprocal (Z ω) (rationalEntrance ε (Z ω)) t))
      (fun ω => rationalEntrance ε (Z ω)) := by
  let Ψ (p : (ℝ≥0 → ℝ) × Unit) : (ℝ≥0 → ℝ × ℝ) × ℝ≥0∞ :=
    ((fun t => (p.1 t, (aTri : ℝ) * stoppedReciprocal p.1 (rationalEntrance ε p.1) t)),
      rationalEntrance ε p.1)
  refine h.map (Ψ := Ψ) ((measurable_rationalStopped ε).comp measurable_fst) ?_ ?_
  · intro f _ hf
    have hτ := rationalEntrance_le_lowerEntrance (ε := ε) hf.isRightContinuous
    have hG : Continuous (fun t =>
        (aTri : ℝ) * stoppedReciprocal f (rationalEntrance ε f) t) :=
      continuous_const.mul (continuous_stoppedReciprocal_of_before hε hf
      (rationalEntrance ε f) fun t h => lt_value_before_entrance (h.trans_le hτ))
    have hG' := hG.isCadlag
    refine ⟨fun t => (hf.isRightContinuous t).prodMk_nhds (hG'.isRightContinuous t), ?_⟩
    intro t
    obtain ⟨u, hu⟩ := hf.tendsto_nhdsLT t
    obtain ⟨v, hv⟩ := hG'.tendsto_nhdsLT t
    exact ⟨(u, v), hu.prodMk_nhds hv⟩
  · filter_upwards [hpass, h.aePath_limit.2] with ω hp hg u _ hu hJ _
    exact j1Tendsto_rationalStopped hε hu hg hp hJ

end Law

end Lemma13Geometry
end PlanarMapsGrowthFragmentations
