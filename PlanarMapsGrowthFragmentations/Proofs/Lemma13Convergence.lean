/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.LawApprox
public import PlanarMapsGrowthFragmentations.Paths.LawMapping
public import PlanarMapsGrowthFragmentations.Proofs.Lemma13Inputs
public import PlanarMapsGrowthFragmentations.Proofs.Lemma13Integral

/-!
# Joint convergence with the height coordinate

The perimeter time changes also align the height coordinate when it converges locally
uniformly to a continuous limit.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma13Geometry

/-- A continuous coordinate that converges uniformly on compact intervals can be joined
to a J₁-convergent coordinate using the same time changes. -/
theorem j1Tendsto_pair_of_uniformOn {f g : ℕ → ℝ≥0 → ℝ} {F G : ℝ≥0 → ℝ}
    (hF : J1Tendsto f F) (hG : Continuous G)
    (hg : ∀ T : ℝ≥0, TendstoUniformlyOn g G atTop (Iic T)) :
    J1Tendsto (fun n t => (f n t, g n t)) (fun t => (F t, G t)) := by
  obtain ⟨c, hc, hf⟩ := hF
  refine ⟨c, hc, fun T => ?_⟩
  rw [Metric.tendstoUniformly_iff] at hc
  have hcpt := (hf T)
  rw [Metric.tendstoUniformlyOn_iff] at hcpt ⊢
  intro ε hε
  have hcompact : IsCompact (Iic (T + 1)) := by rw [← Icc_bot]; exact isCompact_Icc
  have huc := hcompact.uniformContinuousOn_of_continuous hG.continuousOn
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  have hg' := (Metric.tendstoUniformlyOn_iff.mp (hg (T + 1))) (ε / 2) (half_pos hε)
  filter_upwards [hc (min δ 1) (lt_min hδ zero_lt_one), hcpt ε hε, hg'] with n hn hf' hg'
  intro t ht
  have hdist : dist t (c n t) < min δ 1 := hn t
  have hdist' := hdist.trans_le (min_le_right δ 1)
  have hle : c n t ≤ T + 1 := by
    have H := (abs_lt.mp (show |(t : ℝ) - (c n t : ℝ)| < 1 from hdist')).1
    have ht' : (t : ℝ) ≤ T := ht
    exact_mod_cast (show (c n t : ℝ) ≤ (T : ℝ) + 1 by linarith)
  have ht' : t ∈ Iic (T + 1) := ht.trans (le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ 1 from zero_le))
  have h₁ := hf' t ht
  have h₂ : dist (G t) (g n (c n t)) < ε := calc
    _ ≤ dist (G t) (G (c n t)) + dist (G (c n t)) (g n (c n t)) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 :=
      add_lt_add (hcont t ht' (c n t) hle (hdist.trans_le (min_le_left δ 1))) (hg' _ hle)
    _ = ε := by ring
  change max (dist (F t) (f n (c n t))) (dist (G t) (g n (c n t))) < ε
  exact max_lt h₁ h₂

/-- A5.1 and A5.2 give the joint path and mark convergence required by continuous mapping. -/
theorem j1Tendsto_stoppedReciprocal {ε : ℝ} (hε : 0 < ε) {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ}
    (hf : ∀ n, IsCadlag (f n)) (hg : IsCadlag g) (hpass : StrictPassage ε g)
    (hJ : J1Tendsto f g)
    (hcont : Continuous (stoppedReciprocal g (lowerEntrance ε g))) :
    J1Tendsto
      (fun n t => (f n t, (aTri : ℝ) * stoppedReciprocal (f n) (lowerEntrance ε (f n)) t))
      (fun t => (g t, (aTri : ℝ) * stoppedReciprocal g (lowerEntrance ε g) t)) ∧
    Tendsto (fun n => lowerEntrance ε (f n)) atTop (𝓝 (lowerEntrance ε g)) := by
  have htime := tendsto_lowerEntrance hg hpass hJ
  refine ⟨j1Tendsto_pair_of_uniformOn hJ (continuous_const.mul hcont) (fun T => ?_), htime⟩
  have h := tendstoUniformlyOn_stoppedReciprocal hε hf hg hJ hpass.1 htime T
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro η hη
  let C := (aTri : ℝ)
  have hC : 0 ≤ C := NNReal.coe_nonneg _
  have hδ : 0 < η / (C + 1) := div_pos hη (by positivity)
  filter_upwards [h _ hδ] with n hn t ht
  have he := hn t ht
  rw [Real.dist_eq] at he ⊢
  rw [← mul_sub, abs_mul, abs_of_nonneg hC]
  calc
    _ ≤ (C + 1) * |stoppedReciprocal g (lowerEntrance ε g) t -
        stoppedReciprocal (f n) (lowerEntrance ε (f n)) t| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (C + 1) * (η / (C + 1)) := mul_lt_mul_of_pos_left he (by positivity)
    _ = η := by field_simp

-- Elaborating the measurable map uses the product and evaluation instances on càdlàg paths.
set_option maxHeartbeats 800000 in
/-- Measurability of entrance gives measurability of the map that appends the stopped reciprocal
integral and the entrance mark. -/
theorem measurable_entrance_reciprocal {ε : ℝ}
    (hτ : Measurable fun f : CadlagPath ℝ => lowerEntrance ε f) :
    Measurable fun f : CadlagPath ℝ =>
      ((fun t => (f t, (aTri : ℝ) * stoppedReciprocal f (lowerEntrance ε f) t)),
        lowerEntrance ε f) := by
  have heval (t : ℝ≥0) : Measurable (fun f : CadlagPath ℝ => f t) :=
    CadlagPath.measurable_eval t
  have hI (t : ℝ≥0) : Measurable (fun f : CadlagPath ℝ =>
      stoppedReciprocal f (lowerEntrance ε f) t) := by
    have harg : Measurable (fun f : CadlagPath ℝ => ((f, lowerEntrance ε f), t)) :=
      (measurable_id.prodMk hτ).prodMk (measurable_const (a := t))
    exact measurable_stoppedReciprocal.comp harg
  have hY : Measurable (fun (f : CadlagPath ℝ) (t : ℝ≥0) =>
      (f t, (aTri : ℝ) * stoppedReciprocal f (lowerEntrance ε f) t)) := by
    apply Measurable.of_eval
    intro t
    have hscaled : Measurable (fun f : CadlagPath ℝ =>
        (aTri : ℝ) * stoppedReciprocal f (lowerEntrance ε f) t) :=
      (measurable_const (a := (aTri : ℝ))).mul (hI t)
    exact (heval t).prodMk hscaled
  exact hY.prodMk hτ

section Law

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω' : Type*} [MeasurableSpace Ω']
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
  {ν : Measure Ω'} [IsProbabilityMeasure ν]
  {Y : ∀ n, Ω n → ℝ≥0 → ℝ} {Z : Ω' → ℝ≥0 → ℝ}

/-- The stopped integrals and entrance marks converge jointly with the perimeter path. The
measurability and continuity hypotheses concern the map on càdlàg paths. -/
theorem joint_stoppedReciprocal_of_law {ε : ℝ} (hε : 0 < ε)
    (h : TendstoInLaw atTop μ Y ν Z)
    (hpass : ∀ᵐ ω ∂ν, StrictPassage ε (Z ω))
    (hτ : Measurable fun f : CadlagPath ℝ => lowerEntrance ε f) :
    TendstoInLawJoint atTop μ
      (fun n ω t => (Y n ω t, (aTri : ℝ) * stoppedReciprocal (Y n ω) (lowerEntrance ε (Y n ω)) t))
      (fun n ω => lowerEntrance ε (Y n ω)) ν
      (fun ω t => (Z ω t, (aTri : ℝ) * stoppedReciprocal (Z ω) (lowerEntrance ε (Z ω)) t))
      (fun ω => lowerEntrance ε (Z ω)) := by
  let Ψ (p : (ℝ≥0 → ℝ) × Unit) : (ℝ≥0 → ℝ × ℝ) × ℝ≥0∞ :=
    ((fun t => (p.1 t, (aTri : ℝ) * stoppedReciprocal p.1 (lowerEntrance ε p.1) t)),
      lowerEntrance ε p.1)
  refine h.map (Ψ := Ψ) ((measurable_entrance_reciprocal hτ).comp measurable_fst) ?_ ?_
  · intro f _ hf
    have hGc : Continuous (fun t => (aTri : ℝ) * stoppedReciprocal f (lowerEntrance ε f) t) :=
      continuous_const.mul (continuous_stoppedReciprocal hε hf)
    have hG := hGc.isCadlag
    refine ⟨fun t => (hf.isRightContinuous t).prodMk_nhds (hG.isRightContinuous t), ?_⟩
    intro t
    obtain ⟨u, hu⟩ := hf.tendsto_nhdsLT t
    obtain ⟨v, hv⟩ := hG.tendsto_nhdsLT t
    exact ⟨(u, v), hu.prodMk_nhds hv⟩
  · filter_upwards [hpass, h.aePath_limit.2] with ω hp hg u _ hu hJ _
    exact j1Tendsto_stoppedReciprocal hε hu hg hp hJ
      (continuous_stoppedReciprocal hε hg)

/-- Replacing the reciprocal integral approximation by the stopped height preserves the joint
limit whenever the height discrepancy tends to zero in probability on compact intervals. -/
theorem joint_height_of_approximation {ε : ℝ} (hε : 0 < ε) (h : TendstoInLaw atTop μ Y ν Z)
    (hpass : ∀ᵐ ω ∂ν, StrictPassage ε (Z ω))
    (hτ : Measurable fun f : CadlagPath ℝ => lowerEntrance ε f)
    {H : ∀ n, Ω n → ℝ≥0 → ℝ}
    (hpath : ∀ n, AEPath (μ n) (fun ω t => (Y n ω t, H n ω t)))
    (herr : ∀ (T : ℝ≥0) (η : ℝ), 0 < η →
      Tendsto (fun n => μ n {ω | ∃ t ≤ T,
        η < |H n ω t - (aTri : ℝ) * stoppedReciprocal (Y n ω) (lowerEntrance ε (Y n ω)) t|})
        atTop (𝓝 0)) :
    TendstoInLawJoint atTop μ (fun n ω t => (Y n ω t, H n ω t))
      (fun n ω => lowerEntrance ε (Y n ω)) ν
      (fun ω t => (Z ω t, (aTri : ℝ) * stoppedReciprocal (Z ω) (lowerEntrance ε (Z ω)) t))
      (fun ω => lowerEntrance ε (Z ω)) := by
  have hmap := joint_stoppedReciprocal_of_law hε h hpass hτ
  let e := ENNReal.orderIsoUnitIntervalBirational.toHomeomorph
  have he := hmap.map_mark e.continuous e.continuous.measurable
  have hout := he.slutsky hpath (fun n => he.aemeasurable_mark n)
    (fun T η hη => ?_) (fun η hη => ?_)
  · simpa only [e, Homeomorph.symm_apply_apply] using
      hout.map_mark e.symm.continuous e.symm.continuous.measurable
  · convert herr T η hη using 2 with n
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, Prod.dist_eq, dist_self, Real.dist_eq,
      lt_max_iff, not_lt.mpr hη.le, false_or, abs_sub_comm]
  · simp [not_lt.mpr hη.le]

end Law

end Lemma13Geometry
end PlanarMapsGrowthFragmentations
