/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.ClockProduct
public import BGW.Skorokhod.StepApprox
public import BGW.Skorokhod.DLoc
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuity of reciprocals integrated up to a moving stopping time

Lemma A5.2 is proved by dominated convergence for the reciprocal paths extended by zero after
their stopping times.  The countable jump set of the limiting càdlàg path and the limiting
stopping time itself form the exceptional set.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations
namespace K11StoppedIntegral

open BGW.Skorokhod

/-- The reciprocal of a path, extended by zero from time `s`. -/
noncomputable def stoppedReciprocal (f : ℝ≥0 → ℝ) (s : ℝ≥0) (u : ℝ) : ℝ :=
  if u.toNNReal < s then 1 / f u.toNNReal else 0

/-- The integral of the zero-extended reciprocal up to `t`. -/
noncomputable def extendedIntegral (f : ℝ≥0 → ℝ) (s t : ℝ≥0) : ℝ :=
  ∫ u in (0 : ℝ)..(t : ℝ), stoppedReciprocal f s u

/-- The integral of the reciprocal up to `min t s`, in the form used by Lemma 13. -/
noncomputable def stoppedIntegral (f : ℝ≥0 → ℝ) (s t : ℝ≥0) : ℝ :=
  ∫ u in (0 : ℝ)..(min (t : ℝ) (s : ℝ)), 1 / f u.toNNReal

private lemma measurable_path {f : ℝ≥0 → ℝ} (hf : IsCadlag f) :
    Measurable (fun u : ℝ => f u.toNNReal) := by
  let F : DLoc := ⟨f, hf⟩
  exact DLoc.measurable_eval₂.comp
    ((measurable_const : Measurable fun _ : ℝ => F).prodMk measurable_real_toNNReal)

private lemma measurable_stoppedReciprocal {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (s : ℝ≥0) :
    Measurable (stoppedReciprocal f s) := by
  unfold stoppedReciprocal
  exact Measurable.ite (measurableSet_lt measurable_real_toNNReal measurable_const)
    (measurable_const.div (measurable_path hf)) measurable_const

lemma leftLim_restrict {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (T : ℝ≥0)
    (t : Set.Icc (0 : ℝ) (T : ℝ)) :
    Function.leftLim (DLoc.restrict T ⟨f, hf⟩) t =
      Function.leftLim f ⟨t.1, t.2.1⟩ := by
  let inc : Set.Icc (0 : ℝ) (T : ℝ) → ℝ≥0 := fun u => ⟨u.1, u.2.1⟩
  have hinc : Continuous inc := Continuous.subtype_mk continuous_subtype_val fun u => u.2.1
  let z : Set.Icc (0 : ℝ) (T : ℝ) := ⟨0, le_rfl, t.2.1.trans t.2.2⟩
  have hz : IsBot z := fun u => u.2.1
  by_cases ht : t = z
  · calc
      Function.leftLim (DLoc.restrict T ⟨f, hf⟩) t =
          Function.leftLim (DLoc.restrict T ⟨f, hf⟩) z := congrArg _ ht
      _ = DLoc.restrict T ⟨f, hf⟩ z := leftLim_eq_of_isBot hz
      _ = f 0 := rfl
      _ = Function.leftLim f 0 := (leftLim_eq_of_isBot isBot_zero).symm
      _ = Function.leftLim f ⟨t.1, t.2.1⟩ := by
        apply congrArg (Function.leftLim f)
        apply NNReal.eq
        change (0 : ℝ) = t
        rw [ht]
  · have hzt : z < t := lt_of_le_of_ne t.2.1 (Ne.symm ht)
    let _ : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨z, hzt⟩
    have hmap : Tendsto inc (𝓝[<] t) (𝓝[<] (inc t)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨tendsto_nhdsWithin_of_tendsto_nhds hinc.continuousAt, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact hu
    exact leftLim_eq_of_tendsto ((hf.tendsto_nhdsLT_leftLim (inc t)).comp hmap)

private lemma continuousAt_of_notMem_restrict_jumps {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    {T : ℝ≥0} {u : ℝ} (hu : u ∈ Ioc 0 (T : ℝ))
    (hu' : u ∉ (fun t : Set.Icc (0 : ℝ) (T : ℝ) => (t : ℝ)) ''
      {t | Function.leftLim (DLoc.restrict T ⟨f, hf⟩) t ≠ DLoc.restrict T ⟨f, hf⟩ t}) :
    ContinuousAt f u.toNNReal := by
  let t : Set.Icc (0 : ℝ) (T : ℝ) := ⟨u, hu.1.le, hu.2⟩
  have hleft := leftLim_restrict hf T t
  have heq : Function.leftLim f (t : ℝ).toNNReal = f (t : ℝ).toNNReal := by
    by_contra hne
    apply hu'
    refine ⟨t, ?_, rfl⟩
    change Function.leftLim (DLoc.restrict T ⟨f, hf⟩) t ≠
      DLoc.restrict T ⟨f, hf⟩ t
    rw [hleft]
    have hnn : (⟨(t : ℝ), t.2.1⟩ : ℝ≥0) = (t : ℝ).toNNReal := by
      ext
      exact (Real.coe_toNNReal _ t.2.1).symm
    rw [hnn]
    have heval : DLoc.restrict T ⟨f, hf⟩ t = f (t : ℝ).toNNReal := by
      change f ⟨t.1, t.2.1⟩ = f (t : ℝ).toNNReal
      rw [hnn]
    exact fun hl => hne (hl.trans heval)
  apply continuousAt_iff_continuous_left'_right'.mpr
  constructor
  · change Tendsto f (𝓝[<] (t : ℝ).toNNReal) (𝓝 (f (t : ℝ).toNNReal))
    rw [← heq]
    exact hf.tendsto_nhdsLT_leftLim _
  · exact hf.isRightContinuous _

private lemma stoppedReciprocal_norm_le {f : ℝ≥0 → ℝ} {ε : ℝ} (hε : 0 < ε) {s : ℝ≥0}
    (hf : ∀ t < s, ε < f t) (u : ℝ) : ‖stoppedReciprocal f s u‖ ≤ 1 / ε := by
  unfold stoppedReciprocal
  by_cases hu : u.toNNReal < s
  · rw [ite_eq_left hu, norm_div, norm_one, Real.norm_eq_abs,
    abs_of_pos (lt_trans hε (hf _ hu))]
    exact one_div_le_one_div_of_le hε (hf _ hu).le
  · simp [hu, hε.le]

/-- **Lemma A5.2.** Reciprocals integrated up to entrance times converge locally uniformly when
the paths converge in `J₁`, their lower entrance times converge, and `ε` is a strict pre-entrance
lower bound. -/
theorem tendstoUniformlyOn_extendedIntegral {yn : ℕ → ℝ≥0 → ℝ} {y : ℝ≥0 → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hyn : ∀ n, IsCadlag (yn n)) (hy : IsCadlag y)
    (hj : J1Tendsto yn y) {sn : ℕ → ℝ≥0} {s : ℝ≥0} (hs : Tendsto sn atTop (𝓝 s))
    (hbeforen : ∀ n t, t < sn n → ε < yn n t) (hbefore : ∀ t < s, ε < y t) (T : ℝ≥0) :
    TendstoUniformlyOn (fun n => extendedIntegral (yn n) (sn n))
      (extendedIntegral y s) atTop (Iic T) := by
  let μ := volume.restrict (Ioc 0 (T : ℝ))
  let E : ℕ → ℝ → ℝ := fun n => stoppedReciprocal (yn n) (sn n)
  let F : ℝ → ℝ := stoppedReciprocal y s
  have hmeas (n : ℕ) : AEStronglyMeasurable (E n) μ :=
    (measurable_stoppedReciprocal (hyn n) _).aestronglyMeasurable
  have hmeasF : AEStronglyMeasurable F μ :=
    (measurable_stoppedReciprocal hy _).aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ u ∂μ, ‖E n u‖ ≤ 1 / ε :=
    Eventually.of_forall (stoppedReciprocal_norm_le hε (hbeforen n))
  have hboundF : ∀ᵐ u ∂μ, ‖F u‖ ≤ 1 / ε :=
    Eventually.of_forall (stoppedReciprocal_norm_le hε hbefore)
  let _ : IsFiniteMeasure μ := by
    constructor
    simp [μ]
  let J : Set (Set.Icc (0 : ℝ) (T : ℝ)) :=
    {t | Function.leftLim (DLoc.restrict T ⟨y, hy⟩) t ≠ DLoc.restrict T ⟨y, hy⟩ t}
  have hJ : J.Countable := BGW.Skorokhod.countable_setOf_jump_ne _
  have hbad : (((fun t : Set.Icc (0 : ℝ) (T : ℝ) => (t : ℝ)) '' J) ∪
      ({(s : ℝ)} : Set ℝ)).Countable :=
    (hJ.image _).union (countable_singleton _)
  have hlim : ∀ᵐ u ∂μ, Tendsto (fun n => E n u) atTop (𝓝 (F u)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (hbad.ae_notMem volume)]
      with u huT hu
    have huj : u ∉ (fun t : Set.Icc (0 : ℝ) (T : ℝ) => (t : ℝ)) '' J := fun h => hu (Or.inl h)
    have hcont := continuousAt_of_notMem_restrict_jumps hy huT huj
    have hus : u.toNNReal ≠ s := by
      intro heq
      apply hu
      right
      have heq' := congrArg (fun r : ℝ≥0 => (r : ℝ)) heq
      simpa only [Set.mem_singleton_iff, Real.coe_toNNReal _ huT.1.le] using heq'
    by_cases hlt : u.toNNReal < s
    · have hsn : ∀ᶠ n in atTop, u.toNNReal < sn n := hs.eventually (Ioi_mem_nhds hlt)
      have heval := hj.tendsto_at hcont (u := fun _ => u.toNNReal) tendsto_const_nhds
      have hne : y u.toNNReal ≠ 0 := ne_of_gt (lt_trans hε (hbefore _ hlt))
      have hi := heval.inv₀ hne
      have hi' : Tendsto (fun n => if u.toNNReal < sn n then 1 / yn n u.toNNReal else 0)
          atTop (𝓝 (1 / y u.toNNReal)) := by
        refine Tendsto.congr' (f₁ := fun n => 1 / yn n u.toNNReal) ?_ (by simpa [one_div] using hi)
        filter_upwards [hsn] with n hn
        simp [hn]
      simpa only [E, F, stoppedReciprocal, hlt, ite_true] using hi'
    · have hgt : s < u.toNNReal := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hus)
      have hsn : ∀ᶠ n in atTop, ¬u.toNNReal < sn n := by
        filter_upwards [hs.eventually (Iio_mem_nhds hgt)] with n hn
        exact not_lt_of_ge hn.le
      have hz' : Tendsto (fun n => if u.toNNReal < sn n then 1 / yn n u.toNNReal else 0)
          atTop (𝓝 0) := by
        refine Tendsto.congr' (f₁ := fun _ : ℕ => (0 : ℝ)) ?_ tendsto_const_nhds
        filter_upwards [hsn] with n hn
        simp [hn]
      simpa only [E, F, stoppedReciprocal, hlt, ite_false] using hz'
  let N : ℕ → ℝ → ℝ := fun n u => ‖E n u - F u‖
  have hNmeas (n : ℕ) : AEStronglyMeasurable (N n) μ := ((hmeas n).sub hmeasF).norm
  have hNbound (n : ℕ) : ∀ᵐ u ∂μ, ‖N n u‖ ≤ 2 / ε := by
    filter_upwards [hbound n, hboundF] with u hn hyu
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc
      ‖E n u - F u‖ ≤ ‖E n u‖ + ‖F u‖ := norm_sub_le _ _
      _ ≤ 1 / ε + 1 / ε := add_le_add hn hyu
      _ = 2 / ε := by ring
  have hNlim : ∀ᵐ u ∂μ, Tendsto (fun n => N n u) atTop (𝓝 0) := by
    filter_upwards [hlim] with u hu
    simpa only [N, sub_self, norm_zero] using (hu.sub_const (F u)).norm
  have hconv : Tendsto (fun n => ∫ u, N n u ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (fun _ => 2 / ε)
      hNmeas (integrable_const (2 / ε)) hNbound hNlim
    simpa only [integral_zero] using h
  have hNint (n : ℕ) : Integrable (N n) μ :=
    Integrable.of_bound (hNmeas n) (2 / ε) (hNbound n)
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  have hev := Metric.tendsto_nhds.mp hconv η hη
  filter_upwards [hev] with n hn t htT
  have ht0 : (0 : ℝ) ≤ t := by positivity
  have hsub : Ioc 0 (t : ℝ) ⊆ Ioc 0 (T : ℝ) := Ioc_subset_Ioc le_rfl (by exact_mod_cast htT)
  have hEint : Integrable (E n) μ := Integrable.of_bound (hmeas n) (1 / ε) (hbound n)
  have hFint : Integrable F μ := Integrable.of_bound hmeasF (1 / ε) hboundF
  have hintn : IntervalIntegrable (E n) volume 0 (t : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).2
      (MeasureTheory.IntegrableOn.mono_set hEint hsub)
  have hintF : IntervalIntegrable F volume 0 (t : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).2
      (MeasureTheory.IntegrableOn.mono_set hFint hsub)
  have hnorm : dist (extendedIntegral (yn n) (sn n) t) (extendedIntegral y s t) ≤
      ∫ u in (0 : ℝ)..(t : ℝ), N n u := by
    rw [Real.dist_eq]
    unfold extendedIntegral
    rw [← intervalIntegral.integral_sub hintn hintF]
    simpa only [N, Real.norm_eq_abs] using
      (intervalIntegral.norm_integral_le_integral_norm (f := fun u => E n u - F u) ht0)
  have hmono : (∫ u in (0 : ℝ)..(t : ℝ), N n u) ≤ ∫ u, N n u ∂μ := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    apply setIntegral_mono_set (hNint n) (Eventually.of_forall fun _ => norm_nonneg _)
    exact Eventually.of_forall fun u hu => ⟨hu.1, hu.2.trans (by exact_mod_cast htT)⟩
  have hmu : dist (∫ u, N n u ∂μ) 0 < η := by simpa [Real.dist_eq] using hn
  have hnn : 0 ≤ ∫ u, N n u ∂μ := integral_nonneg (fun _ => norm_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hmu
  rw [dist_comm]
  exact lt_of_le_of_lt (hnorm.trans hmono) hmu


/-- The zero extension and the `min`-stopped interval integral agree. -/
theorem stoppedIntegral_eq_extended (f : ℝ≥0 → ℝ) (s t : ℝ≥0) :
    stoppedIntegral f s t = extendedIntegral f s t := by
  unfold stoppedIntegral extendedIntegral
  rw [intervalIntegral.integral_of_le
    (show (0 : ℝ) ≤ min (t : ℝ) (s : ℝ) from le_min t.2 s.2),
    intervalIntegral.integral_of_le (show (0 : ℝ) ≤ (t : ℝ) from t.2)]
  conv_lhs => rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
  conv_rhs => rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [(countable_singleton (s : ℝ)).ae_notMem volume] with u husne
  simp only [Set.indicator_apply, stoppedReciprocal, Set.mem_Ioc]
  by_cases hu0 : 0 < u
  · have hlt : u.toNNReal < s ↔ u < (s : ℝ) := by
      simpa only [Real.toNNReal_coe] using
        (Real.toNNReal_lt_toNNReal_iff_of_nonneg hu0.le (p := (s : ℝ)))
    by_cases hut : u ≤ (t : ℝ)
    · by_cases hus : u < (s : ℝ)
      · have hmin : u ≤ min (t : ℝ) (s : ℝ) := le_min hut hus.le
        simp [hu0, hut, hus, hlt, hmin]
      · have hsu : (s : ℝ) < u := lt_of_le_of_ne (le_of_not_gt hus) (Ne.symm husne)
        have hnotmin : ¬u ≤ min (t : ℝ) (s : ℝ) := fun h =>
          (not_le_of_gt hsu) (h.trans (min_le_right _ _))
        simp [hu0, hut, hus, hlt, hnotmin]
    · have hnotmin : ¬u ≤ min (t : ℝ) (s : ℝ) := fun h => hut (h.trans (min_le_left _ _))
      simp [hu0, hut, hnotmin]
  · simp [hu0]

/-- **Lemma A5.2, min-stopped form.** Locally uniform convergence for the exact interval
integrals appearing in Lemma 13. -/
theorem tendstoUniformlyOn_stoppedIntegral {yn : ℕ → ℝ≥0 → ℝ} {y : ℝ≥0 → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hyn : ∀ n, IsCadlag (yn n)) (hy : IsCadlag y)
    (hj : J1Tendsto yn y) {sn : ℕ → ℝ≥0} {s : ℝ≥0} (hs : Tendsto sn atTop (𝓝 s))
    (hbeforen : ∀ n t, t < sn n → ε < yn n t) (hbefore : ∀ t < s, ε < y t) (T : ℝ≥0) :
    TendstoUniformlyOn (fun n => stoppedIntegral (yn n) (sn n)) (stoppedIntegral y s)
      atTop (Iic T) := by
  refine (tendstoUniformlyOn_extendedIntegral hε hyn hy hj hs hbeforen hbefore T).congr
    (Eventually.of_forall fun n _ _ =>
      (stoppedIntegral_eq_extended (yn n) (sn n) _).symm) |>.congr_right
      (fun _ _ => (stoppedIntegral_eq_extended y s _).symm)

/-- The limiting stopped integral is a continuous path. -/
theorem continuous_stoppedIntegral {y : ℝ≥0 → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hy : IsCadlag y) {s : ℝ≥0} (hbefore : ∀ t < s, ε < y t) :
    Continuous (stoppedIntegral y s) := by
  have hint (a b : ℝ) : IntervalIntegrable (stoppedReciprocal y s) volume a b := by
    rw [intervalIntegrable_iff]
    exact (integrableOn_const (C := 1 / ε)
      (hs := by simp [Real.volume_uIoc])).mono'
      (measurable_stoppedReciprocal hy s).aestronglyMeasurable
      (Eventually.of_forall (stoppedReciprocal_norm_le hε hbefore))
  have hc : Continuous (extendedIntegral y s) :=
    (intervalIntegral.continuous_primitive hint 0).comp continuous_subtype_val
  exact hc.congr fun t => (stoppedIntegral_eq_extended y s t).symm

/-- The paths and their stopped integrals converge jointly in `J₁`, with the same clocks. -/
theorem j1Tendsto_prod_stoppedIntegral {yn : ℕ → ℝ≥0 → ℝ} {y : ℝ≥0 → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hyn : ∀ n, IsCadlag (yn n)) (hy : IsCadlag y)
    (hj : J1Tendsto yn y) {sn : ℕ → ℝ≥0} {s : ℝ≥0} (hs : Tendsto sn atTop (𝓝 s))
    (hbeforen : ∀ n t, t < sn n → ε < yn n t) (hbefore : ∀ t < s, ε < y t) :
    J1Tendsto (fun n t => (yn n t, stoppedIntegral (yn n) (sn n) t))
      (fun t => (y t, stoppedIntegral y s t)) := by
  obtain ⟨c, hc, hcomp⟩ := hj
  refine ⟨c, hc, fun T => ?_⟩
  have hi := tendstoUniformlyOn_stoppedIntegral hε hyn hy ⟨c, hc, hcomp⟩ hs
    hbeforen hbefore (T + 1)
  have hcompT := hcomp T
  rw [Metric.tendstoUniformlyOn_iff] at hi ⊢
  intro η hη
  have hcont := continuous_stoppedIntegral hε hy hbefore
  have hK : IsCompact (Iic (T + 1)) := by rw [← Set.Icc_bot]; exact isCompact_Icc
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hcont.continuousOn) (η / 2) (half_pos hη)
  rw [Metric.tendstoUniformlyOn_iff] at hcompT
  have hclock := (Metric.tendstoUniformly_iff.mp hc) δ hδ
  have hclock1 := (Metric.tendstoUniformly_iff.mp hc) 1 (by norm_num)
  filter_upwards [hcompT (η / 2) (half_pos hη), hi (η / 2) (half_pos hη), hclock, hclock1]
    with n hn hni hcn hc1 t ht
  have htK : t ∈ Iic (T + 1) := ht.trans (by exact le_add_of_nonneg_right (by norm_num))
  have hct : c n t ∈ Iic (T + 1) := by
    refine (c n).monotone ht |>.trans ?_
    have hd := hc1 T
    rw [NNReal.dist_eq] at hd
    have hle : (c n T : ℝ) ≤ T + 1 := by
      have h := (abs_lt.mp hd).1
      simp only [id_eq] at h
      linarith
    exact_mod_cast hle
  have hmove : dist (stoppedIntegral y s t) (stoppedIntegral y s (c n t)) < η / 2 :=
    huc t htK (c n t) hct (by simpa only [id_eq] using hcn t)
  have hsecond : dist (stoppedIntegral y s t)
      (stoppedIntegral (yn n) (sn n) (c n t)) < η := by
    calc
      dist (stoppedIntegral y s t) (stoppedIntegral (yn n) (sn n) (c n t)) ≤
          dist (stoppedIntegral y s t) (stoppedIntegral y s (c n t)) +
            dist (stoppedIntegral y s (c n t)) (stoppedIntegral (yn n) (sn n) (c n t)) :=
        dist_triangle _ _ _
      _ < η / 2 + η / 2 := add_lt_add hmove (hni (c n t) hct)
      _ = η := add_halves η
  rw [Prod.dist_eq]
  exact max_lt (by simpa using (hn t ht).trans (half_lt_self hη)) (by simpa using hsecond)

end K11StoppedIntegral
end PlanarMapsGrowthFragmentations
