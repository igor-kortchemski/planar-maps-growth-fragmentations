/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PlanarMapsGrowthFragmentations.Proofs.Proposition12Lamperti
public import PlanarMapsGrowthFragmentations.Paths.LawBorel

/-!
# Substitution in the root height integral
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.Proposition12Node

open LampertiPath BGW.Probability.TimeChange

private theorem integral_substitution_right {A f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hA : StrictMono A) (hAc : ContinuousOn A (Icc a b))
    (hAd : ∀ t ∈ Ioo a b, HasDerivWithinAt A (f t) (Ioi t) t)
    (hg : StronglyMeasurable g) (hgi : IntervalIntegrable g volume (A a) (A b))
    (hgr : ∀ r ∈ Ioo (A a) (A b), ContinuousWithinAt g (Ioi r) r)
    (hfg : IntervalIntegrable (fun t => f t * g (A t)) volume a b) :
    (∫ s in A a..A b, g s) = ∫ t in a..b, f t * g (A t) := by
  let G (s : ℝ) := ∫ u in A a..s, g u
  have hc : ContinuousOn G (Icc (A a) (A b)) := by
    simpa only [uIcc_of_le (hA.monotone hab)] using
      intervalIntegral.continuousOn_primitive_interval' hgi (left_mem_uIcc : A a ∈ uIcc (A a) (A b))
  have hm : MapsTo A (Icc a b) (Icc (A a) (A b)) := fun x hx =>
    ⟨hA.monotone hx.1, hA.monotone hx.2⟩
  have hd (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivWithinAt (G ∘ A) (f t * g (A t)) (Ioi t) t := by
    have hgsub : IntervalIntegrable g volume (A a) (A t) :=
      hgi.mono_set <| by
        rw [uIcc_of_le (hA.monotone ht.1.le), uIcc_of_le (hA.monotone hab)]
        exact Icc_subset_Icc_right (hA.monotone ht.2.le)
    have hGd : HasDerivWithinAt G (g (A t)) (Ioi (A t)) (A t) :=
      (intervalIntegral.integral_hasDerivWithinAt_right (s := Ici (A t)) hgsub
        hg.stronglyMeasurableAtFilter (hgr _ ⟨hA ht.1, hA ht.2⟩)).mono Ioi_subset_Ici_self
    simpa only [mul_comm] using hGd.comp t (hAd t ht) (fun u hu => hA hu)
  have he := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    (hc.comp hAc hm) hd hfg
  simpa [G, Function.comp_def] using he.symm


private theorem measurable_of_cadlag {y : ℝ≥0 → ℝ} (hy : IsCadlag y) : Measurable y := by
  let f : BGW.Skorokhod.DLoc := ⟨y, hy⟩
  exact BGW.Skorokhod.DLoc.measurable_eval₂.comp (measurable_const (a := f) |>.prodMk measurable_id)

private theorem exp_density_integrable {y : ℝ≥0 → ℝ} (hy : IsCadlag y)
    (γ a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => Real.exp (γ * y s.toNNReal)) volume a b :=
  ((exponentialClockLocallyIntegrable_of_isCadlag hy).integrableOn_isCompact
    isCompact_uIcc).intervalIntegrable

private theorem toReal_clock_eq_integral {y : ℝ≥0 → ℝ} (hy : IsCadlag y)
    (γ : ℝ) (v : ℝ≥0) :
    (clock γ y v).toReal = ∫ s in (0 : ℝ)..(v : ℝ), Real.exp (γ * y s.toNNReal) := by
  rw [clock_eq_exponentialClock hy, ENNReal.toReal_ofReal (exponentialClock_nonneg _ _ _),
    exponentialClock]
  exact (intervalIntegral.integral_of_le (f := fun s => Real.exp (γ * y s.toNNReal)) v.2).symm

/-- Integrating the reciprocal of the live perimeter changes the Lamperti clock from
index `3/2` to index `1/2` in driving time. -/
theorem integral_inv_cellXTilde_clock {y : ℝ≥0 → ℝ} (hy : IsCadlag y)
    (hdecay : Tendsto y atTop atBot) (v : ℝ≥0) :
    (∫ s in (0 : ℝ)..(clock (3 / 2) y v).toReal, 1 / cellXTilde y s.toNNReal) =
      (clock (1 / 2) y v).toReal := by
  let f (s : ℝ) := Real.exp ((3 / 2 : ℝ) * y s.toNNReal)
  let A (t : ℝ) := ∫ s in (0 : ℝ)..t, f s
  let g (s : ℝ) := 1 / cellXTilde y s.toNNReal
  let x (s : ℝ≥0) := cellXTilde y s
  have hx : IsCadlag x := isCadlag_lamperti hy hdecay
  have hAi : ∀ a b, IntervalIntegrable f volume a b := exp_density_integrable hy _
  have hAc : Continuous A := intervalIntegral.continuous_primitive hAi 0
  have hA0 : A 0 = 0 := intervalIntegral.integral_same
  have hAeq (u : ℝ≥0) : A u = (clock (3 / 2) y u).toReal :=
    (toReal_clock_eq_integral hy _ u).symm
  have hAmono : StrictMono A := by
    intro a b hab
    apply sub_pos.mp
    dsimp only [A]
    rw [intervalIntegral.integral_interval_sub_left (hAi 0 b) (hAi 0 a)]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on (hAi _ _)
      (fun _ _ => Real.exp_pos _) hab
  have hyR : IsCadlag (fun t : ℝ => y t.toNNReal) :=
    isCadlag_comp_monotone hy continuous_real_toNNReal Real.toNNReal_monotone
  have hfR : IsCadlag f := hyR.continuous_comp (Real.continuous_exp.comp (continuous_const.mul
    continuous_id))
  have hAd (t : ℝ) : HasDerivWithinAt A (f t) (Ioi t) t := by
    have hm : StronglyMeasurable f :=
      (Real.measurable_exp.comp (measurable_const.mul
        ((measurable_of_cadlag hy).comp continuous_real_toNNReal.measurable))).stronglyMeasurable
    exact (intervalIntegral.integral_hasDerivWithinAt_right (s := Ici t) (hAi 0 t)
      hm.stronglyMeasurableAtFilter (hfR.isRightContinuous t)).mono Ioi_subset_Ici_self
  have hgv (s : ℝ) (hs : s ∈ Icc 0 (A v)) :
      ((s.toNNReal : ℝ≥0) : ℝ≥0∞) < lifetime (3 / 2) y := by
    have hc : s.toNNReal ≤ (clock (3 / 2) y v).toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs.1, ENNReal.coe_toNNReal_eq_toReal, ← hAeq]
      exact hs.2
    exact (ENNReal.coe_le_coe.mpr hc).trans_lt
      (by rw [ENNReal.coe_toNNReal (clock_ne_top hy _)]; exact clock_lt_lifetime hy _)
  have hgR (s : ℝ) (hs : s ∈ Ioo (A 0) (A v)) : ContinuousWithinAt g (Ioi s) s := by
    rw [hA0] at hs
    have hr := (isCadlag_comp_monotone hx continuous_real_toNNReal
      Real.toNNReal_monotone).isRightContinuous s
    exact continuousWithinAt_const.div hr
      (lamperti_pos hy (hgv s ⟨hs.1.le, hs.2.le⟩)).ne'
  have hg : StronglyMeasurable g :=
    (measurable_const.div ((measurable_of_cadlag hx).comp
      continuous_real_toNNReal.measurable)).stronglyMeasurable
  have hgi : IntervalIntegrable g volume (A 0) (A v) := by
    rw [hA0]
    apply IntegrableOn.intervalIntegrable
    rw [uIcc_of_le (hA0 ▸ hAmono.monotone v.2)]
    obtain ⟨L, hL⟩ := (isBounded_iff_bddBelow_bddAbove.mp
      (isBounded_image_of_isCadlag_of_isCompact hy (isCompact_Icc (a := 0) (b := v)))).1
    apply IntegrableOn.of_bound (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
      hg.aestronglyMeasurable (Real.exp (-L))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    let u := inverseClock (3 / 2) y s.toNNReal
    have huv : u ≤ v := by
      apply (strictMono_clock (γ := 3 / 2) hy).le_iff_le.mp
      rw [clock_inverseClock hy (hgv s hs)]
      rw [← ENNReal.coe_toNNReal (clock_ne_top hy v), ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
        Real.coe_toNNReal _ hs.1, ENNReal.coe_toNNReal_eq_toReal, ← hAeq]
      exact hs.2
    have hL' := hL (mem_image_of_mem y (show u ∈ Icc 0 v from ⟨zero_le, huv⟩))
    change ‖1 / cellXTilde y s.toNNReal‖ ≤ _
    rw [cellXTilde, lamperti_eq_exp hy (hgv s hs), Real.norm_of_nonneg (by positivity),
      one_div, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (neg_le_neg hL')
  have he (t : ℝ) (ht : t ∈ Icc 0 (v : ℝ)) :
      f t * g (A t) = Real.exp ((1 / 2 : ℝ) * y t.toNNReal) := by
    let u : ℝ≥0 := ⟨t, ht.1⟩
    have hu : (A t).toNNReal = (clock (3 / 2) y u).toNNReal := by
      rw [← ENNReal.toNNReal_toReal_eq]
      exact congrArg Real.toNNReal (hAeq u)
    have hlt : (((A t).toNNReal : ℝ≥0) : ℝ≥0∞) < lifetime (3 / 2) y := by
      rw [hu, ENNReal.coe_toNNReal (clock_ne_top hy _)]
      exact clock_lt_lifetime hy _
    have htu : t.toNNReal = u := Real.toNNReal_of_nonneg ht.1
    change Real.exp (_ * y t.toNNReal) * (1 / cellXTilde y (A t).toNNReal) = _
    rw [cellXTilde, lamperti_eq_exp hy hlt, hu, inverseClock_clock hy, htu, one_div,
      ← Real.exp_neg, ← Real.exp_add]
    congr 1
    ring
  have hfg : IntervalIntegrable (fun t => f t * g (A t)) volume 0 (v : ℝ) := by
    apply (exp_density_integrable hy (1 / 2) 0 v).congr
    intro t ht
    exact (he t (Ioc_subset_Icc_self (uIoc_of_le v.2 ▸ ht))).symm
  change (∫ s in (0 : ℝ)..(clock (3 / 2) y v).toReal, g s) = _
  rw [← hAeq, toReal_clock_eq_integral hy (1 / 2)]
  have hsub := integral_substitution_right v.2 hAmono hAc.continuousOn
    (fun t _ => hAd t) hg hgi hgR hfg
  rw [hA0] at hsub
  refine hsub.trans ?_
  exact intervalIntegral.integral_congr fun t ht => he t (uIcc_of_le v.2 ▸ ht)


/-- Before absorption, the height integral of Lemma 13 is the Lamperti height clock. -/
theorem coe_lampertiHeight_eq_integral {y : ℝ≥0 → ℝ} (hy : IsCadlag y)
    (hdecay : Tendsto y atTop atBot) {s : ℝ≥0}
    (hs : s ∈ K4InverseSampling.beforeAbsorption (rootLifetime y)) :
    (lampertiHeight y s : ℝ) =
      (aTri : ℝ) * ∫ t in (0 : ℝ)..(s : ℝ), 1 / cellXTilde y (2 * tTri * t.toNNReal) := by
  let c : ℝ≥0 := 2 * tTri
  let v := inverseClock (3 / 2) y (c * s)
  have hc : (c : ℝ) ≠ 0 := by exact_mod_cast peelingSpeed_pos.ne'
  have hv : (clock (3 / 2) y v).toReal = (c : ℝ) * (s : ℝ) := by
    have hh := congrArg ENNReal.toReal (clock_inverseClock hy (before_rootLifetime_iff.mp hs))
    change (clock (3 / 2) y v).toReal = ((c * s : ℝ≥0) : ℝ)
    exact hh
  have he (t : ℝ) : ((c : ℝ) * t).toNNReal = c * t.toNNReal := by
    simpa only [Real.toNNReal_coe] using (Real.toNNReal_mul (p := (c : ℝ)) (q := t) c.2)
  unfold lampertiHeight
  change (((aTri / c) * (clock (1 / 2) y v).toNNReal : ℝ≥0) : ℝ) = _
  rw [NNReal.coe_mul, NNReal.coe_div, ENNReal.coe_toNNReal_eq_toReal,
    ← integral_inv_cellXTilde_clock hy hdecay v, hv]
  have hscale := intervalIntegral.integral_comp_mul_left
    (a := 0) (b := (s : ℝ)) (fun t => 1 / cellXTilde y t.toNNReal) hc
  simp only [mul_zero, smul_eq_mul, he] at hscale
  rw [hscale, div_eq_mul_inv, mul_assoc]

end PlanarMapsGrowthFragmentations.Proposition12Node
