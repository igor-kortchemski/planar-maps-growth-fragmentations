/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.ClockSubseq
public import PlanarMapsGrowthFragmentations.Defs.CellSystem
public import BGW.Skorokhod.StepApprox

/-!
# Matching of large jumps under common clocks

The clock-valued large-jump matching step of Lemma C2.1 on nonnegative time.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations
namespace K11RankedJumps

noncomputable def signedJump (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := f t - Function.leftLim f t

private lemma leftLim_comp_orderIso_of_cadlag {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    (c : ℝ≥0 ≃o ℝ≥0) (t : ℝ≥0) :
    Function.leftLim (f ∘ c) t = Function.leftLim f (c t) := by
  by_cases ht : t = 0
  · subst t
    calc
      Function.leftLim (f ∘ c) 0 = (f ∘ c) 0 := leftLim_eq_of_isBot isBot_zero
      _ = f 0 := by simp only [Function.comp_apply, ← bot_eq_zero, c.map_bot]
      _ = Function.leftLim f 0 := (leftLim_eq_of_isBot isBot_zero).symm
      _ = Function.leftLim f (c 0) := by simp only [← bot_eq_zero, c.map_bot]
  · have ht0 : 0 < t := pos_iff_ne_zero.mpr ht
    let _ : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
    let _ : (𝓝[<] c t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, by
      have h := c.strictMono ht0
      simpa only [← bot_eq_zero, c.map_bot] using h⟩
    have hmap : Tendsto c (𝓝[<] t) (𝓝[<] (c t)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨tendsto_nhdsWithin_of_tendsto_nhds c.continuous.continuousAt, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact c.lt_iff_lt.mpr hu
    exact leftLim_eq_of_tendsto ((hf.tendsto_nhdsLT_leftLim (c t)).comp hmap)

private lemma leftLim_aligned_dist_le {f g : ℝ≥0 → ℝ} (hf : IsCadlag f) (hg : IsCadlag g)
    (c : ℝ≥0 ≃o ℝ≥0) {t R : ℝ≥0} (ht : t ≤ R) {ε : ℝ}
    (h : ∀ u ∈ Iic R, dist (f (c u)) (g u) ≤ ε) :
    dist (Function.leftLim (f ∘ c) t) (Function.leftLim g t) ≤ ε := by
  rcases eq_or_neBot (𝓝[<] t) with ht0 | ht0
  · simp only [leftLim_eq_of_eq_bot _ ht0]
    exact h t ht
  · have hmap : Tendsto c (𝓝[<] t) (𝓝[<] (c t)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨tendsto_nhdsWithin_of_tendsto_nhds c.continuous.continuousAt, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact c.lt_iff_lt.mpr hu
    rw [leftLim_comp_orderIso_of_cadlag hf c t]
    apply le_of_tendsto (hx := ht0)
    · exact ((hf.tendsto_nhdsLT_leftLim (c t)).comp hmap).dist
        (hg.tendsto_nhdsLT_leftLim t)
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact h u (hu.le.trans ht)

/-- A uniform error on a compact window bounds the aligned drop error by twice that error. -/
theorem aligned_drop_dist_le {f g : ℝ≥0 → ℝ} (hf : IsCadlag f) (hg : IsCadlag g)
    (c : ℝ≥0 ≃o ℝ≥0) {t R : ℝ≥0} (ht : t ≤ R) {ε : ℝ}
    (h : ∀ u ∈ Iic R, dist (f (c u)) (g u) ≤ ε) :
    |drop f (c t) - drop g t| ≤ 2 * ε := by
  have hl := leftLim_aligned_dist_le hf hg c ht h
  rw [leftLim_comp_orderIso_of_cadlag hf c t, Real.dist_eq] at hl
  have hv := h t ht
  rw [Real.dist_eq] at hv
  calc
    |drop f (c t) - drop g t| =
        |(Function.leftLim f (c t) - Function.leftLim g t) - (f (c t) - g t)| := by
      unfold drop
      congr 1
      ring
    _ ≤ _ := abs_sub _ _
    _ ≤ _ := by linarith

private lemma aligned_signedJump_comp {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    (c : ℝ≥0 ≃o ℝ≥0) (t : ℝ≥0) : signedJump (f ∘ c) t = signedJump f (c t) := by
  rw [signedJump, leftLim_comp_orderIso_of_cadlag hf c t]
  rfl

private lemma tendsto_clock_symm {c : ℕ → ℝ≥0 ≃o ℝ≥0}
    (hc : TendstoUniformly (fun n t => c n t) id atTop) {q : ℕ → ℝ≥0} {t : ℝ≥0}
    (hq : Tendsto q atTop (𝓝 t)) : Tendsto (fun n => (c n).symm (q n)) atTop (𝓝 t) := by
  have hs := K4Clocks.tendstoUniformly_orderIso_symm hc
  rw [Metric.tendstoUniformly_iff] at hs
  rw [Metric.tendsto_nhds] at hq ⊢
  intro ε hε
  filter_upwards [hs (ε / 2) (half_pos hε), hq (ε / 2) (half_pos hε)] with n hn hqt
  calc
    dist ((c n).symm (q n)) t ≤ dist ((c n).symm (q n)) (q n) + dist (q n) t := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (by simpa [id_eq, dist_comm] using hn (q n)) hqt
    _ = ε := add_halves ε

private lemma tendsto_aligned_values {yn : ℕ → ℝ≥0 → ℝ} {y : ℝ≥0 → ℝ}
    (_hj : J1Tendsto yn y) {c : ℕ → ℝ≥0 ≃o ℝ≥0} {q : ℕ → ℝ≥0} {t : ℝ≥0}
    (_hc : TendstoUniformly (fun n t => c n t) id atTop)
    (hcomp : ∀ T : ℝ≥0, TendstoUniformlyOn (fun n t => yn n (c n t)) y atTop (Iic T))
    (hq : Tendsto q atTop (𝓝 t)) : Tendsto (fun n => yn n (c n (q n)) - y (q n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hqR : ∀ᶠ n in atTop, q n ∈ Iic (t + 1) := hq.eventually (Iic_mem_nhds (lt_add_one t))
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hcomp (t + 1))) ε hε, hqR] with n hn hq
  simpa only [Real.dist_eq, sub_zero, dist_comm, zero_sub, abs_neg, abs_sub_comm] using
    hn (q n) hq

private lemma tendsto_aligned_leftLim {yn : ℕ → ℝ≥0 → ℝ} {y : ℝ≥0 → ℝ}
    (hyn : ∀ n, IsCadlag (yn n)) (hy : IsCadlag y) {c : ℕ → ℝ≥0 ≃o ℝ≥0} {q : ℕ → ℝ≥0} {t : ℝ≥0}
    (hcomp : ∀ T : ℝ≥0, TendstoUniformlyOn (fun n t => yn n (c n t)) y atTop (Iic T))
    (hq : Tendsto q atTop (𝓝 t)) :
    Tendsto (fun n => Function.leftLim (yn n ∘ c n) (q n) - Function.leftLim y (q n))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hqR : ∀ᶠ n in atTop, q n ∈ Iic (t + 1) := hq.eventually (Iic_mem_nhds (lt_add_one t))
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hcomp (t + 1))) (ε / 2)
    (half_pos hε), hqR] with n hn hq
  have hbound : dist (Function.leftLim (yn n ∘ c n) (q n))
      (Function.leftLim y (q n)) ≤ ε / 2 := by
    apply leftLim_aligned_dist_le (hyn n) hy (c n) (t := q n) (R := t + 1) hq
    intro u hu
    simpa only [dist_comm] using (hn u hu).le
  simpa only [Real.dist_eq, sub_zero] using hbound.trans_lt (half_lt_self hε)

private lemma exists_right_oscillation {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (t : ℝ≥0)
    {η : ℝ} (hη : 0 < η) : ∃ δ > 0, ∀ r : ℝ≥0,
      t ≤ r → r < t + δ → dist (f r) (f t) < η := by
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp (hf.isRightContinuous t) η hη
  refine ⟨δ.toNNReal, Real.toNNReal_pos.mpr hδ, fun r htr hr => ?_⟩
  rcases eq_or_lt_of_le htr with heq | htr'
  · simpa [heq] using hη
  · apply hclose (Set.mem_Ioi.mpr htr')
    have hrR : (r : ℝ) < (t : ℝ) + δ := by
      have hre : (r : ℝ) < ((t + δ.toNNReal : ℝ≥0) : ℝ) := by exact_mod_cast hr
      simpa only [NNReal.coe_add, Real.toNNReal_of_nonneg hδ.le, NNReal.coe_mk] using hre
    have hd : dist r t < δ := by
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast htr))]
      linarith
    exact hd

private lemma exists_left_oscillation {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (t : ℝ≥0)
    {η : ℝ} (hη : 0 < η) : ∃ δ > 0, ∀ r : ℝ≥0,
      t < r + δ → r < t → dist (f r) (Function.leftLim f t) < η := by
  have hb := (hf.tendsto_nhdsLT_leftLim t).eventually (Metric.ball_mem_nhds _ hη)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hb
  refine ⟨δ.toNNReal, Real.toNNReal_pos.mpr hδ, fun r htr hr => hsub ⟨?_, hr⟩⟩
  have hrpos : t < r + δ.toNNReal := htr
  have htr' : (t : ℝ) < r + δ := by
    have he : (t : ℝ) < ((r + δ.toNNReal : ℝ≥0) : ℝ) := by exact_mod_cast hrpos
    simpa only [NNReal.coe_add, Real.toNNReal_of_nonneg hδ.le, NNReal.coe_mk] using he
  have hd : dist r t < δ := by
    rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hr.le))]
    linarith
  exact hd

private lemma exists_small_jump_near {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (t : ℝ≥0)
    {η : ℝ} (hη : 0 < η) : ∃ δ > 0, ∀ r : ℝ≥0, dist r t < δ → r ≠ t →
      |signedJump f r| < η := by
  obtain ⟨δl, hδl, hl⟩ := exists_left_oscillation hf t (half_pos hη)
  obtain ⟨δr, hδr, hr⟩ := exists_right_oscillation hf t (half_pos hη)
  refine ⟨min δl δr, lt_min hδl hδr, fun r hclose hne => ?_⟩
  have hdl := hclose.trans_le (min_le_left _ _)
  have hdr := hclose.trans_le (min_le_right _ _)
  have hl' : t < r + δl := by
    rw [NNReal.dist_eq] at hdl
    have h := (abs_lt.mp hdl).1
    have hlR : (t : ℝ) < (r : ℝ) + δl := by linarith
    have hlR' : t < r + δl := by exact_mod_cast hlR
    exact hlR' 
  have hr' : r < t + δr := by
    rw [NNReal.dist_eq] at hdr
    have h := (abs_lt.mp hdr).2
    have hrR : (r : ℝ) < (t : ℝ) + δr := by linarith
    have hrR' : (r : ℝ) < ((t + δr : ℝ≥0) : ℝ) := by
      simpa only [NNReal.coe_add] using hrR
    exact_mod_cast hrR' 
  by_cases hr0 : r = 0
  · subst r
    simp [signedJump, leftLim_eq_of_isBot isBot_zero, hη]
  · have hrpos : 0 < r := pos_iff_ne_zero.mpr hr0
    let _ : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hrpos⟩
    rcases lt_trichotomy r t with hrt | heq | htr
    · have hval : |f r - Function.leftLim f t| < η / 2 := by
        simpa only [Real.dist_eq] using hl r hl' hrt
      have hlow : ∀ᶠ q in 𝓝 r, t < q + δl :=
        (tendsto_id.add_const δl) (Ioi_mem_nhds hl')
      have hev : ∀ᶠ q in 𝓝[<] r, |f q - Function.leftLim f t| ≤ η / 2 := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds hlow] with q hqr hqlow
        simpa only [Real.dist_eq] using (hl q hqlow (hqr.trans hrt)).le
      have hls : |Function.leftLim f r - Function.leftLim f t| ≤ η / 2 := by
        apply le_of_tendsto (hx := ‹(𝓝[<] r).NeBot›)
          (((hf.tendsto_nhdsLT_leftLim r).sub_const _).abs)
        exact hev
      calc
        |signedJump f r| = |(f r - Function.leftLim f t) -
            (Function.leftLim f r - Function.leftLim f t)| := by
              simp only [signedJump]
              ring_nf
        _ ≤ |f r - Function.leftLim f t| + |Function.leftLim f r - Function.leftLim f t| :=
          abs_sub _ _
        _ < η / 2 + η / 2 := add_lt_add_of_lt_of_le hval hls
        _ = η := add_halves η
    · exact (hne heq).elim
    · have hval : |f r - f t| < η / 2 := by
        simpa only [Real.dist_eq] using hr r htr.le hr'
      have hev : ∀ᶠ q in 𝓝[<] r, |f q - f t| ≤ η / 2 := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds htr)] with q hqr hqhigh
        simpa only [Real.dist_eq] using (hr q hqhigh.le (hqr.trans hr')).le
      have hls : |Function.leftLim f r - f t| ≤ η / 2 := by
        apply le_of_tendsto (hx := ‹(𝓝[<] r).NeBot›)
          (((hf.tendsto_nhdsLT_leftLim r).sub_const _).abs)
        exact hev
      calc
        |signedJump f r| = |(f r - f t) - (Function.leftLim f r - f t)| := by
              simp only [signedJump]
              ring_nf
        _ ≤ |f r - f t| + |Function.leftLim f r - f t| := abs_sub _ _
        _ < η / 2 + η / 2 := add_lt_add_of_lt_of_le hval hls
        _ = η := add_halves η

/-- The common-clock identification of a large moving jump in Lemma C2.1. -/
theorem exists_jumpAligned_eventually_eq {yn : ℕ → ℝ≥0 → ℝ} {y : ℝ≥0 → ℝ}
    (hyn : ∀ n, IsCadlag (yn n)) (hy : IsCadlag y) (hj : J1Tendsto yn y)
    {r : ℕ → ℝ≥0} {t : ℝ≥0} (hr : Tendsto r atTop (𝓝 t))
    {c : ℕ → ℝ≥0 ≃o ℝ≥0} (hc : TendstoUniformly (fun n t => c n t) id atTop)
    (hcomp : ∀ T : ℝ≥0, TendstoUniformlyOn (fun n t => yn n (c n t)) y atTop (Iic T))
    {ε : ℝ} (hε : 0 < ε) (hlarge : ∀ᶠ n in atTop, ε < drop (yn n) (r n)) :
    ε / 2 < drop y t ∧ ∀ᶠ n in atTop, r n = c n t := by
  let q : ℕ → ℝ≥0 := fun n => (c n).symm (r n)
  have hq : Tendsto q atTop (𝓝 t) := tendsto_clock_symm hc hr
  have hleft := tendsto_aligned_leftLim hyn hy hcomp hq
  have hval := tendsto_aligned_values hj hc hcomp hq
  have hdrop : Tendsto (fun n => signedJump ((yn n) ∘ (c n)) (q n) - signedJump y (q n))
      atTop (𝓝 0) := by
    have hj0 : Tendsto (fun n => yn n (c n (q n)) - y (q n) -
      (Function.leftLim (yn n ∘ c n) (q n) - Function.leftLim y (q n))) atTop (𝓝 0) := by
      simpa using hval.sub hleft
    convert hj0 using 1
    · funext n
      simp only [signedJump, Function.comp_def]
      ring
  obtain ⟨δ, hδ, hsmall⟩ := exists_small_jump_near hy t (half_pos hε)
  have hqδ := Metric.tendsto_nhds.mp hq δ hδ
  have herr : ∀ᶠ n in atTop, |signedJump ((yn n) ∘ (c n)) (q n) - signedJump y (q n)| < ε / 2 := by
    simpa only [Real.dist_eq, sub_zero] using
      (Metric.tendsto_nhds.mp hdrop (ε / 2) (half_pos hε))
  have hlarge' : ∀ᶠ n in atTop, ε / 2 ≤ |signedJump y (q n)| := by
    filter_upwards [hlarge, herr] with n hl he
    have hcj : signedJump ((yn n) ∘ (c n)) (q n) = signedJump (yn n) (r n) := by
      rw [aligned_signedJump_comp (hyn n) (c n) (q n)]
      simp only [q, (c n).apply_symm_apply]
    have hneg : signedJump ((yn n) ∘ (c n)) (q n) < 0 := by
      rw [hcj, signedJump]
      simp only [drop] at hl
      linarith
    have htri : |signedJump ((yn n) ∘ (c n)) (q n)| ≤
        |signedJump ((yn n) ∘ (c n)) (q n) - signedJump y (q n)| + |signedJump y (q n)| := by
      simpa only [sub_add_cancel] using abs_add_le
        (signedJump ((yn n) ∘ (c n)) (q n) - signedJump y (q n)) (signedJump y (q n))
    have herr' : |signedJump ((yn n) ∘ (c n)) (q n) - signedJump y (q n)| < ε / 2 := he
    have hmag : ε < |signedJump ((yn n) ∘ (c n)) (q n)| := by
      rw [abs_of_neg hneg, hcj]
      simp only [drop, signedJump] at hl hneg ⊢
      linarith
    exact (calc
      |signedJump y (q n)| ≥ |signedJump ((yn n) ∘ (c n)) (q n)| -
          |signedJump ((yn n) ∘ (c n)) (q n) - signedJump y (q n)| := by
        linarith
      _ > ε - ε / 2 := sub_lt_sub hmag herr'
      _ = ε / 2 := by ring).le
  have hqeq : ∀ᶠ n in atTop, q n = t := by
    filter_upwards [hqδ, hlarge'] with n hqd hl
    by_contra hne
    exact (not_lt_of_ge hl) (hsmall (q n) hqd hne)
  have hd : ∀ᶠ n in atTop, ε / 2 < drop y (q n) := by
    refine Filter.Eventually.mono (hlarge.and herr) ?_
    rintro n ⟨hl, he⟩
    have hcj : signedJump ((yn n) ∘ (c n)) (q n) = signedJump (yn n) (r n) := by
      rw [aligned_signedJump_comp (hyn n) (c n) (q n)]
      simp only [q, (c n).apply_symm_apply]
    have hlo := (abs_lt.mp he).1
    simp only [signedJump, drop] at hcj hlo hl ⊢
    rw [hcj] at hlo
    linarith
  constructor
  · obtain ⟨n, hdn, hn⟩ := (hd.and hqeq).exists
    simpa only [hn] using hdn
  · filter_upwards [hqeq] with n hn
    calc
      r n = c n ((c n).symm (r n)) := ((c n).apply_symm_apply _).symm
      _ = c n (q n) := rfl
      _ = c n t := by rw [hn]


end K11RankedJumps
end PlanarMapsGrowthFragmentations
