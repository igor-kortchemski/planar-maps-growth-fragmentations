/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.ClockLocal

/-!
# Small translations of `J₁` convergent paths

A piecewise-linear clock realizes the shifted path in its tail. Its head is confined to a
vanishing interval, where càdlàg right continuity gives the required uniform error. Consequently,
a nonnegative sequence of translations tending to zero leaves the `J₁` limit unchanged.
-/

@[expose] public section


open Filter Set Topology
open scoped NNReal

namespace PlanarMapsGrowthFragmentations.K4Clocks

noncomputable def translationRadius (c : ℝ≥0 ≃o ℝ≥0) (δ η : ℝ≥0) : ℝ≥0 :=
  c.symm (δ + η)

noncomputable def translationClockFun (c : ℝ≥0 ≃o ℝ≥0) (δ η : ℝ≥0)
    (t : ℝ≥0) : ℝ≥0 :=
  if t ≤ translationRadius c δ η then (η / translationRadius c δ η) * t else c t - δ

lemma translationRadius_pos (c : ℝ≥0 ≃o ℝ≥0) {δ η : ℝ≥0} (hη : 0 < η) :
    0 < translationRadius c δ η := by
  by_contra! hr
  have heq := c.apply_symm_apply (δ + η)
  change c (translationRadius c δ η) = δ + η at heq
  have hr0 : translationRadius c δ η = 0 := nonpos_iff_eq_zero.mp hr
  rw [hr0] at heq
  have hc0 : c 0 = 0 := by simpa only [bot_eq_zero] using c.map_bot
  rw [hc0] at heq
  have hzero : δ + η = 0 := by simpa using heq.symm
  have hpos : 0 < δ + η := add_pos_of_nonneg_of_pos (zero_le) hη
  exact (ne_of_gt hpos) hzero

lemma translationClockFun_head (c : ℝ≥0 ≃o ℝ≥0) {δ η : ℝ≥0}
    {t : ℝ≥0} (ht : t ≤ translationRadius c δ η) :
    translationClockFun c δ η t = (η / translationRadius c δ η) * t := by
  simp [translationClockFun, ht]

lemma translationClockFun_tail (c : ℝ≥0 ≃o ℝ≥0) {δ η : ℝ≥0}
    (hη : 0 < η) {t : ℝ≥0} (ht : translationRadius c δ η ≤ t) :
    translationClockFun c δ η t = c t - δ := by
  by_cases h : t ≤ translationRadius c δ η
  · have heq : t = translationRadius c δ η := le_antisymm h ht
    subst t
    have hm : (η / translationRadius c δ η) * translationRadius c δ η = η := by
      exact div_mul_cancel₀ _ (translationRadius_pos c (δ := δ) hη).ne'
    rw [translationClockFun_head c h]
    have hc : c (translationRadius c δ η) = δ + η := c.apply_symm_apply _
    rw [hc]
    rw [hm, add_tsub_cancel_left]
  · simp [translationClockFun, h]

lemma translation_pos_tail (c : ℝ≥0 ≃o ℝ≥0) {δ η : ℝ≥0} (_hη : 0 < η)
    {t : ℝ≥0} (ht : translationRadius c δ η < t) : η < c t - δ := by
  have hc : c (translationRadius c δ η) = δ + η := c.apply_symm_apply _
  have hlt : δ + η < c t := by
    rw [← hc]
    exact c.strictMono ht
  rw [← NNReal.coe_lt_coe] at hlt ⊢
  rw [NNReal.coe_sub]
  · push_cast at hlt ⊢
    linarith
  · exact (le_add_of_nonneg_right zero_le).trans hlt.le

lemma strictMono_translationClockFun (c : ℝ≥0 ≃o ℝ≥0) {δ η : ℝ≥0}
    (hη : 0 < η) : StrictMono (translationClockFun c δ η) := by
  have hr := translationRadius_pos c (δ := δ) hη
  intro a b hab
  by_cases hb : b ≤ translationRadius c δ η
  · have ha : a ≤ translationRadius c δ η := hab.le.trans hb
    rw [translationClockFun_head c ha, translationClockFun_head c hb]
    exact mul_lt_mul_of_pos_left hab (div_pos hη hr)
  · have hrb : translationRadius c δ η < b := lt_of_not_ge hb
    rw [translationClockFun_tail c hη hrb.le]
    by_cases ha : a ≤ translationRadius c δ η
    · rw [translationClockFun_head c ha]
      have hle : (η / translationRadius c δ η) * a ≤ η := by
        have hmul := mul_le_mul_of_nonneg_left ha (div_nonneg hη.le hr.le)
        rwa [div_mul_cancel₀ _ hr.ne'] at hmul
      exact hle.trans_lt (translation_pos_tail c hη hrb)
    · have hra : translationRadius c δ η ≤ a := (lt_of_not_ge ha).le
      rw [translationClockFun_tail c hη hra]
      have hδa : δ ≤ c a := by
        have hc : c (translationRadius c δ η) = δ + η := c.apply_symm_apply _
        calc
          δ ≤ δ + η := le_add_of_nonneg_right zero_le
          _ = c (translationRadius c δ η) := hc.symm
          _ ≤ c a := c.monotone hra
      have hδb : δ ≤ c b := hδa.trans (c.monotone hab.le)
      exact tsub_lt_tsub_right_of_le hδa (c.strictMono hab)

lemma surjective_translationClockFun (c : ℝ≥0 ≃o ℝ≥0) {δ η : ℝ≥0}
    (hη : 0 < η) : Function.Surjective (translationClockFun c δ η) := by
  have hr := translationRadius_pos c (δ := δ) hη
  intro y
  by_cases hy : y ≤ η
  · refine ⟨(translationRadius c δ η / η) * y, ?_⟩
    have hbound : (translationRadius c δ η / η) * y ≤ translationRadius c δ η := by
      have hmul := mul_le_mul_of_nonneg_left hy (div_nonneg hr.le hη.le)
      rwa [div_mul_cancel₀ _ hη.ne'] at hmul
    rw [translationClockFun_head c hbound]
    apply NNReal.eq
    push_cast
    field_simp
  · have hcy : η ≤ y := (lt_of_not_ge hy).le
    refine ⟨c.symm (y + δ), ?_⟩
    have hbound : translationRadius c δ η ≤ c.symm (y + δ) := by
      rw [translationRadius, ← c.le_iff_le]
      simp only [c.apply_symm_apply]
      simpa only [add_comm] using add_le_add_right hcy δ
    rw [translationClockFun_tail c hη hbound, c.apply_symm_apply]
    exact add_tsub_cancel_right _ _

/-- A clock whose tail is the original path shifted by `δ`. -/
noncomputable def translationClock (c : ℝ≥0 ≃o ℝ≥0) (δ : ℝ≥0) {η : ℝ≥0} (hη : 0 < η) :
    ℝ≥0 ≃o ℝ≥0 :=
  (strictMono_translationClockFun c (δ := δ) (η := η) hη).orderIsoOfSurjective _
    (surjective_translationClockFun c (δ := δ) (η := η) hη)

@[simp] theorem translationClock_apply (c : ℝ≥0 ≃o ℝ≥0) (δ : ℝ≥0) {η : ℝ≥0} (hη : 0 < η)
    (t : ℝ≥0) : translationClock c δ hη t = translationClockFun c δ η t := rfl


private lemma dist_nnreal_zero (x : ℝ≥0) : dist x 0 = (x : ℝ) := by
  rw [NNReal.dist_eq]
  norm_num

/-- Small right translations preserve `J₁` convergence with the same càdlàg limit. -/
theorem J1Tendsto.translate_right {E : Type*} [PseudoMetricSpace E]
    {f : ℕ → ℝ≥0 → E} {g : ℝ≥0 → E} (h : J1Tendsto f g) (hg : IsCadlag g)
    {δ : ℕ → ℝ≥0} (hδ0 : ∀ n, 0 ≤ δ n) (hδ : Tendsto δ atTop (𝓝 0)) :
    J1Tendsto (fun n t => f n (t + δ n)) g := by
  classical
  obtain ⟨c, hc, hp⟩ := h
  let εn : ℕ → ℝ≥0 := fun n => 1 / (n + 1 : ℝ≥0)
  have hεnR : Tendsto (fun n => (εn n : ℝ)) atTop (𝓝 0) := by
    simpa only [εn, NNReal.coe_div, NNReal.coe_one, Nat.cast_add, Nat.cast_one, NNReal.coe_add, NNReal.coe_natCast] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hεn : Tendsto εn atTop (𝓝 0) := NNReal.tendsto_coe.mp hεnR
  let η : ℕ → ℝ≥0 := fun n => δ n + εn n
  have hηpos (n : ℕ) : 0 < η n := by
    dsimp [η]
    exact add_pos_of_nonneg_of_pos (hδ0 n) (by positivity)
  have hη : Tendsto η atTop (𝓝 0) := by
    simpa only [η, add_zero] using hδ.add hεn
  let r : ℕ → ℝ≥0 := fun n => translationRadius (c n) (δ n) (η n)
  let d : ℕ → ℝ≥0 ≃o ℝ≥0 := fun n => translationClock (c n) (δ n) (hηpos n)
  have hrpos (n : ℕ) : 0 < r n := by
    dsimp only [r]
    exact translationRadius_pos (c n) (δ := δ n) (hηpos n)
  have hr : Tendsto r atTop (𝓝 0) := by
    let src : ℕ → ℝ≥0 := fun n => δ n + η n
    have hsrc : Tendsto src atTop (𝓝 0) := by
      simpa only [src, add_zero] using hδ.add hη
    have hsrcR : Tendsto (fun n => (src n : ℝ)) atTop (𝓝 0) :=
      NNReal.tendsto_coe.mpr hsrc
    have hic := tendstoUniformly_orderIso_symm hc
    rw [Metric.tendstoUniformly_iff] at hic
    rw [Metric.tendsto_nhds] at hsrcR ⊢
    intro ε hε
    filter_upwards [hic (ε / 2) (half_pos hε), hsrcR (ε / 2) (half_pos hε)] with n hi hs
    have h1 : dist (r n) (src n) < ε / 2 := by
      rw [dist_comm]
      simpa only [r, src, translationRadius, id_eq] using hi (src n)
    have h2 : dist (src n) 0 < ε / 2 := by
      rw [NNReal.dist_eq]
      exact_mod_cast hs
    simpa only [add_halves] using dist_triangle (r n) (src n) 0 |>.trans_lt (add_lt_add h1 h2)
  have hdclock : TendstoUniformly (fun n t => d n t) id atTop := by
    rw [Metric.tendstoUniformly_iff] at hc ⊢
    intro ε hε
    filter_upwards [hc (ε / 2) (half_pos hε), hδ.eventually (Metric.ball_mem_nhds 0 (half_pos hε)),
      hη.eventually (Metric.ball_mem_nhds 0 (half_pos hε)),
      hr.eventually (Metric.ball_mem_nhds 0 (half_pos hε))] with n hn hδn hηn hrn t
    by_cases ht : t ≤ r n
    · rw [translationClock_apply, translationClockFun_head _ ht]
      have hbound : (η n / r n) * t ≤ η n := by
        have hm := mul_le_mul_of_nonneg_left ht (div_nonneg (hηpos n).le
          (hrpos n).le)
        rwa [div_mul_cancel₀ _ (hrpos n).ne'] at hm
      have habs : dist t ((η n / r n) * t) ≤ (r n : ℝ) + (η n : ℝ) := by
        rw [NNReal.dist_eq, abs_le]
        have htR : (t : ℝ) ≤ (r n : ℝ) := by exact_mod_cast ht
        have hdR : ((η n / r n) * t : ℝ) ≤ (η n : ℝ) := by exact_mod_cast hbound
        have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2
        have hd0 : (0 : ℝ) ≤ ((η n / r n) * t : ℝ) := by positivity
        constructor
        · calc
            -((r n : ℝ) + (η n : ℝ)) ≤ -((η n / r n * t : ℝ)) := by
              have he : (0 : ℝ) ≤ (r n : ℝ) := (r n).2
              have he' : ((η n / r n) * t : ℝ) ≤ (η n : ℝ) := hdR
              linarith
            _ ≤ (t : ℝ) - ((η n / r n) * t : ℝ) := by linarith
        · calc
            (t : ℝ) - ((η n / r n) * t : ℝ) ≤ (t : ℝ) := by linarith
            _ ≤ (r n : ℝ) + (η n : ℝ) := by
              have he : (0 : ℝ) ≤ (η n : ℝ) := (η n).2
              linarith
      apply habs.trans_lt
      norm_num [NNReal.dist_eq] at hrn hηn
      exact (add_lt_add hrn hηn).trans_eq (add_halves ε)
    · have hrle : r n ≤ t := (lt_of_not_ge ht).le
      rw [translationClock_apply, translationClockFun_tail _ (hηpos n) hrle]
      have hcge : δ n ≤ c n t := by
        calc
          δ n ≤ δ n + η n := le_add_of_nonneg_right zero_le
          _ = c n (r n) := (c n).apply_symm_apply _ |>.symm
          _ ≤ c n t := (c n).monotone hrle
      have hdelta : dist (c n t) (c n t - δ n) = (δ n : ℝ) := by
        rw [NNReal.dist_eq, NNReal.coe_sub hcge]
        rw [show (c n t : ℝ) - ((c n t : ℝ) - (δ n : ℝ)) = (δ n : ℝ) by ring]
        exact abs_of_nonneg (δ n).2
      have hdist : dist t (c n t - δ n) ≤ dist (c n t) t + (δ n : ℝ) := by
        calc
          dist t (c n t - δ n) ≤ dist t (c n t) + dist (c n t) (c n t - δ n) :=
            dist_triangle _ _ _
          _ = dist (c n t) t + (δ n : ℝ) := by rw [hdelta, dist_comm (c n t) t]
      have he : dist (c n t) t < ε / 2 := by simpa only [id_eq, dist_comm] using hn t
      have hcut : (δ n : ℝ) < ε / 2 := by
        norm_num [NNReal.dist_eq] at hδn
        exact hδn
      simpa only [id_eq, add_halves] using hdist.trans_lt (add_lt_add he hcut)
  refine ⟨d, hdclock, ?_⟩
  intro T
  have hg0 : ContinuousAt g 0 := by
    apply continuousAt_iff_continuous_left'_right'.mpr
    refine ⟨?_, hg.isRightContinuous 0⟩
    rw [show Iio (0 : ℝ≥0) = ∅ from Set.Iio_eq_empty_iff.mpr isMin_bot,
      ContinuousWithinAt, nhdsWithin_empty]
    exact bot_le
  have hsmall (θ : ℝ) (hθ : 0 < θ) : ∃ τ : ℝ≥0, 0 < τ ∧ ∀ s ∈ Iic τ, dist (g s) (g 0) < θ := by
    obtain ⟨τ, hτ, hball⟩ := Metric.continuousAt_iff.mp hg0 θ hθ
    let τ' : ℝ≥0 := ⟨τ / 2, by positivity⟩
    refine ⟨τ', by exact_mod_cast (half_pos hτ), fun s hs => hball ?_⟩
    have hsle : (s : ℝ) ≤ (τ' : ℝ) := by exact_mod_cast Set.mem_Iic.mp hs
    have hτ' : (τ' : ℝ) < τ := by change (τ : ℝ) / 2 < τ; exact half_lt_self hτ
    have hsR : dist s 0 = (s : ℝ) := by
      rw [NNReal.dist_eq]
      norm_num
    rw [hsR]
    exact hsle.trans_lt hτ'
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨τ, hτ, hgτ⟩ := hsmall (ε / 4) (by positivity)
  let U := max T τ
  have hpU := hp U
  rw [Metric.tendstoUniformlyOn_iff] at hpU
  filter_upwards [hpU (ε / 2) (half_pos hε),
    hr.eventually (Metric.ball_mem_nhds 0 hτ)] with n hn hrn t ht
  let S : ℝ≥0 := (c n).symm (d n t + δ n)
  have hraw : f n (d n t + δ n) = f n (c n S) := by
    change f n (d n t + δ n) = f n (c n ((c n).symm (d n t + δ n)))
    rw [(c n).apply_symm_apply]
  have hTail (htr : r n ≤ t) : S = t := by
    dsimp only [S]
    rw [translationClock_apply, translationClockFun_tail _ (hηpos n) htr]
    have hcge : δ n ≤ c n t := by
      calc
        δ n ≤ δ n + η n := le_add_of_nonneg_right zero_le
        _ = c n (r n) := (c n).apply_symm_apply _ |>.symm
        _ ≤ c n t := (c n).monotone htr
    rw [tsub_add_cancel_of_le hcge, (c n).symm_apply_apply]
  have hHead (htr : t ≤ r n) : S ≤ r n := by
    have hdt : d n t ≤ η n := by
      rw [translationClock_apply, translationClockFun_head _ htr]
      have hm := mul_le_mul_of_nonneg_left htr (div_nonneg (hηpos n).le (hrpos n).le)
      rwa [div_mul_cancel₀ _ (hrpos n).ne'] at hm
    have hub : d n t + δ n ≤ η n + δ n := add_le_add_left hdt (δ n)
    dsimp only [S]
    apply (c n).symm.monotone
    simpa only [r, translationRadius, add_comm] using hub
  have hSt : S ≤ max T τ := by
    by_cases htr : t ≤ r n
    · have hrbound : r n ≤ τ := by
        rw [dist_nnreal_zero] at hrn
        exact_mod_cast hrn.le
      exact (hHead htr).trans (hrbound.trans (le_max_right _ _))
    · rw [hTail ((lt_of_not_ge htr).le)]
      exact (Set.mem_Iic.mp ht).trans (le_max_left _ _)
  by_cases htr : t ≤ r n
  · have hlim := hn S hSt
    rw [← hraw] at hlim
    have hrnR : (r n : ℝ) < τ := by
      rw [dist_nnreal_zero] at hrn
      exact hrn
    have hct : dist t 0 < τ := by
      rw [dist_nnreal_zero]
      have htR : (t : ℝ) ≤ (r n : ℝ) := by exact_mod_cast htr
      exact htR.trans_lt hrnR
    have hcs : dist S 0 < τ := by
      rw [dist_nnreal_zero]
      have hsm : S ≤ r n := hHead htr
      have hrR : (r n : ℝ) < τ := by
        rw [dist_nnreal_zero] at hrn
        exact hrn
      have hsmR : (S : ℝ) ≤ (r n : ℝ) := by exact_mod_cast hsm
      exact hsmR.trans_lt hrR
    have htτ : t ≤ τ := by
      rw [dist_nnreal_zero] at hct
      exact_mod_cast hct.le
    have hsτ : S ≤ τ := by
      rw [dist_nnreal_zero] at hcs
      exact_mod_cast hcs.le
    have hgS : dist (g 0) (g S) < ε / 4 := by
      rw [dist_comm]
      exact hgτ S hsτ
    calc
      dist (g t) (f n (d n t + δ n)) ≤ dist (g t) (g 0) + dist (g 0) (g S) +
        dist (g S) (f n (d n t + δ n)) := dist_triangle4 _ _ _ _
      _ < ε / 4 + ε / 4 + ε / 2 :=
        add_lt_add (add_lt_add (hgτ t htτ) hgS) hlim
      _ = ε := by ring
  · have hrt : r n ≤ t := (lt_of_not_ge htr).le
    have hSeq : S = t := hTail hrt
    rw [hSeq] at hSt
    have hlim := hn t (Set.mem_Iic.mpr hSt)
    rw [hraw, hSeq]
    exact hlim.trans (half_lt_self hε)

end PlanarMapsGrowthFragmentations.K4Clocks

