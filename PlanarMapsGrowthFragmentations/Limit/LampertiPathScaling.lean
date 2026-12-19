/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.LampertiPathJumps

/-!
# Time and space scaling of Lamperti paths

Multiplication by a positive initial size and a positive linear time change preserves all the path
regularity needed in the cell recursion.
-/

@[expose] public section

open Filter Function Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.LampertiPath

variable {γ : ℝ} {y : ℝ≥0 → ℝ}

private theorem isCadlag_comp_strictMono {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    {q : ℝ≥0 → ℝ≥0} (hq : Continuous q) (hmono : StrictMono q) :
    IsCadlag (fun t => f (q t)) := by
  constructor
  · intro t
    exact (hf.isRightContinuous (q t)).comp hq.continuousAt.continuousWithinAt
      (fun _ hu => hmono hu)
  · intro t
    obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT (q t)
    refine ⟨l, hl.comp ?_⟩
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_nhdsWithin_of_tendsto_nhds hq.continuousAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact hmono hu

private theorem leftLim_comp_strictMono {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    {q : ℝ≥0 → ℝ≥0} (hq : Continuous q) (hmono : StrictMono q) (hq0 : q 0 = 0) (t : ℝ≥0) :
    Function.leftLim (fun s => f (q s)) t = Function.leftLim f (q t) := by
  by_cases ht : t = 0
  · subst t
    rw [hq0, leftLim_eq_of_isBot (f := f) (a := 0) isBot_bot,
      leftLim_eq_of_isBot (f := fun s => f (q s)) (a := 0) isBot_bot]
    exact congrArg f hq0
  · have ht0 : 0 < t := bot_lt_iff_ne_bot.mpr ht
    let _ : (𝓝[<] t).NeBot := nhdsWithin_Iio_neBot' ⟨0, ht0⟩ le_rfl
    apply leftLim_eq_of_tendsto
    apply (hf.tendsto_nhdsLT_leftLim (q t)).comp
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_nhdsWithin_of_tendsto_nhds hq.continuousAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact hmono hu

private theorem leftLim_const_mul {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (x : ℝ) (t : ℝ≥0) :
    Function.leftLim (fun s => x * f s) t = x * Function.leftLim f t := by
  by_cases ht : t = 0
  · subst t
    rw [leftLim_eq_of_isBot (f := f) (a := 0) isBot_bot,
      leftLim_eq_of_isBot (f := fun s => x * f s) (a := 0) isBot_bot]
  · have ht0 : 0 < t := bot_lt_iff_ne_bot.mpr ht
    let _ : (𝓝[<] t).NeBot := nhdsWithin_Iio_neBot' ⟨0, ht0⟩ le_rfl
    exact leftLim_eq_of_tendsto ((hf.tendsto_nhdsLT_leftLim t).const_mul x)

private theorem drop_comp_strictMono {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    {q : ℝ≥0 → ℝ≥0} (hq : Continuous q) (hmono : StrictMono q) (hq0 : q 0 = 0) (t : ℝ≥0) :
    drop (fun s => f (q s)) t = drop f (q t) := by
  rw [drop, drop, leftLim_comp_strictMono hf hq hmono hq0]

private theorem drop_const_mul {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (x : ℝ) (t : ℝ≥0) :
    drop (fun s => x * f s) t = x * drop f t := by
  rw [drop, drop, leftLim_const_mul hf]
  ring

private theorem drop_lamperti_dead (hy : IsCadlag y) (hdecay : Tendsto y atTop atBot)
    (hlife : lifetime γ y ≠ ⊤) {t : ℝ≥0} (ht : ¬(t : ℝ≥0∞) < lifetime γ y) :
    drop (lamperti γ y) t = 0 := by
  have hdead : (lifetime γ y).toNNReal ≤ t := by
    simpa using ENNReal.toNNReal_mono (by simp : (t : ℝ≥0∞) ≠ ⊤) (le_of_not_gt ht)
  rcases hdead.eq_or_lt with heq | hlt
  · rw [← heq]
    exact drop_lamperti_lifetime hy hdecay hlife
  · have habs : ∀ r ≥ (lifetime γ y).toNNReal, lamperti γ y r = 0 := by
      intro r hr
      apply lamperti_eq_zero
      rw [← ENNReal.coe_toNNReal hlife]
      exact_mod_cast hr
    exact drop_eq_zero_of_absorbed habs hlt

/-- The Lamperti transform has no upward jump when its driving path has none. -/
theorem drop_lamperti_nonneg (hy : IsCadlag y) (hdecay : Tendsto y atTop atBot)
    (hlife : lifetime γ y ≠ ⊤) (hyj : ∀ t, 0 ≤ drop y t) (t : ℝ≥0) :
    0 ≤ drop (lamperti γ y) t := by
  by_cases ht : (t : ℝ≥0∞) < lifetime γ y
  · have heq := (ENNReal.toNNReal_eq_toNNReal_iff'
      (x := (t : ℝ≥0∞)) (y := clock γ y (inverseClock γ y t))
      (by simp) (clock_ne_top hy _)).mpr (clock_inverseClock hy ht).symm
    have heq' : t = (clock γ y (inverseClock γ y t)).toNNReal := by simpa using heq
    rw [heq']
    exact drop_lamperti_clock_nonneg hy hyj _
  · rw [drop_lamperti_dead hy hdecay hlife ht]

private theorem clock_time_injective (hy : IsCadlag y) :
    Injective (fun s : ℝ≥0 => (clock γ y s).toNNReal) := by
  intro a b hab
  change (clock γ y a).toNNReal = (clock γ y b).toNNReal at hab
  have h := congrArg (inverseClock γ y) hab
  simpa only [inverseClock_clock hy] using h

/-- Infinitely many driving jumps give infinitely many Lamperti jumps. -/
theorem infinite_drop_lamperti (hy : IsCadlag y)
    (hinf : {t | 0 < drop y t}.Infinite) :
    {t | 0 < drop (lamperti γ y) t}.Infinite := by
  apply ((hinf.image (f := fun s : ℝ≥0 => (clock γ y s).toNNReal)
    (clock_time_injective (γ := γ) hy).injOn)).mono
  rintro t ⟨s, hs, rfl⟩
  exact (drop_lamperti_clock_pos_iff hy s).mpr hs

/-- Distinct Lamperti drop sizes in the driving path give distinct sizes after time change. -/
theorem injOn_drop_lamperti (hy : IsCadlag y) (hdecay : Tendsto y atTop atBot)
    (hlife : lifetime γ y ≠ ⊤)
    (hties : InjOn (fun s => Real.exp (Function.leftLim y s) - Real.exp (y s))
      {t | 0 < drop y t}) :
    InjOn (drop (lamperti γ y)) {t | 0 < drop (lamperti γ y) t} := by
  intro r hr s hs heq
  obtain ⟨a, rfl, ha⟩ := (drop_lamperti_pos_iff_exists hy hdecay hlife r).mp hr
  obtain ⟨b, rfl, hb⟩ := (drop_lamperti_pos_iff_exists hy hdecay hlife s).mp hs
  rw [drop_lamperti_clock hy, drop_lamperti_clock hy] at heq
  rw [hties ha hb heq]

/-- A scaled Lamperti path, with initial size `x` and linear time change `x^(-γ) * c`. -/
noncomputable def scaled (γ : ℝ) (y : ℝ≥0 → ℝ) (x c : ℝ≥0) (t : ℝ≥0) : ℝ :=
  x * lamperti γ y (x ^ (-γ) * c * t)

private theorem scalingFactor_pos {x c : ℝ≥0} (hx : 0 < x) (hc : 0 < c) (γ : ℝ) :
    0 < x ^ (-γ) * c := mul_pos (NNReal.rpow_pos hx) hc

private theorem scalingTime_strictMono {x c : ℝ≥0} (hx : 0 < x) (hc : 0 < c) :
    StrictMono (fun t : ℝ≥0 => x ^ (-γ) * c * t) := by
  intro a b hab
  exact mul_lt_mul_of_pos_left hab (scalingFactor_pos hx hc γ)

/-- Drops after positive space and time scaling are the scaled drops of the parent. -/
theorem drop_scaled (hy : IsCadlag y) (hdecay : Tendsto y atTop atBot)
    {x c : ℝ≥0} (hx : 0 < x) (hc : 0 < c) (t : ℝ≥0) :
    drop (scaled γ y x c) t =
      x * drop (lamperti γ y) (x ^ (-γ) * c * t) := by
  have hL : IsCadlag (fun t : ℝ≥0 =>
      lamperti γ y (x ^ (-γ) * c * t)) :=
    isCadlag_comp_strictMono (isCadlag_lamperti hy hdecay)
      (continuous_const.mul continuous_id) (scalingTime_strictMono hx hc)
  have hdrop := drop_comp_strictMono (f := lamperti γ y) (q := fun t : ℝ≥0 => x ^ (-γ) * c * t)
    (isCadlag_lamperti hy hdecay) (continuous_const.mul continuous_id)
    (scalingTime_strictMono hx hc) (by simp) t
  unfold scaled
  rw [drop_const_mul hL, hdrop]

/-- Positive space and time scaling preserves cadlag regularity. -/
theorem isCadlag_scaled (hy : IsCadlag y) (hdecay : Tendsto y atTop atBot)
    {x c : ℝ≥0} (hx : 0 < x) (hc : 0 < c) : IsCadlag (scaled γ y x c) := by
  have hL : IsCadlag (fun t : ℝ≥0 => lamperti γ y (x ^ (-γ) * c * t)) :=
    isCadlag_comp_strictMono (isCadlag_lamperti hy hdecay)
      (continuous_const.mul continuous_id) (scalingTime_strictMono hx hc)
  exact hL.continuous_comp (continuous_const_mul (x : ℝ))

/-- Positive scaling has no upward jumps if the parent has none. -/
theorem drop_scaled_nonneg (hy : IsCadlag y) (hdecay : Tendsto y atTop atBot)
    {x c : ℝ≥0} (hx : 0 < x) (hc : 0 < c) (hparent : ∀ t, 0 ≤ drop (lamperti γ y) t)
    (t : ℝ≥0) : 0 ≤ drop (scaled γ y x c) t := by
  rw [drop_scaled hy hdecay hx hc]
  exact mul_nonneg hx.le (hparent _)

/-- Positive scaling preserves distinct positive drop sizes. -/
theorem injOn_drop_scaled (hy : IsCadlag y) (hdecay : Tendsto y atTop atBot)
    {x c : ℝ≥0} (hx : 0 < x) (hc : 0 < c)
    (hties : InjOn (drop (lamperti γ y)) {t | 0 < drop (lamperti γ y) t}) :
    InjOn (drop (scaled γ y x c)) {t | 0 < drop (scaled γ y x c) t} := by
  intro a ha b hb heq
  rw [drop_scaled hy hdecay hx hc, drop_scaled hy hdecay hx hc] at heq
  have hxR : (x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  have heq' := mul_left_cancel₀ hxR heq
  have ha' : 0 < drop (lamperti γ y) (x ^ (-γ) * c * a) := by
    have : 0 < x * drop (lamperti γ y) (x ^ (-γ) * c * a) := by
      rw [← drop_scaled hy hdecay hx hc]
      exact ha
    exact (mul_pos_iff_of_pos_left (show (0 : ℝ) < x by exact_mod_cast hx)).mp this
  have hb' : 0 < drop (lamperti γ y) (x ^ (-γ) * c * b) := by
    have : 0 < x * drop (lamperti γ y) (x ^ (-γ) * c * b) := by
      rw [← drop_scaled hy hdecay hx hc]
      exact hb
    exact (mul_pos_iff_of_pos_left (show (0 : ℝ) < x by exact_mod_cast hx)).mp this
  exact (scalingTime_strictMono (γ := γ) hx hc).injective (hties ha' hb' heq')

/-- Positive time scaling preserves an infinite set of positive jumps. -/
theorem infinite_drop_scaled (hy : IsCadlag y) (hdecay : Tendsto y atTop atBot)
    {x c : ℝ≥0} (hx : 0 < x) (hc : 0 < c)
    (hinf : {t | 0 < drop (lamperti γ y) t}.Infinite) :
    {t | 0 < drop (scaled γ y x c) t}.Infinite := by
  let d : ℝ≥0 := x ^ (-γ) * c
  have hd : 0 < d := scalingFactor_pos hx hc γ
  have hdivinj : Injective (fun s : ℝ≥0 => s / d) := by
    intro a b hab
    have h := congrArg (fun z : ℝ≥0 => d * z) hab
    simpa only [mul_div_cancel₀ _ hd.ne'] using h
  apply ((hinf.image (f := fun s : ℝ≥0 => s / d) hdivinj.injOn)).mono
  rintro t ⟨s, hs, rfl⟩
  change 0 < drop (lamperti γ y) s at hs
  change 0 < drop (scaled γ y x c) (s / d)
  rw [drop_scaled hy hdecay hx hc]
  change 0 < (x : ℝ) * drop (lamperti γ y) (d * (s / d))
  rw [mul_div_cancel₀ _ hd.ne']
  exact mul_pos hx hs

/-- Positive space and time scaling preserves all deterministic regularity used by cells. -/
theorem scaled_regularity (hy : IsCadlag y) (hy0 : y 0 = 0) (hdecay : Tendsto y atTop atBot)
    (hlife : lifetime γ y ≠ ⊤) {x c : ℝ≥0} (hx : 0 < x) (hc : 0 < c)
    (hnonneg : ∀ t, 0 ≤ drop (lamperti γ y) t)
    (hinf : {t | 0 < drop (lamperti γ y) t}.Infinite)
    (hties : InjOn (drop (lamperti γ y)) {t | 0 < drop (lamperti γ y) t}) :
    (0 < scaled γ y x c 0 ∧ IsCadlag (scaled γ y x c) ∧
      (∀ t, 0 ≤ drop (scaled γ y x c) t) ∧
      (∃ T : ℝ≥0, 0 < T ∧ (∀ t < T, 0 < scaled γ y x c t) ∧
        (∀ t ≥ T, scaled γ y x c t = 0) ∧ drop (scaled γ y x c) T = 0) ∧
      InjOn (drop (scaled γ y x c)) {t | 0 < drop (scaled γ y x c) t}) ∧
      {t | 0 < drop (scaled γ y x c) t}.Infinite := by
  have hd : 0 < x ^ (-γ) * c := scalingFactor_pos hx hc γ
  let d : ℝ≥0 := x ^ (-γ) * c
  let T : ℝ≥0 := (lifetime γ y).toNNReal
  let S : ℝ≥0 := T / d
  have hT : 0 < T := ENNReal.toNNReal_pos (lifetime_pos hy).ne' hlife
  have hS : 0 < S := div_pos hT hd
  have hdS : d * S = T := by
    dsimp only [S]
    rw [mul_div_cancel₀ _ hd.ne']
  have hpos : T.1 = (lifetime γ y).toReal := rfl
  refine ⟨⟨?_, isCadlag_scaled hy hdecay hx hc, drop_scaled_nonneg hy hdecay hx hc hnonneg,
    ⟨S, hS, ?_, ?_, ?_⟩, injOn_drop_scaled hy hdecay hx hc hties⟩,
    infinite_drop_scaled hy hdecay hx hc hinf⟩
  · have hxR : (0 : ℝ) < x := by exact_mod_cast hx
    have hone : 0 < lamperti γ y 0 := by rw [lamperti_zero hy hy0]; norm_num
    simpa [scaled] using mul_pos hxR hone
  · intro t ht
    have hdt : d * t < T := by
      have h := (scalingTime_strictMono (γ := γ) hx hc) ht
      change d * t < d * S at h
      exact h.trans_le hdS.le
    have hdt' : ((d * t : ℝ≥0) : ℝ≥0∞) < lifetime γ y := by
      have heq : (T : ℝ≥0∞) = lifetime γ y := ENNReal.coe_toNNReal hlife
      rw [← heq]
      exact_mod_cast hdt
    exact mul_pos hx (lamperti_pos hy hdt')
  · intro t ht
    have hdt : T ≤ d * t := by
      have h' : T / d ≤ t := ht
      exact (div_le_iff₀ hd).mp h' |>.trans_eq (mul_comm t d)
    have hdt' : lifetime γ y ≤ ((d * t : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.coe_toNNReal hlife]
      exact_mod_cast hdt
    simp only [scaled]
    change (x : ℝ) * lamperti γ y (d * t) = 0
    rw [lamperti_eq_zero hdt', mul_zero]
  · rw [drop_scaled hy hdecay hx hc]
    change (x : ℝ) * drop (lamperti γ y) (d * S) = 0
    rw [hdS, show drop (lamperti γ y) T = 0 from drop_lamperti_lifetime hy hdecay hlife,
      mul_zero]


end PlanarMapsGrowthFragmentations.LampertiPath
