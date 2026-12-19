/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.LampertiPathCells
public import PlanarMapsGrowthFragmentations.Limit.TailAtomlessRestart

/-!
# Deterministic restart of the Lamperti clock

The Lamperti clock after a raw-time cut is the sum of the elapsed clock and the clock of the
restarted driver, dilated by the exponential of the driver at the cut.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open BGW.Probability.TimeChange
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.LampertiRestart

open LampertiPath TailAtomless

variable {γ : ℝ} {y : ℝ≥0 → ℝ} {c : ℝ≥0}

/-- The real-valued exponential clock satisfies the deterministic restart identity. -/
theorem exponentialClock_add (hy : IsCadlag y) (s u : ℝ≥0) :
    exponentialClock γ y (s + u) = exponentialClock γ y s +
      Real.exp (γ * y s) * exponentialClock γ (futurePath y s) u := by
  let f : ℝ → ℝ := fun r => Real.exp (γ * y r.toNNReal)
  have hloc : LocallyIntegrable f volume :=
    exponentialClockLocallyIntegrable_of_isCadlag hy
  have hs : (0 : ℝ) ≤ s := s.2
  have hsu : (s : ℝ) ≤ ((s + u : ℝ≥0) : ℝ) := by exact_mod_cast le_add_right (le_refl s)
  have h0su : (0 : ℝ) ≤ ((s + u : ℝ≥0) : ℝ) := (s + u).2
  have hsplit : ∫ r in Ioc (0 : ℝ) ((s + u : ℝ≥0) : ℝ), f r =
      (∫ r in Ioc (0 : ℝ) (s : ℝ), f r) + ∫ r in Ioc (s : ℝ) (s + u : ℝ), f r := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hloc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
      (a := (0 : ℝ)) (b := (s : ℝ)) (c := ((s + u : ℝ≥0) : ℝ))
      (hloc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
    rw [intervalIntegral.integral_of_le hs, intervalIntegral.integral_of_le hsu,
      intervalIntegral.integral_of_le h0su] at h
    simpa only [NNReal.coe_add] using h.symm
  rw [exponentialClock, exponentialClock, hsplit]
  congr 1
  have hshift : (∫ r in (0 : ℝ)..(u : ℝ), f (r + s)) =
      ∫ r in (s : ℝ)..(s + u : ℝ), f r := by
    simpa only [zero_add, add_comm (u : ℝ) (s : ℝ)] using
      intervalIntegral.integral_comp_add_right f (a := (0 : ℝ))
      (b := (u : ℝ)) (s : ℝ)
  calc
    (∫ r in Ioc (s : ℝ) (s + u : ℝ), f r) = ∫ r in (s : ℝ)..(s + u : ℝ), f r :=
      (intervalIntegral.integral_of_le hsu).symm
    _ = ∫ r in (0 : ℝ)..(u : ℝ), f (r + s) := hshift.symm
    _ = ∫ r in Ioc (0 : ℝ) (u : ℝ), f (r + s) :=
      intervalIntegral.integral_of_le u.2
    _ = Real.exp (γ * y s) * exponentialClock γ (futurePath y s) u := by
      rw [exponentialClock, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with r hrmem
      have hr0 : 0 ≤ r := hrmem.1.le
      simp only [f, futurePath]
      have hr : r.toNNReal + s = (r + (s : ℝ)).toNNReal := by
        convert (Real.toNNReal_add hr0 s.2).symm using 1 <;> simp
      rw [← hr, ← Real.exp_add]
      congr 1
      ring_nf


/-- The multiplicative factor relating restarted Lamperti time to original Lamperti time. -/
noncomputable def timeFactor (γ : ℝ) (y : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ≥0 :=
  ⟨Real.exp (γ * y s), (Real.exp_pos _).le⟩

/-- The multiplicative factor relating restarted cell sizes to original cell sizes. -/
noncomputable def sizeFactor (y : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ≥0 :=
  ⟨Real.exp (y s), (Real.exp_pos _).le⟩

/-- The Lamperti time already elapsed at raw time `s`. -/
noncomputable def elapsedTime (γ : ℝ) (y : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ≥0 :=
  (clock γ y s).toNNReal

private theorem isCadlag_futurePath (hy : IsCadlag y) (s : ℝ≥0) :
    IsCadlag (futurePath y s) := by
  have hshift : IsCadlag (fun t => y (s + t)) := isCadlag_comp_monotone hy
    (continuous_const.add continuous_id) (fun _ _ h => add_le_add_right h s)
  exact hshift.sub IsCadlag.const

private theorem coe_timeFactor (γ : ℝ) (y : ℝ≥0 → ℝ) (s : ℝ≥0) :
    (timeFactor γ y s : ℝ≥0∞) = ENNReal.ofReal (Real.exp (γ * y s)) := by
  change ((NNReal.mk (Real.exp (γ * y s)) (Real.exp_pos _).le : ℝ≥0) : ℝ≥0∞) = _
  exact ENNReal.ofReal_coe_nnreal.symm

/-- The extended-nonnegative clock satisfies the restart identity. -/
theorem clock_add (hy : IsCadlag y) (s u : ℝ≥0) :
    clock γ y (s + u) = clock γ y s + (timeFactor γ y s : ℝ≥0∞) *
      clock γ (futurePath y s) u := by
  rw [clock_eq_exponentialClock hy, clock_eq_exponentialClock hy,
    clock_eq_exponentialClock (isCadlag_futurePath hy s), exponentialClock_add hy,
    ENNReal.ofReal_add (exponentialClock_nonneg γ y s)
      (mul_nonneg (Real.exp_pos _).le (exponentialClock_nonneg γ (futurePath y s) u)),
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [coe_timeFactor]

/-- The inverse clock after the elapsed time is the shifted inverse clock of the future. -/
theorem inverseClock_elapsed_add (hy : IsCadlag y) {s t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < lifetime γ (futurePath y s)) :
    inverseClock γ y (elapsedTime γ y s + timeFactor γ y s * t) =
      s + inverseClock γ (futurePath y s) t := by
  have hyf : IsCadlag (futurePath y s) := isCadlag_futurePath hy s
  have hclock : clock γ y (s + inverseClock γ (futurePath y s) t) =
      ((elapsedTime γ y s + timeFactor γ y s * t : ℝ≥0) : ℝ≥0∞) := by
    rw [clock_add hy, clock_inverseClock hyf ht]
    simp only [elapsedTime, ENNReal.coe_add, ENNReal.coe_toNNReal (clock_ne_top hy s),
      coe_timeFactor]
    rw [ENNReal.coe_mul, coe_timeFactor]
  apply inverseClock_eq_of_clock_eq hy
  · rw [← hclock]
    exact clock_lt_lifetime hy _
  · exact hclock

/-- Before the restarted lifetime, the original Lamperti path after the cut is the restarted
path multiplied by `exp (y s)`, with time dilated by `exp (γ y s)`. -/
theorem lamperti_elapsed_add (hy : IsCadlag y) {s t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < lifetime γ (futurePath y s)) :
    lamperti γ y (elapsedTime γ y s + timeFactor γ y s * t) =
      sizeFactor y s * lamperti γ (futurePath y s) t := by
  have hyf : IsCadlag (futurePath y s) := isCadlag_futurePath hy s
  have hclock : clock γ y (s + inverseClock γ (futurePath y s) t) =
      ((elapsedTime γ y s + timeFactor γ y s * t : ℝ≥0) : ℝ≥0∞) := by
    rw [clock_add hy, clock_inverseClock hyf ht]
    simp only [elapsedTime, ENNReal.coe_add, ENNReal.coe_toNNReal (clock_ne_top hy s),
      coe_timeFactor]
    rw [ENNReal.coe_mul, coe_timeFactor]
  have hlive : ((elapsedTime γ y s + timeFactor γ y s * t : ℝ≥0) : ℝ≥0∞) <
      lifetime γ y := by
    rw [← hclock]
    exact clock_lt_lifetime hy _
  rw [lamperti_eq_exp hy hlive, lamperti_eq_exp hyf ht, inverseClock_elapsed_add hy ht]
  change Real.exp (y (s + inverseClock γ (futurePath y s) t)) =
    Real.exp (y s) * Real.exp (y (s + inverseClock γ (futurePath y s) t) - y s)
  rw [← Real.exp_add]
  congr 1
  ring


private theorem leftLim_futurePath (hy : IsCadlag y) {s u : ℝ≥0} (hu : 0 < u) :
    Function.leftLim (futurePath y s) u = Function.leftLim y (s + u) - y s := by
  let _ : (𝓝[<] u).NeBot := nhdsWithin_Iio_neBot' ⟨0, hu⟩ le_rfl
  have hshift : IsCadlag (fun t => y (s + t)) := isCadlag_comp_monotone hy
    (continuous_const.add continuous_id) (fun _ _ h => add_le_add_right h s)
  have hleftShift : Function.leftLim (fun t => y (s + t)) u = Function.leftLim y (s + u) := by
    apply leftLim_eq_of_tendsto
    apply (hy.tendsto_nhdsLT_leftLim (s + u)).comp
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (show Continuous (fun v : ℝ≥0 => s + v) from
        continuous_const.add continuous_id).continuousAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with v hv
    change s + v < s + u
    exact add_lt_add_right hv s
  apply leftLim_eq_of_tendsto
  have hlim := (hshift.tendsto_nhdsLT_leftLim u).sub
    (tendsto_const_nhds : Tendsto (fun _ : ℝ≥0 => y s) (𝓝[<] u) (𝓝 (y s)))
  rw [hleftShift] at hlim
  exact hlim

/-- At a future raw clock reading strictly after the cut, downward jumps of the original and
restarted Lamperti transforms have the same size and time scaling. The boundary `u = 0` is
excluded: its jump belongs to the deleted part of the original system. -/
theorem drop_lamperti_elapsed_clock (hy : IsCadlag y) {s u : ℝ≥0} (hu : 0 < u) :
    drop (lamperti γ y) (elapsedTime γ y s + timeFactor γ y s *
      (clock γ (futurePath y s) u).toNNReal) =
      sizeFactor y s * drop (lamperti γ (futurePath y s))
        (clock γ (futurePath y s) u).toNNReal := by
  have hyf : IsCadlag (futurePath y s) := isCadlag_futurePath hy s
  have hcast : ((elapsedTime γ y s + timeFactor γ y s *
      (clock γ (futurePath y s) u).toNNReal : ℝ≥0) : ℝ≥0∞) = clock γ y (s + u) := by
    rw [clock_add hy]
    simp only [elapsedTime, ENNReal.coe_add, ENNReal.coe_toNNReal (clock_ne_top hy s)]
    rw [ENNReal.coe_mul, coe_timeFactor, ENNReal.coe_toNNReal (clock_ne_top hyf u)]
  have htime : elapsedTime γ y s + timeFactor γ y s *
      (clock γ (futurePath y s) u).toNNReal = (clock γ y (s + u)).toNNReal := by
    have h := congrArg ENNReal.toNNReal hcast
    simpa only [ENNReal.coe_toNNReal (clock_ne_top hy (s + u)), ENNReal.toNNReal_coe] using h
  rw [htime, drop_lamperti_clock hy, drop_lamperti_clock hyf, leftLim_futurePath hy hu]
  change Real.exp (Function.leftLim y (s + u)) - Real.exp (y (s + u)) =
    Real.exp (y s) * (Real.exp (Function.leftLim y (s + u) - y s) -
      Real.exp (y (s + u) - y s))
  rw [show Function.leftLim y (s + u) = y s + (Function.leftLim y (s + u) - y s) by ring,
    show y (s + u) = y s + (y (s + u) - y s) by ring, Real.exp_add, Real.exp_add]
  ring_nf


private theorem leftLim_time_mul {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    (hc : 0 < c) (t : ℝ≥0) :
    Function.leftLim (fun r => f (c * r)) t = Function.leftLim f (c * t) := by
  by_cases ht : t = 0
  · subst t
    simp only [mul_zero, leftLim_eq_of_isBot (a := (0 : ℝ≥0)) isBot_bot]
  · have ht0 : 0 < t := bot_lt_iff_ne_bot.mpr ht
    let _ : (𝓝[<] t).NeBot := nhdsWithin_Iio_neBot' ⟨0, ht0⟩ le_rfl
    apply leftLim_eq_of_tendsto
    apply (hf.tendsto_nhdsLT_leftLim (c * t)).comp
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_const.mul continuous_id).continuousAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact strictMono_mul_left_of_pos hc hr

private theorem drop_time_mul {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (hc : 0 < c) (t : ℝ≥0) :
    drop (fun r => f (c * r)) t = drop f (c * t) := by
  rw [drop, drop, leftLim_time_mul hf hc]

/-- The root-cell time of the raw driver cut. -/
noncomputable def rootCutTime (γ : ℝ) (c : ℝ≥0) (y : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ≥0 :=
  elapsedTime γ y s / c

/-- The restarted lifetime, translated and dilated, equals the original lifetime. -/
theorem lifetime_eq_elapsed_add (hy : IsCadlag y) (s : ℝ≥0) :
    lifetime γ y = (elapsedTime γ y s : ℝ≥0∞) +
      (timeFactor γ y s : ℝ≥0∞) * lifetime γ (futurePath y s) := by
  have hleft := (tendsto_clock_atTop (γ := γ) hy).comp
    (tendsto_atTop_mono (fun u : ℝ≥0 => self_le_add_left u s) tendsto_id)
  have hcont : Continuous fun x : ℝ≥0∞ =>
      (elapsedTime γ y s : ℝ≥0∞) + (timeFactor γ y s : ℝ≥0∞) * x :=
    continuous_const.add (ENNReal.continuous_const_mul ENNReal.coe_ne_top)
  have hright := hcont.continuousAt.tendsto.comp
    (tendsto_clock_atTop (γ := γ) (isCadlag_futurePath hy s))
  refine tendsto_nhds_unique hleft (hright.congr fun u => ?_)
  simp only [Function.comp_apply]
  rw [clock_add hy, elapsedTime,
    ENNReal.coe_toNNReal (clock_ne_top hy s)]

/-- Root-cell restart, with the age speed `c` taken into account. -/
theorem cell_nil_elapsed_add (hy : IsCadlag y) (hc : 0 < c) {s t : ℝ≥0}
    (ht : ((c * t : ℝ≥0) : ℝ≥0∞) < lifetime γ (futurePath y s)) :
    cell γ c (fun _ : Ulam => y) [] (rootCutTime γ c y s + timeFactor γ y s * t) =
      sizeFactor y s * cell γ c (fun _ : Ulam => futurePath y s) [] t := by
  have htime : c * (rootCutTime γ c y s + timeFactor γ y s * t) =
      elapsedTime γ y s + timeFactor γ y s * (c * t) := by
    dsimp only [rootCutTime]
    apply NNReal.eq
    push_cast
    field_simp
  simp only [cell, htime]
  rw [lamperti_elapsed_add hy (t := c * t) ht]

/-- Root-cell restart at every age, including ages after absorption. -/
theorem cell_nil_elapsed_add_all (hy : IsCadlag y) (hc : 0 < c) (s t : ℝ≥0) :
    cell γ c (fun _ : Ulam => y) [] (rootCutTime γ c y s + timeFactor γ y s * t) =
      sizeFactor y s * cell γ c (fun _ : Ulam => futurePath y s) [] t := by
  by_cases ht : ((c * t : ℝ≥0) : ℝ≥0∞) < lifetime γ (futurePath y s)
  · exact cell_nil_elapsed_add hy hc ht
  · have htime : c * (rootCutTime γ c y s + timeFactor γ y s * t) =
        elapsedTime γ y s + timeFactor γ y s * (c * t) := by
      dsimp only [rootCutTime]
      rw [mul_add, mul_div_cancel₀ _ hc.ne', mul_left_comm]
    have h := add_le_add_right (mul_le_mul_of_nonneg_left (le_of_not_gt ht)
      (zero_le : 0 ≤ (timeFactor γ y s : ℝ≥0∞))) (elapsedTime γ y s : ℝ≥0∞)
    rw [← lifetime_eq_elapsed_add hy s, ← ENNReal.coe_mul, ← ENNReal.coe_add, ← htime] at h
    simp only [cell, lamperti_eq_zero h, lamperti_eq_zero (le_of_not_gt ht), mul_zero]

/-- At every strictly post-cut age, the drop scales by the root size at the cut. -/
theorem drop_cell_nil_elapsed_add (hy : IsCadlag y) (hdecay : Tendsto y atTop atBot)
    (hc : 0 < c) (s : ℝ≥0) {t : ℝ≥0} (ht : 0 < t) :
    drop (cell γ c (fun _ : Ulam => y) [])
        (rootCutTime γ c y s + timeFactor γ y s * t) =
      sizeFactor y s * drop (cell γ c (fun _ : Ulam => futurePath y s) []) t := by
  let f := cell γ c (fun _ : Ulam => y) []
  let g := cell γ c (fun _ : Ulam => futurePath y s) []
  let a := rootCutTime γ c y s
  let d := timeFactor γ y s
  let x : ℝ := sizeFactor y s
  have hd : 0 < d := Real.exp_pos _
  have hf : IsCadlag f :=
    isCadlag_comp_monotone (isCadlag_lamperti hy hdecay)
      (continuous_const.mul continuous_id) (fun _ _ h => mul_le_mul_of_nonneg_left h c.2)
  have hdecay' : Tendsto (futurePath y s) atTop atBot := by
    rw [tendsto_atTop_atBot] at hdecay ⊢
    intro b
    obtain ⟨r, hr⟩ := hdecay (b + y s)
    refine ⟨r, fun u hu => ?_⟩
    exact sub_le_iff_le_add.mpr (hr (s + u) (hu.trans (self_le_add_left u s)))
  have hg : IsCadlag g :=
    isCadlag_comp_monotone (isCadlag_lamperti (isCadlag_futurePath hy s) hdecay')
      (continuous_const.mul continuous_id) (fun _ _ h => mul_le_mul_of_nonneg_left h c.2)
  have hmap : Tendsto (fun u => a + d * u) (𝓝[<] t) (𝓝[<] (a + d * t)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_const.add (continuous_const.mul continuous_id)).continuousAt.tendsto
      |>.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact add_lt_add_right (strictMono_mul_left_of_pos hd (show u < t from hu)) a
  let _ : (𝓝[<] t).NeBot := nhdsWithin_Iio_neBot' ⟨0, ht⟩ le_rfl
  have hfg (u : ℝ≥0) : f (a + d * u) = x * g u := cell_nil_elapsed_add_all hy hc s u
  have hlim : leftLim f (a + d * t) = x * leftLim g t := by
    apply tendsto_nhds_unique ((hf.tendsto_nhdsLT_leftLim _).comp hmap)
    exact (tendsto_const_nhds.mul (hg.tendsto_nhdsLT_leftLim t)).congr (fun u => (hfg u).symm)
  change leftLim f (a + d * t) - f (a + d * t) = x * (leftLim g t - g t)
  rw [hlim, hfg, mul_sub]

/-- At future raw clock readings strictly after the cut, the root cell's ranked-drop law is
transported by the same time and size factors. -/
theorem drop_cell_nil_elapsed_clock (hy : IsCadlag y)
    (hdecay : Tendsto y atTop atBot) (hc : 0 < c) {s u : ℝ≥0} (hu : 0 < u) :
    drop (cell γ c (fun _ : Ulam => y) [])
      (rootCutTime γ c y s + timeFactor γ y s *
        ((clock γ (futurePath y s) u).toNNReal / c)) =
      sizeFactor y s * drop (cell γ c (fun _ : Ulam => futurePath y s) [])
        ((clock γ (futurePath y s) u).toNNReal / c) := by
  have htime : c * (rootCutTime γ c y s + timeFactor γ y s *
      ((clock γ (futurePath y s) u).toNNReal / c)) =
      elapsedTime γ y s + timeFactor γ y s * (clock γ (futurePath y s) u).toNNReal := by
    dsimp only [rootCutTime]
    apply NNReal.eq
    push_cast
    field_simp
  have hyf : IsCadlag (futurePath y s) := isCadlag_futurePath hy s
  have hdecayf : Tendsto (futurePath y s) atTop atBot := by
    rw [tendsto_atTop_atBot] at hdecay ⊢
    intro b
    obtain ⟨a, ha⟩ := hdecay (b + y s)
    refine ⟨a, fun t ht => ?_⟩
    have hst : a ≤ s + t := ht.trans (self_le_add_left t s)
    have hle := ha (s + t) hst
    dsimp only [futurePath]
    linarith
  simp only [cell]
  rw [drop_time_mul (isCadlag_lamperti hy hdecay) hc,
    drop_time_mul (isCadlag_lamperti hyf hdecayf) hc, htime]
  rw [mul_div_cancel₀ _ hc.ne']
  exact drop_lamperti_elapsed_clock hy hu


/-- No equivalence can reindex a full forest into a proper subset of its words. In particular,
a full-forest restart that discards a nonempty collection of pre-cut words cannot be implemented
by `NonRoot ≃ NonRoot`; the appropriate reindexing is an injection, with a separate probabilistic
independence argument. -/
theorem not_equiv_range_subset_of_notMem {α : Type*} {A : Set α} {a : α}
    (ha : a ∉ A) (e : α ≃ α) : ¬ (∀ u, e u ∈ A) := by
  intro h
  have hmem := h (e.symm a)
  rw [e.apply_symm_apply] at hmem
  exact ha hmem

end PlanarMapsGrowthFragmentations.LampertiRestart
