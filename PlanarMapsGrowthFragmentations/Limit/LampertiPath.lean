/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Skorokhod.JumpDetection
public import PlanarMapsGrowthFragmentations.Defs.CellSystem
public import BGW.Probability.TimeChange.AbsorbedConvergenceAux
public import SelfSimilarMarkovChains.MainStatements

/-!
# Deterministic paths of the Lamperti transform

This file develops the clock and inverse-clock interface for the definition of the Lamperti
transform used by the project, and proves continuous absorption for a driving path tending to
`−∞`.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.LampertiPath

open BGW.Probability.TimeChange BGW.Skorokhod


variable {γ : ℝ} {y : ℝ≥0 → ℝ}

theorem clock_eq_exponentialClock (hy : IsCadlag y) (u : ℝ≥0) :
    clock γ y u = ENNReal.ofReal (exponentialClock γ y u) := by
  rw [clock, exponentialClock]
  symm
  apply ofReal_integral_eq_lintegral_ofReal
  · exact ((exponentialClockLocallyIntegrable_of_isCadlag hy).integrableOn_isCompact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  · exact Eventually.of_forall fun s => (Real.exp_pos (γ * y s.toNNReal)).le

theorem lifetime_eq_exponentialClockLifetime (hy : IsCadlag y) :
    lifetime γ y = exponentialClockLifetime γ y := by
  exact (exponentialClockLifetime_eq_lintegral
    (exponentialClockLocallyIntegrable_of_isCadlag hy)).symm

theorem clock_ne_top (hy : IsCadlag y) (u : ℝ≥0) : clock γ y u ≠ ⊤ := by
  rw [clock_eq_exponentialClock hy]
  exact ENNReal.ofReal_ne_top

private theorem monotone_clock (hy : IsCadlag y) : Monotone (clock γ y) := by
  intro u v huv
  rw [clock_eq_exponentialClock hy, clock_eq_exponentialClock hy]
  exact ENNReal.ofReal_mono
    (monotone_exponentialClock (exponentialClockLocallyIntegrable_of_isCadlag hy) huv)

private theorem lifetime_eq_iSup_clock (hy : IsCadlag y) :
    lifetime γ y = ⨆ u, clock γ y u := by
  rw [lifetime_eq_exponentialClockLifetime hy, exponentialClockLifetime]
  exact iSup_congr fun u => (clock_eq_exponentialClock hy u).symm

/-- The inverse used in the definition of `lamperti`, as a finite nonnegative real. -/
noncomputable def inverseClock (γ : ℝ) (y : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ≥0 :=
  sInf {u | (t : ℝ≥0∞) < clock γ y u}

private theorem coe_inverseClock (hy : IsCadlag y) (t : ℝ≥0)
    (ht : (t : ℝ≥0∞) < lifetime γ y) :
    ((inverseClock γ y t : ℝ≥0) : ℝ≥0∞) = exponentialClockInverse γ y t := by
  have hs : {u | (t : ℝ≥0∞) < clock γ y u}.Nonempty := by
    rw [lifetime_eq_iSup_clock hy, lt_iSup_iff] at ht
    obtain ⟨u, hu⟩ := ht
    exact ⟨u, hu⟩
  have hset : {u : ℝ≥0 | (t : ℝ≥0∞) < clock γ y u} =
      {u : ℝ≥0 | (t : ℝ) < exponentialClock γ y u} := by
    ext u
    change (t : ℝ≥0∞) < clock γ y u ↔ (t : ℝ) < exponentialClock γ y u
    rw [clock_eq_exponentialClock hy]
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg t.2
  rw [inverseClock, exponentialClockInverse, ← hset]
  exact WithTop.coe_sInf' hs (OrderBot.bddBelow _)

theorem lamperti_eq_absorbed (hy : IsCadlag y) (t : ℝ≥0) :
    lamperti γ y t = absorbedExponentialTimeChange γ y t := by
  classical
  rw [lamperti, absorbedExponentialTimeChange, lifetime_eq_exponentialClockLifetime hy,
    ENNReal.ofReal_coe_nnreal]
  split_ifs with ht
  · congr 2
    have ht' : (t : ℝ≥0∞) < lifetime γ y := by
      rwa [lifetime_eq_exponentialClockLifetime hy]
    have h := congrArg ENNReal.toNNReal (coe_inverseClock hy t ht')
    change inverseClock γ y t = _
    simpa using h
  · rfl


/-- The clock vanishes at time zero. -/
theorem clock_zero : clock γ y 0 = 0 := by
  simp [clock]

/-- The clock of a càdlàg path is strictly increasing. -/
theorem strictMono_clock (hy : IsCadlag y) : StrictMono (clock γ y) := by
  intro u v huv
  rw [clock_eq_exponentialClock hy,
    clock_eq_exponentialClock hy]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (exponentialClock_nonneg γ y u)).mpr
    (strictMono_exponentialClock (exponentialClockLocallyIntegrable_of_isCadlag hy) huv)

/-- The clock of a càdlàg path is continuous and finite at finite times. -/
theorem continuous_clock (hy : IsCadlag y) : Continuous (clock γ y) :=
  Continuous.congr (ENNReal.continuous_ofReal.comp
    (continuous_exponentialClock (exponentialClockLocallyIntegrable_of_isCadlag hy)))
    (fun u => (clock_eq_exponentialClock hy u).symm)

/-- Every finite clock reading lies strictly below the lifetime. -/
theorem clock_lt_lifetime (hy : IsCadlag y) (u : ℝ≥0) : clock γ y u < lifetime γ y := by
  calc
    clock γ y u < clock γ y (u + 1) := strictMono_clock hy (by simp)
    _ ≤ ⨆ v, clock γ y v := le_iSup (fun v => clock γ y v) (u + 1)
    _ = lifetime γ y := (lifetime_eq_iSup_clock hy).symm

/-- The inverse clock is the finite reading of the library's total inverse. -/
theorem inverseClock_eq_toNNReal (hy : IsCadlag y) (t : ℝ≥0) :
    inverseClock γ y t = (exponentialClockInverse γ y (t : ℝ)).toNNReal := by
  have hset : {u : ℝ≥0 | (t : ℝ≥0∞) < clock γ y u} =
      {u : ℝ≥0 | (t : ℝ) < exponentialClock γ y u} := by
    ext u
    change (t : ℝ≥0∞) < clock γ y u ↔ (t : ℝ) < exponentialClock γ y u
    rw [clock_eq_exponentialClock hy, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg t.2
  by_cases ht : (t : ℝ≥0∞) < lifetime γ y
  · have h := congrArg ENNReal.toNNReal (coe_inverseClock hy t ht)
    simpa using h
  · have hempty : {u : ℝ≥0 | (t : ℝ≥0∞) < clock γ y u} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      exact ht (hu.trans (clock_lt_lifetime hy u))
    rw [inverseClock, exponentialClockInverse, ← hset, hempty]
    simp

/-- The lifetime of a càdlàg path is positive. -/
theorem lifetime_pos (hy : IsCadlag y) : 0 < lifetime γ y := by
  rw [lifetime_eq_exponentialClockLifetime hy]
  exact exponentialClockLifetime_pos (exponentialClockLocallyIntegrable_of_isCadlag hy)

/-- The clock tends to the lifetime as raw time tends to infinity. -/
theorem tendsto_clock_atTop (hy : IsCadlag y) :
    Tendsto (clock γ y) atTop (𝓝 (lifetime γ y)) := by
  have h := tendsto_atTop_iSup (monotone_clock (γ := γ) hy)
  rw [← lifetime_eq_iSup_clock hy] at h
  exact h

/-- Before the lifetime, the inverse clock is an exact right inverse of the clock. -/
theorem clock_inverseClock (hy : IsCadlag y) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < lifetime γ y) : clock γ y (inverseClock γ y t) = (t : ℝ≥0∞) := by
  have ht' : ENNReal.ofReal (t : ℝ) < exponentialClockLifetime γ y := by
    rwa [← lifetime_eq_exponentialClockLifetime hy,
      ENNReal.ofReal_coe_nnreal]
  have hfin := exponentialClockInverse_ne_top ht'
  have hτ : inverseClock γ y t = (exponentialClockInverse γ y (t : ℝ)).toNNReal := by
    have h := congrArg ENNReal.toNNReal (coe_inverseClock hy t ht)
    simpa using h
  rw [hτ, clock_eq_exponentialClock hy]
  calc
    ENNReal.ofReal (exponentialClock γ y
        (exponentialClockInverse γ y (t : ℝ)).toNNReal) = ENNReal.ofReal (t : ℝ) :=
      congrArg ENNReal.ofReal (exponentialClock_exponentialClockInverse
        (exponentialClockLocallyIntegrable_of_isCadlag hy) t.2 hfin)
    _ = (t : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal

/-- Before the lifetime, the clock reading determines its inverse uniquely. -/
theorem inverseClock_eq_of_clock_eq (hy : IsCadlag y) {t u : ℝ≥0}
    (ht : (t : ℝ≥0∞) < lifetime γ y) (hu : clock γ y u = (t : ℝ≥0∞)) :
    inverseClock γ y t = u := by
  apply (strictMono_clock hy).injective
  rw [clock_inverseClock hy ht, hu]

/-- Inverting the finite real reading of the clock returns the raw time. -/
theorem inverseClock_clock (hy : IsCadlag y) (u : ℝ≥0) :
    inverseClock γ y (clock γ y u).toNNReal = u := by
  apply inverseClock_eq_of_clock_eq hy
  · simpa [ENNReal.coe_toNNReal (clock_ne_top hy u)] using
      clock_lt_lifetime hy u
  · exact (ENNReal.coe_toNNReal (clock_ne_top hy u)).symm

/-- The inverse clock is strictly increasing before the lifetime. -/
theorem strictMonoOn_inverseClock (hy : IsCadlag y) :
    StrictMonoOn (inverseClock γ y) {t : ℝ≥0 | (t : ℝ≥0∞) < lifetime γ y} := by
  intro r hr s hs hrs
  apply (strictMono_clock hy).lt_iff_lt.mp
  rw [clock_inverseClock hy hr, clock_inverseClock hy hs]
  exact_mod_cast hrs

/-- The inverse clock is continuous before the lifetime. -/
theorem continuousOn_inverseClock (hy : IsCadlag y) :
    ContinuousOn (inverseClock γ y) {t : ℝ≥0 | (t : ℝ≥0∞) < lifetime γ y} := by
  intro t ht
  have ht' : ENNReal.ofReal (t : ℝ) < exponentialClockLifetime γ y := by
    rwa [← lifetime_eq_exponentialClockLifetime hy, ENNReal.ofReal_coe_nnreal]
  have hg : ContinuousAt (fun s : ℝ≥0 =>
      (exponentialClockInverse γ y (s : ℝ)).toNNReal) t :=
    (ENNReal.tendsto_toNNReal (exponentialClockInverse_ne_top ht')).comp
      ((continuous_exponentialClockInverse
        (exponentialClockLocallyIntegrable_of_isCadlag hy)).continuousAt.comp
          NNReal.continuous_coe.continuousAt)
  apply hg.continuousWithinAt.congr
  · intro s hs
    have h := congrArg ENNReal.toNNReal (coe_inverseClock hy s hs)
    simpa using h
  · have h := congrArg ENNReal.toNNReal (coe_inverseClock hy t ht)
    simpa using h

/-- The Lamperti transform is the exponential of the inverse-time-changed path before death. -/
theorem lamperti_eq_exp (_hy : IsCadlag y) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < lifetime γ y) :
    lamperti γ y t = Real.exp (y (inverseClock γ y t)) := by
  simp only [lamperti, ht, ↓reduceIte]
  rfl

/-- The Lamperti transform is zero at and after the lifetime. -/
theorem lamperti_eq_zero {t : ℝ≥0} (ht : lifetime γ y ≤ (t : ℝ≥0∞)) :
    lamperti γ y t = 0 := by
  simp [lamperti, not_lt_of_ge ht]

/-- The Lamperti transform is positive before the lifetime. -/
theorem lamperti_pos (hy : IsCadlag y) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < lifetime γ y) : 0 < lamperti γ y t := by
  rw [lamperti_eq_exp hy ht]
  exact Real.exp_pos _

/-- A path started at zero has Lamperti transform started at one. -/
theorem lamperti_zero (hy : IsCadlag y) (hy0 : y 0 = 0) : lamperti γ y 0 = 1 := by
  have hzero : inverseClock γ y 0 = 0 := by
    apply inverseClock_eq_of_clock_eq hy (lifetime_pos hy)
    exact clock_zero
  rw [lamperti_eq_exp hy (lifetime_pos hy), hzero, hy0, Real.exp_zero]

private theorem isCadlag_of_restricts {f : ℝ≥0 → ℝ}
    (h : ∀ H : ℝ≥0, IsCadlag (fun t : Set.Icc (0 : ℝ) (H : ℝ) =>
      f ⟨t.1, t.2.1⟩)) : IsCadlag f := by
  constructor
  · intro t
    let H : ℝ≥0 := t + 1
    let c : ℝ≥0 → Set.Icc (0 : ℝ) (H : ℝ) := fun s =>
      ⟨min (s : ℝ) H, ⟨le_min s.2 (by positivity), min_le_right _ _⟩⟩
    have htH : t < H := by simp [H]
    have hc : Continuous c := by
      apply Continuous.subtype_mk
      exact continuous_subtype_val.min continuous_const
    have hct : (c t : ℝ) = (t : ℝ) := by
      dsimp [c]
      rw [min_eq_left (by exact_mod_cast htH.le)]
    have hmap : Tendsto c (𝓝[>] t) (𝓝[>] c t) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htH)] with s hts hsH
      change min (t : ℝ) (H : ℝ) < min (s : ℝ) (H : ℝ)
      have htH' : (t : ℝ) ≤ (H : ℝ) := by exact_mod_cast htH.le
      have hsH' : (s : ℝ) ≤ (H : ℝ) := by exact_mod_cast hsH.le
      rw [min_eq_left htH', min_eq_left hsH']
      exact_mod_cast hts
    have hlim := ((h H).isRightContinuous (c t)).tendsto.comp hmap
    change Tendsto f (𝓝[>] t) (𝓝 (f t))
    rw [show f t = f ⟨(c t : ℝ), (c t).2.1⟩ from
      congrArg f (Subtype.ext hct).symm]
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htH)] with s _ hsH
    simp only [Function.comp_def]
    congr 1
    apply Subtype.ext
    exact min_eq_left (by exact_mod_cast hsH.le)
  · intro t
    let H : ℝ≥0 := t + 1
    let c : ℝ≥0 → Set.Icc (0 : ℝ) (H : ℝ) := fun s =>
      ⟨min (s : ℝ) H, ⟨le_min s.2 (by positivity), min_le_right _ _⟩⟩
    have htH : t < H := by simp [H]
    have hc : Continuous c := by
      apply Continuous.subtype_mk
      exact continuous_subtype_val.min continuous_const
    have hct : (c t : ℝ) = (t : ℝ) := by
      dsimp [c]
      rw [min_eq_left (by exact_mod_cast htH.le)]
    have hmap : Tendsto c (𝓝[<] t) (𝓝[<] c t) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hst
      change min (s : ℝ) (H : ℝ) < min (t : ℝ) (H : ℝ)
      have hsH : s < H := hst.trans htH
      have htH' : (t : ℝ) ≤ (H : ℝ) := by exact_mod_cast htH.le
      have hsH' : (s : ℝ) ≤ (H : ℝ) := by exact_mod_cast hsH.le
      rw [min_eq_left hsH', min_eq_left htH']
      exact_mod_cast hst
    obtain ⟨l, hl⟩ := (h H).tendsto_nhdsLT (c t)
    refine ⟨l, ?_⟩
    have hlim := hl.comp hmap
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with s hst
    have hsH : s < H := hst.trans htH
    simp only [Function.comp_def]
    congr 1
    apply Subtype.ext
    exact min_eq_left (by exact_mod_cast hsH.le)


/-- Decay of the driving path makes the Lamperti transform càdlàg. -/
theorem isCadlag_lamperti (hy : IsCadlag y) (hdecay : Tendsto y atTop atBot) :
    IsCadlag (lamperti γ y) := by
  have heq : lamperti γ y = fun t : ℝ≥0 => absorbedExponentialTimeChange γ y t := by
    funext t
    exact lamperti_eq_absorbed hy t
  rw [heq]
  apply isCadlag_of_restricts
  intro H
  exact AbsorbedConvergenceAux.isCadlag_absorbedExponentialTimeChange
    (⟨y, hy⟩ : DLoc) γ hdecay H

/-- As time approaches a finite lifetime from the left, the inverse clock tends to infinity. -/
theorem tendsto_inverseClock_lifetime (hy : IsCadlag y) (hlife : lifetime γ y ≠ ⊤) :
    Tendsto (inverseClock γ y) (𝓝[<] (lifetime γ y).toNNReal) atTop := by
  rw [tendsto_atTop]
  intro u
  have hu : (clock γ y u).toNNReal < (lifetime γ y).toNNReal := by
    exact_mod_cast (ENNReal.toNNReal_lt_toNNReal
      (clock_ne_top hy u) hlife).mpr (clock_lt_lifetime hy u)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hu), self_mem_nhdsWithin]
    with t hut htT
  have ht : (t : ℝ≥0∞) < lifetime γ y := by
    rw [← ENNReal.coe_toNNReal hlife]
    exact_mod_cast htT
  by_contra! htu
  have hclock := (strictMono_clock (γ := γ) hy) htu
  rw [clock_inverseClock hy ht] at hclock
  exact (not_lt_of_ge (ENNReal.toNNReal_mono
    (clock_ne_top hy u) hclock.le)) hut

/-- The Lamperti transform is continuously absorbed at a finite lifetime. -/
theorem tendsto_lamperti_lifetime (hy : IsCadlag y) (hdecay : Tendsto y atTop atBot)
    (hlife : lifetime γ y ≠ ⊤) :
    Tendsto (lamperti γ y) (𝓝[<] (lifetime γ y).toNNReal) (𝓝 0) := by
  have hy' : Tendsto (fun t : ℝ≥0 => y (inverseClock γ y t))
      (𝓝[<] (lifetime γ y).toNNReal) atBot :=
    hdecay.comp (tendsto_inverseClock_lifetime hy hlife)
  have hexp : Tendsto (fun t : ℝ≥0 => Real.exp (y (inverseClock γ y t)))
      (𝓝[<] (lifetime γ y).toNNReal) (𝓝 0) := Real.tendsto_exp_atBot.comp hy'
  apply hexp.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (t : ℝ≥0∞) < lifetime γ y := by
    rw [← ENNReal.coe_toNNReal hlife]
    exact_mod_cast ht
  exact (lamperti_eq_exp hy ht').symm

/-- The downward jump at a finite lifetime is zero. -/
theorem drop_lamperti_lifetime (hy : IsCadlag y) (hdecay : Tendsto y atTop atBot)
    (hlife : lifetime γ y ≠ ⊤) : drop (lamperti γ y) (lifetime γ y).toNNReal = 0 := by
  have hT : 0 < (lifetime γ y).toNNReal :=
    ENNReal.toNNReal_pos (lifetime_pos hy).ne' hlife
  let _ : (𝓝[<] (lifetime γ y).toNNReal).NeBot := nhdsWithin_Iio_neBot' ⟨0, hT⟩ le_rfl
  have hleft : Function.leftLim (lamperti γ y) (lifetime γ y).toNNReal = 0 :=
    tendsto_nhds_unique ((isCadlag_lamperti hy hdecay).tendsto_nhdsLT_leftLim _)
      (tendsto_lamperti_lifetime hy hdecay hlife)
  rw [drop, hleft, lamperti_eq_zero (ENNReal.coe_toNNReal hlife).ge]
  simp

/-- The Lamperti transform at zero is the exponential of the initial driving value. -/
theorem lamperti_zero_eq_exp (hy : IsCadlag y) : lamperti γ y 0 = Real.exp (y 0) := by
  have hzero : inverseClock γ y 0 = 0 := by
    apply inverseClock_eq_of_clock_eq hy (lifetime_pos hy)
    exact clock_zero
  rw [lamperti_eq_exp hy (lifetime_pos hy), hzero]

/-- Left limits are transported by the continuous inverse clock. -/
theorem leftLim_lamperti_clock (hy : IsCadlag y) (s : ℝ≥0) :
    Function.leftLim (lamperti γ y) (clock γ y s).toNNReal =
      Real.exp (Function.leftLim y s) := by
  by_cases hs : s = 0
  · subst s
    simp only [clock_zero, ENNReal.toNNReal_zero]
    rw [leftLim_eq_of_isBot (f := lamperti γ y) (a := 0) isBot_bot,
      leftLim_eq_of_isBot (f := y) (a := 0) isBot_bot]
    exact lamperti_zero_eq_exp hy
  · have hs0 : 0 < s := bot_lt_iff_ne_bot.mpr hs
    have hlt : ((clock γ y s).toNNReal : ℝ≥0∞) < lifetime γ y := by
      simpa [ENNReal.coe_toNNReal (clock_ne_top hy s)] using clock_lt_lifetime hy s
    have ht0 : 0 < (clock γ y s).toNNReal := by
      apply ENNReal.toNNReal_pos
      · apply ne_of_gt
        rw [← clock_zero (γ := γ) (y := y)]
        exact strictMono_clock hy hs0
      · exact clock_ne_top hy s
    let _ : (𝓝[<] (clock γ y s).toNNReal).NeBot := nhdsWithin_Iio_neBot' ⟨0, ht0⟩ le_rfl
    have hτ : Tendsto (inverseClock γ y) (𝓝[<] (clock γ y s).toNNReal) (𝓝[<] s) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have hopen : IsOpen {t : ℝ≥0 | (t : ℝ≥0∞) < lifetime γ y} :=
          isOpen_lt ENNReal.continuous_coe continuous_const
        have hc := ((continuousOn_inverseClock hy).continuousAt
          (hopen.mem_nhds hlt)).tendsto
        rw [inverseClock_clock hy s] at hc
        exact hc.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        have hrlt : (r : ℝ≥0∞) < lifetime γ y :=
          ((show (r : ℝ≥0∞) < ((clock γ y s).toNNReal : ℝ≥0∞) by exact_mod_cast hr)).trans hlt
        have h := strictMonoOn_inverseClock hy hrlt hlt hr
        rwa [inverseClock_clock hy s] at h
    have hlim : Tendsto (fun r : ℝ≥0 => Real.exp (y (inverseClock γ y r)))
        (𝓝[<] (clock γ y s).toNNReal) (𝓝 (Real.exp (Function.leftLim y s))) :=
      Real.continuous_exp.continuousAt.tendsto.comp ((hy.tendsto_nhdsLT_leftLim s).comp hτ)
    apply leftLim_eq_of_tendsto
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hrlt : (r : ℝ≥0∞) < lifetime γ y :=
      ((show (r : ℝ≥0∞) < ((clock γ y s).toNNReal : ℝ≥0∞) by exact_mod_cast hr)).trans hlt
    exact (lamperti_eq_exp hy hrlt).symm

/-- At time `A(s)`, the drop of the Lamperti transform comes from the drop of `y` at `s`. -/
theorem drop_lamperti_clock (hy : IsCadlag y) (s : ℝ≥0) :
    drop (lamperti γ y) (clock γ y s).toNNReal =
      Real.exp (Function.leftLim y s) - Real.exp (y s) := by
  have hlt : ((clock γ y s).toNNReal : ℝ≥0∞) < lifetime γ y := by
    simpa [ENNReal.coe_toNNReal (clock_ne_top hy s)] using clock_lt_lifetime hy s
  rw [drop, leftLim_lamperti_clock hy, lamperti_eq_exp hy hlt, inverseClock_clock hy]

/-- A positive drop at a clock time corresponds exactly to a positive drop of the driving path. -/
theorem drop_lamperti_clock_pos_iff (hy : IsCadlag y) (s : ℝ≥0) :
    0 < drop (lamperti γ y) (clock γ y s).toNNReal ↔ 0 < drop y s := by
  rw [drop_lamperti_clock hy, drop]
  exact sub_pos.trans (Real.exp_lt_exp.trans sub_pos.symm)

/-- If `y` has no upward jump, its Lamperti transform has no upward jump at clock times. -/
theorem drop_lamperti_clock_nonneg (hy : IsCadlag y)
    (hyj : ∀ s, 0 ≤ drop y s) (s : ℝ≥0) :
    0 ≤ drop (lamperti γ y) (clock γ y s).toNNReal := by
  rw [drop_lamperti_clock hy]
  have h := hyj s
  rw [drop] at h
  exact sub_nonneg.mpr (Real.exp_le_exp.mpr (sub_nonneg.mp h))

/-- The drop vanishes strictly after an absorption time at which a path becomes identically zero. -/
theorem drop_eq_zero_of_absorbed {f : ℝ≥0 → ℝ} {T t : ℝ≥0}
    (hf : ∀ s ≥ T, f s = 0) (ht : T < t) : drop f t = 0 := by
  have ht0 : 0 < t := T.2.trans_lt ht
  let _ : (𝓝[<] t).NeBot := nhdsWithin_Iio_neBot' ⟨0, ht0⟩ le_rfl
  have hlim : Tendsto f (𝓝[<] t) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)] with s hs
    exact (hf s hs.le).symm
  rw [drop, leftLim_eq_of_tendsto hlim, hf t ht.le, sub_zero]

/-- An absorbed càdlàg path has only finitely many drops larger than any positive threshold. -/
theorem finite_drop_gt {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {T : ℝ≥0}
    (habs : ∀ t ≥ T, f t = 0) {ε : ℝ} (hε : 0 < ε) : {t | ε < drop f t}.Finite := by
  apply (BGW.Skorokhod.finite_setOf_jump_gt_cadlag hf hε T).subset
  intro t ht
  change ε < drop f t at ht
  have htT : t ≤ T := by
    by_contra! htT
    have hz := drop_eq_zero_of_absorbed habs htT
    rw [hz] at ht
    exact (not_lt_of_ge hε.le) ht
  refine ⟨htT, ?_⟩
  have hjump : BGW.Skorokhod.jumpSize f t = drop f t := by
    rw [BGW.Skorokhod.jumpSize, drop, ← neg_sub, abs_neg]
    exact abs_of_pos (hε.trans ht)
  rwa [hjump]

/-- Every positive Lamperti jump occurs at a clock time of a positive driving-path jump. -/
theorem drop_lamperti_pos_iff_exists (hy : IsCadlag y) (hdecay : Tendsto y atTop atBot)
    (hlife : lifetime γ y ≠ ⊤) (t : ℝ≥0) :
    0 < drop (lamperti γ y) t ↔
      ∃ s : ℝ≥0, t = (clock γ y s).toNNReal ∧ 0 < drop y s := by
  constructor
  · intro ht
    by_cases htlive : (t : ℝ≥0∞) < lifetime γ y
    · have heq := (ENNReal.toNNReal_eq_toNNReal_iff'
        (x := (t : ℝ≥0∞)) (y := clock γ y (inverseClock γ y t))
        (by simp) (clock_ne_top hy _)).mpr (clock_inverseClock hy htlive).symm
      have heq' : t = (clock γ y (inverseClock γ y t)).toNNReal := by simpa using heq
      refine ⟨inverseClock γ y t, heq', ?_⟩
      rw [heq'] at ht
      exact (drop_lamperti_clock_pos_iff hy _).mp ht
    · have hdead : (lifetime γ y).toNNReal ≤ t := by
        simpa using ENNReal.toNNReal_mono (by simp : (t : ℝ≥0∞) ≠ ⊤)
          (le_of_not_gt htlive)
      rcases hdead.eq_or_lt with heq | hlt
      · rw [← heq, drop_lamperti_lifetime hy hdecay hlife] at ht
        exact (lt_irrefl _ ht).elim
      · have habs : ∀ r ≥ (lifetime γ y).toNNReal, lamperti γ y r = 0 := by
          intro r hr
          apply lamperti_eq_zero
          rw [← ENNReal.coe_toNNReal hlife]
          exact_mod_cast hr
        rw [drop_eq_zero_of_absorbed habs hlt] at ht
        exact (lt_irrefl _ ht).elim
  · rintro ⟨s, rfl, hs⟩
    exact (drop_lamperti_clock_pos_iff hy s).mpr hs

end PlanarMapsGrowthFragmentations.LampertiPath
