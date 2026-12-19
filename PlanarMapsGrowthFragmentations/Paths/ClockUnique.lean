/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.ClockBasic
public import BGW.Skorokhod.StepApprox
public import Mathlib.Analysis.Real.Cardinality

/-!
# Uniqueness of the càdlàg `J₁` limit

Moving evaluation holds at continuity times. Countability of the discontinuity sets on compact
horizons provides common right-sided continuity times, and right continuity determines the two
limits everywhere.
-/

@[expose] public section


open Filter Set Topology
open scoped NNReal

namespace PlanarMapsGrowthFragmentations.K4Clocks

/-- Restrict a half-line path to a compact horizon. -/
def cadlagRestrict {E : Type*} [TopologicalSpace E] (T : ℝ) (f : ℝ≥0 → E)
    (hf : IsCadlag f) : BGW.Skorokhod.D T E where
  toFun t := f ⟨t.1, t.2.1⟩
  isCadlag' := by
    let inc : Set.Icc (0 : ℝ) T → ℝ≥0 := fun t => ⟨t.1, t.2.1⟩
    have hinc : Continuous inc :=
      Continuous.subtype_mk continuous_subtype_val fun t => t.2.1
    constructor
    · intro t
      have hmap : MapsTo inc (Set.Ioi t) (Set.Ioi (inc t)) := by
        intro u hu
        exact hu
      exact hf.isRightContinuous (inc t) |>.comp
        hinc.continuousAt.continuousWithinAt hmap
    · intro t
      obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT (inc t)
      have hmem : ∀ᶠ u in 𝓝[Set.Iio t] t, inc u ∈ Set.Iio (inc t) := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact hu
      have hincLeft : Tendsto inc (𝓝[Set.Iio t] t) (𝓝[Set.Iio (inc t)] (inc t)) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨tendsto_nhdsWithin_of_tendsto_nhds hinc.continuousAt, hmem⟩
      exact ⟨l, hl.comp hincLeft⟩

theorem continuousAt_of_leftLim_eq_cadlagRestrict {E : Type*} [TopologicalSpace E]
    {T : ℝ} {f : ℝ≥0 → E} (hf : IsCadlag f) {t : ℝ≥0} (htT : t ≤ T)
    {x : Set.Icc (0 : ℝ) T} (hx : (x : ℝ) = (t : ℝ))
    (hjump : Function.leftLim (cadlagRestrict T f hf) x = cadlagRestrict T f hf x) :
    ContinuousAt f t := by
  let F := cadlagRestrict T f hf
  have hleftF : Tendsto F (𝓝[<] x) (𝓝 (F x)) := by
    have hlim := (BGW.Skorokhod.isCadlag F).tendsto_nhdsLT_leftLim x
    rwa [hjump] at hlim
  let inc : ℝ≥0 → Set.Icc (0 : ℝ) T := fun s =>
    ⟨min (s : ℝ) T, le_min s.2 (t.2.trans htT), min_le_right _ _⟩
  have hinc : Continuous inc := by
    apply Continuous.subtype_mk (continuous_subtype_val.min continuous_const)
  have hinct : inc t = x := by
    apply Subtype.ext
    change min (t : ℝ) T = (x : ℝ)
    rw [hx, min_eq_left htT]
  have hwithin : Tendsto inc (𝓝[<] t) (𝓝[<] x) := by
    apply tendsto_nhdsWithin_iff.mpr
    rw [← hinct]
    refine ⟨hinc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [Set.mem_Iio] at hs
    apply Set.mem_Iio.mpr
    have hsle : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hs.le
    have hsT : (s : ℝ) ≤ T := hsle.trans htT
    change min (s : ℝ) T < min (t : ℝ) T
    rw [min_eq_left hsT, min_eq_left htT]
    exact hs
  have hleft : ContinuousWithinAt f (Set.Iio t) t := by
    have hlim := hleftF.comp hwithin
    have htarget : F x = f t := by
      change f ⟨(x : ℝ), x.2.1⟩ = f t
      congr 1
      exact NNReal.eq hx
    change Tendsto f (𝓝[<] t) (𝓝 (f t))
    rw [← htarget]
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [Set.mem_Iio] at hs
    simp only [F, inc, cadlagRestrict, Function.comp_apply]
    apply congrArg f
    apply NNReal.eq
    have hsle : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hs.le
    have hsT : (s : ℝ) ≤ T := hsle.trans htT
    change min (s : ℝ) T = (s : ℝ)
    exact min_eq_left hsT
  exact continuousAt_iff_continuous_left'_right'.mpr
    ⟨hleft, hf.isRightContinuous t⟩


/-- Two càdlàg paths have a common continuity point in every nonempty right interval. -/
theorem exists_commonContinuousAt_gt {E : Type*} [MetricSpace E]
    {f g : ℝ≥0 → E} (hf : IsCadlag f) (hg : IsCadlag g) {t : ℝ≥0}
    {T : ℝ} (htT : (t : ℝ) < T) :
    ∃ s : ℝ≥0, t < s ∧ (s : ℝ) < T ∧ ContinuousAt f s ∧ ContinuousAt g s := by
  let F := cadlagRestrict T f hf
  let G := cadlagRestrict T g hg
  let Jf := {x : Set.Icc (0 : ℝ) T | Function.leftLim F x ≠ F x}
  let Jg := {x : Set.Icc (0 : ℝ) T | Function.leftLim G x ≠ G x}
  let bad := ((fun x : Set.Icc (0 : ℝ) T => (x : ℝ)) '' Jf) ∪
    ((fun x : Set.Icc (0 : ℝ) T => (x : ℝ)) '' Jg)
  have hbad : bad.Countable :=
    ((BGW.Skorokhod.countable_setOf_jump_ne F).image _).union
      ((BGW.Skorokhod.countable_setOf_jump_ne G).image _)
  by_contra hnone
  have hsubset : Set.Ioo (t : ℝ) T ⊆ bad := by
    intro r hr
    have hr0 : 0 ≤ r := t.2.trans hr.1.le
    let s : ℝ≥0 := ⟨r, hr0⟩
    let x : Set.Icc (0 : ℝ) T := ⟨r, hr0, hr.2.le⟩
    by_cases hfc : ContinuousAt f s
    · have hgc : ¬ ContinuousAt g s := by
        intro hgc
        exact hnone ⟨s, by exact_mod_cast hr.1, hr.2, hfc, hgc⟩
      apply Or.inr
      refine ⟨x, ?_, rfl⟩
      change Function.leftLim G x ≠ G x
      intro heq
      apply hgc
      exact continuousAt_of_leftLim_eq_cadlagRestrict hg hr.2.le (x := x) rfl heq
    · apply Or.inl
      refine ⟨x, ?_, rfl⟩
      change Function.leftLim F x ≠ F x
      intro heq
      apply hfc
      exact continuousAt_of_leftLim_eq_cadlagRestrict hf hr.2.le (x := x) rfl heq
  have hc : (Set.Ioo (t : ℝ) T).Countable := hbad.mono hsubset
  exact (not_le_of_gt htT) ((Cardinal.Real.Ioo_countable_iff).mp hc)

end PlanarMapsGrowthFragmentations.K4Clocks


namespace PlanarMapsGrowthFragmentations

/-- The càdlàg limit of a half-line `J₁` convergent sequence is unique. -/
theorem J1Tendsto.unique {E : Type*} [MetricSpace E]
    {f : ℕ → ℝ≥0 → E} {g h : ℝ≥0 → E}
    (hg : IsCadlag g) (hh : IsCadlag h)
    (hfg : J1Tendsto f g) (hfh : J1Tendsto f h) : g = h := by
  classical
  funext t
  choose s hst hsT hsg hsh using fun k : ℕ =>
    K4Clocks.exists_commonContinuousAt_gt hg hh
      (t := t) (T := (t : ℝ) + 1 / (k + 1 : ℝ)) (by
        have hk : 0 < 1 / (k + 1 : ℝ) := by positivity
        linarith)
  have hinv : Tendsto (fun k : ℕ => 1 / (k + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hsR : Tendsto (fun k => (s k : ℝ)) atTop (𝓝 (t : ℝ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hinv ε hε] with k hk
    have hδ : 1 / (k + 1 : ℝ) < ε := by
      rw [Real.dist_eq, sub_zero,
        abs_of_pos (by positivity : 0 < 1 / (k + 1 : ℝ))] at hk
      exact hk
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast (hst k).le))]
    exact lt_of_le_of_lt (by linarith [hsT k]) hδ
  have hs : Tendsto s atTop (𝓝 t) := NNReal.tendsto_coe.mp hsR
  have hwithin : Tendsto s atTop (𝓝[>] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs, Eventually.of_forall hst⟩
  have hvalue (k : ℕ) : g (s k) = h (s k) :=
    tendsto_nhds_unique
      (hfg.tendsto_at (hsg k) (u := fun _ => s k) tendsto_const_nhds)
      (hfh.tendsto_at (hsh k) (u := fun _ => s k) tendsto_const_nhds)
  have hglim : Tendsto (fun k => g (s k)) atTop (𝓝 (g t)) :=
    hg.isRightContinuous t |>.tendsto.comp hwithin
  have hhlim : Tendsto (fun k => h (s k)) atTop (𝓝 (h t)) :=
    hh.isRightContinuous t |>.tendsto.comp hwithin
  rw [show (fun k => g (s k)) = (fun k => h (s k)) from funext hvalue] at hglim
  exact tendsto_nhds_unique hglim hhlim

end PlanarMapsGrowthFragmentations
