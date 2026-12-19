/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.ClockUnique
public import BGW.Skorokhod.Postcomp

/-!
# Continuous post-composition of `J₁` convergent paths

The closed range of a càdlàg path on a compact horizon is compact. Consequently a continuous map
is uniformly continuous on that range and preserves convergence with the same time changes.
-/

@[expose] public section


open Filter Set Topology
open scoped NNReal

namespace PlanarMapsGrowthFragmentations.K4Clocks

private theorem exists_subseq_tendsto_of_tendsto_time_D {T : ℝ} {E : Type*} [MetricSpace E]
    (f : BGW.Skorokhod.D T E) {u : ℕ → Set.Icc (0 : ℝ) T} {t : Set.Icc (0 : ℝ) T}
    (hu : Tendsto u atTop (𝓝 t)) :
    ∃ z ∈ closure (Set.range f), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => f (u (φ n))) atTop (𝓝 z) := by
  by_cases hright : ∃ᶠ n in atTop, t < u n
  · obtain ⟨φ, hφ, hside⟩ := extraction_of_frequently_atTop hright
    refine ⟨f t, subset_closure ⟨t, rfl⟩, φ, hφ, ?_⟩
    have htime : Tendsto (u ∘ φ) atTop (𝓝[>] t) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨hu.comp hφ.tendsto_atTop, Eventually.of_forall hside⟩
    exact (BGW.Skorokhod.isCadlag f).isRightContinuous t |>.tendsto.comp htime
  have hle : ∀ᶠ n in atTop, u n ≤ t := by
    simpa only [not_frequently, not_lt] using hright
  by_cases hleft : ∃ᶠ n in atTop, u n < t
  · obtain ⟨φ, hφ, hside⟩ := extraction_of_frequently_atTop hleft
    have htime : Tendsto (u ∘ φ) atTop (𝓝[<] t) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨hu.comp hφ.tendsto_atTop, Eventually.of_forall hside⟩
    have hlim := (BGW.Skorokhod.isCadlag f).tendsto_nhdsLT_leftLim t |>.comp htime
    refine ⟨Function.leftLim f t, ?_, φ, hφ, hlim⟩
    exact mem_closure_of_tendsto hlim (Eventually.of_forall fun n => ⟨u (φ n), rfl⟩)
  have heq : ∀ᶠ n in atTop, u n = t := by
    filter_upwards [hle, show ∀ᶠ n in atTop, ¬ u n < t by
      simpa only [not_frequently, not_lt] using hleft] with n htn hnt
    exact le_antisymm htn (le_of_not_gt hnt)
  refine ⟨f t, subset_closure ⟨t, rfl⟩, id, strictMono_id, ?_⟩
  exact tendsto_const_nhds.congr' (heq.mono fun n hn => by simp [hn])

/-- A càdlàg path on a compact interval has compact closed spatial range. -/
theorem isCompact_closure_range_D {T : ℝ} {E : Type*} [MetricSpace E]
    (f : BGW.Skorokhod.D T E) : IsCompact (closure (Set.range f)) := by
  classical
  rw [isCompact_iff_isSeqCompact]
  intro x hx
  choose y hy hyx using fun n => Metric.mem_closure_iff.mp (hx n)
    ((n + 1 : ℝ)⁻¹) (by positivity)
  choose t ht using hy
  obtain ⟨_, _, φ, hφ, hts⟩ := isCompact_univ.isSeqCompact (fun n => Set.mem_univ (t n))
  obtain ⟨z, hz, ψ, hψ, hlim⟩ := exists_subseq_tendsto_of_tendsto_time_D f hts
  refine ⟨z, hz, φ ∘ ψ, hφ.comp hψ, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have herr : Tendsto (fun n : ℕ => (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
    by simpa only [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hxy : Tendsto (fun n => dist (x (φ (ψ n))) (f (t (φ (ψ n))))) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => dist_nonneg) (fun n => by
      simpa only [← ht] using (hyx (φ (ψ n))).le)
    exact herr.comp (hφ.comp hψ).tendsto_atTop
  have hyz : Tendsto (fun n => dist (f (t (φ (ψ n)))) z) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hlim
  apply squeeze_zero (fun _ => dist_nonneg) (fun n => dist_triangle _ _ _)
  simpa using hxy.add hyz

/-- Closed range on a bounded half-line horizon, as a subset of the value space. -/
theorem isCompact_closure_image_Iic {E : Type*} [MetricSpace E]
    {f : ℝ≥0 → E} (hf : IsCadlag f) (T : ℝ≥0) :
    IsCompact (closure (f '' Iic T)) := by
  let F := cadlagRestrict (T : ℝ) f hf
  have hcomp := isCompact_closure_range_D F
  have heq : Set.range F = f '' Iic T := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨⟨t.1, t.2.1⟩, Set.mem_Iic.mpr t.2.2, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, s.2, Set.mem_Iic.mp hs⟩, rfl⟩
  rw [← heq]
  exact hcomp

end PlanarMapsGrowthFragmentations.K4Clocks

namespace PlanarMapsGrowthFragmentations

/-- Post-composition by a continuous map preserves `J₁` convergence. On the closed compact
range of the limiting càdlàg path, the map is uniformly continuous. -/
theorem J1Tendsto.comp {E F : Type*} [MetricSpace E] [MetricSpace F]
    {f : ℕ → ℝ≥0 → E} {g : ℝ≥0 → E} (h : J1Tendsto f g) (hg : IsCadlag g)
    {Φ : E → F} (hΦ : Continuous Φ) : J1Tendsto (fun n t => Φ (f n t)) (fun t => Φ (g t)) := by
  obtain ⟨c, hc, hpath⟩ := h
  refine ⟨c, hc, ?_⟩
  intro T
  let K := closure (g '' Iic T)
  have hK : IsCompact K := K4Clocks.isCompact_closure_image_Iic hg T
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hU := hK.uniformContinuousAt_of_continuousAt Φ (fun _ _ => hΦ.continuousAt)
    (Metric.dist_mem_uniformity hε)
  obtain ⟨δ, hδ, hclose⟩ := Metric.mem_uniformity_dist.mp hU
  have hp := hpath T
  rw [Metric.tendstoUniformlyOn_iff] at hp
  filter_upwards [hp δ hδ] with n hn t ht
  exact hclose (hn t ht) (subset_closure ⟨t, ht, rfl⟩)

end PlanarMapsGrowthFragmentations
