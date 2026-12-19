/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Defs.Skorokhod
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Elementary properties of convergence for the Skorokhod `J₁` topology

This file develops the half-line API directly from `J1Tendsto`. In particular, locally uniform
convergence is `J₁` convergence with the identity clock, and uniform convergence of increasing
homeomorphisms is preserved by taking their inverses.
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal

namespace PlanarMapsGrowthFragmentations

namespace K4Clocks

/-- Uniform convergence to the identity passes to inverse order isomorphisms. -/
theorem tendstoUniformly_orderIso_symm {c : ℕ → ℝ≥0 ≃o ℝ≥0}
    (hc : TendstoUniformly (fun n t => c n t) id atTop) :
    TendstoUniformly (fun n t => (c n).symm t) id atTop := by
  rw [Metric.tendstoUniformly_iff] at hc ⊢
  intro ε hε
  filter_upwards [hc ε hε] with n hn t
  simpa only [id_eq, OrderIso.apply_symm_apply, dist_comm] using hn ((c n).symm t)

end K4Clocks

/-- Locally uniform convergence implies `J₁` convergence, using the identity clock. -/
theorem j1Tendsto_of_tendstoLocallyUniformly {E : Type*} [PseudoMetricSpace E]
    {f : ℕ → ℝ≥0 → E} {g : ℝ≥0 → E} (h : TendstoLocallyUniformly f g atTop) :
    J1Tendsto f g := by
  refine ⟨fun _ => OrderIso.refl _, ?_, ?_⟩
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [] with n t
    simpa using hε
  intro T
  apply tendstoLocallyUniformly_iff_forall_isCompact.mp h (Iic T)
  rw [← Set.Icc_bot]
  exact isCompact_Icc



/-- At a continuity time of the limit, `J₁` convergence implies convergence of moving
 evaluations. -/
theorem J1Tendsto.tendsto_at {E : Type*} [PseudoMetricSpace E]
    {f : ℕ → ℝ≥0 → E} {g : ℝ≥0 → E} (h : J1Tendsto f g)
    {t : ℝ≥0} (hg : ContinuousAt g t) {u : ℕ → ℝ≥0} (hu : Tendsto u atTop (𝓝 t)) :
    Tendsto (fun n => f n (u n)) atTop (𝓝 (g t)) := by
  obtain ⟨c, hc, hpath⟩ := h
  have hic := K4Clocks.tendstoUniformly_orderIso_symm hc
  let s : ℕ → ℝ≥0 := fun n => (c n).symm (u n)
  have hs : Tendsto s atTop (𝓝 t) := by
    rw [Metric.tendsto_nhds] at hu ⊢
    rw [Metric.tendstoUniformly_iff] at hic
    intro ε hε
    filter_upwards [hic (ε / 2) (half_pos hε), hu (ε / 2) (half_pos hε)] with n hn hnu
    calc
      dist (s n) t ≤ dist (s n) (u n) + dist (u n) t := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (by simpa [s, dist_comm] using hn (u n)) hnu
      _ = ε := add_halves ε
  have hsT : ∀ᶠ n in atTop, s n ∈ Iic (t + 1) :=
    hs.eventually (Iic_mem_nhds (lt_add_one t))
  have heval := (hpath (t + 1)).tendsto_comp hg.continuousWithinAt
    (tendsto_nhdsWithin_iff.mpr ⟨hs, hsT⟩)
  simpa only [s, OrderIso.apply_symm_apply] using heval

/-- If the limit is continuous, `J₁` convergence is equivalent to locally uniform convergence. -/
theorem J1Tendsto.tendstoLocallyUniformly_of_continuous {E : Type*} [PseudoMetricSpace E]
    {f : ℕ → ℝ≥0 → E} {g : ℝ≥0 → E} (h : J1Tendsto f g) (hg : Continuous g) :
    TendstoLocallyUniformly f g atTop := by
  obtain ⟨c, hc, hpath⟩ := h
  let d : ℕ → ℝ≥0 → ℝ≥0 := fun n => (c n).symm
  have hd := K4Clocks.tendstoUniformly_orderIso_symm hc
  change TendstoUniformly (fun n t => d n t) id atTop at hd
  rw [Metric.tendstoUniformly_iff] at hd
  apply tendstoLocallyUniformly_of_forall_exists_nhds
  intro t
  refine ⟨Iic (t + 1), Iic_mem_nhds (lt_add_one t), ?_⟩
  have hcompact : IsCompact (Iic (t + 1 + 1)) := by
    rw [← Set.Icc_bot]
    exact isCompact_Icc
  have huc := hcompact.uniformContinuousOn_of_continuous hg.continuousOn
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  let η := min δ 1
  have hη : 0 < η := lt_min hδ zero_lt_one
  have hp := hpath (t + 1 + 1)
  rw [Metric.tendstoUniformlyOn_iff] at hp
  filter_upwards [hd η hη, hp (ε / 2) (half_pos hε)] with n hn hnp
  intro s hs
  have hmem : s ∈ Iic (t + 1 + 1) := by
    exact hs.trans (le_add_of_nonneg_right zero_le_one)
  have hds : d n s ∈ Iic (t + 1 + 1) := by
    change d n s ≤ t + 1 + 1
    rw [← NNReal.coe_le_coe]
    have hdist : dist s (d n s) < η := by simpa only [id_eq] using hn s
    rw [NNReal.dist_eq, abs_lt] at hdist
    have hs' : (s : ℝ) ≤ ((t + 1 : ℝ≥0) : ℝ) := by exact_mod_cast hs
    have hη1 : η ≤ 1 := min_le_right _ _
    push_cast at hs' ⊢
    dsimp only [η] at hdist hη1
    linarith [hdist.2]
  calc
    dist (g s) (f n s) ≤ dist (g s) (g (d n s)) + dist (g (d n s)) (f n s) :=
      dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add
      (by
        apply hclose s hmem (d n s) hds
        have hdist : dist s (d n s) < η := by simpa only [id_eq] using hn s
        exact (by simpa only [dist_comm] using hdist.trans_le (min_le_left _ _)))
      (by simpa only [d, OrderIso.apply_symm_apply] using hnp (d n s) hds)
    _ = ε := add_halves ε

end PlanarMapsGrowthFragmentations
