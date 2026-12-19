/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Theorem1Inputs
public import PlanarMapsGrowthFragmentations.Limit.GenerationsCadlag

/-!
# Uniform summability of cell cubes

We pass from a uniform `q`-moment, `q < 3`, to a uniform cubic moment.  Only finitely many cell
suprema can exceed one, so no assumption on the remaining cells is needed.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.Theorem1Node

open Generations CellScale LampertiPath

/-- Raising the exponent from `q < 3` to three preserves summability of cell suprema. -/
theorem summable_iSup_cube_of_summable {c : ℝ≥0} {y : Ulam → ℝ≥0 → ℝ} {q : ℝ}
    (hq : q ∈ Ioo (2 : ℝ) 3) (hy : ∀ u, CellPathRegularity (cell (1 / 2) c y u))
    (hsum : Summable fun u => ⨆ t, cell (1 / 2) c y u t ^ q) :
    Summable fun u => ⨆ t, cell (1 / 2) c y u t ^ (3 : ℝ) := by
  have hev : ∀ᶠ u in cofinite, (⨆ t, cell (1 / 2) c y u t ^ q) ≤ 1 :=
    hsum.tendsto_cofinite_zero.eventually_le_const zero_lt_one
  apply Summable.of_norm_bounded_eventually hsum
  filter_upwards [hev] with u hu
  have hsup0 : 0 ≤ ⨆ t, cell (1 / 2) c y u t ^ (3 : ℝ) :=
    iSup_rpow_nonneg_of_cellRegularity (hy u) (by norm_num)
  rw [Real.norm_of_nonneg hsup0]
  apply ciSup_le
  intro t
  have hnonneg := cell_nonneg_of_cellRegularity (hy u) t
  have hle : cell (1 / 2) c y u t ^ q ≤ 1 :=
    (le_ciSup (bddAbove_rpow_of_cellRegularity (hy u) (by linarith [hq.1])) t).trans hu
  have hle_one : cell (1 / 2) c y u t ≤ 1 := by
    rcases hnonneg.eq_or_lt with hzero | hpos
    · rw [← hzero]
      exact zero_le_one
    · rcases (Real.rpow_le_one_iff_of_pos hpos).mp hle with hbad | hgood
      · linarith [hbad.2, hq.1]
      · exact hgood.1
  exact (Real.rpow_le_rpow_of_exponent_ge' hnonneg hle_one (by linarith [hq.1]) hq.2.le).trans
    (le_ciSup (bddAbove_rpow_of_cellRegularity (hy u) (by linarith [hq.1])) t)

/-- The limiting cells are almost surely nonnegative and uniformly cube-summable. -/
theorem ae_cellCubeSummability {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    {c : ℝ≥0} (hc : 0 < c) (hsum : ∃ q ∈ Ioo (2 : ℝ) 3,
      ∀ᵐ ω ∂μ, Summable fun u => ⨆ t, cell (1 / 2) c (ξ ω) u t ^ q) :
    ∀ᵐ ω ∂μ, (∀ u t, 0 ≤ cellAt (1 / 2) c (ξ ω) u t) ∧
      (∀ t, Summable fun u => cellAt (1 / 2) c (ξ ω) u t ^ 3) ∧
      Summable fun u => ⨆ t, cell (1 / 2) c (ξ ω) u t ^ (3 : ℝ) := by
  obtain ⟨q, hq, hsum⟩ := hsum
  filter_upwards [CellMoments.ae_cellPathRegularity μ hξ (γ := (1 / 2 : ℝ))
    (by norm_num) hc, hsum] with ω hy hω
  have hcube := summable_iSup_cube_of_summable hq hy hω
  refine ⟨fun u t => cellAt_nonneg hy u t, fun t => ?_, hcube⟩
  apply Summable.of_nonneg_of_le (fun u => pow_nonneg (cellAt_nonneg hy u t) 3) _ hcube
  intro u
  rw [← Real.rpow_natCast _ 3]
  exact cellAt_cube_le_iSup hy u t

end PlanarMapsGrowthFragmentations.Theorem1Node
