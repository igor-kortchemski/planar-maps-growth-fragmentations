/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.GenerationsMoments

/-!
# Almost-sure summability and generation tails

The finite supremum expectation gives cube-summability and the tail estimate of Lemma 20.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.Generations

open CellScale LampertiPath

theorem cellAt_nonneg {γ : ℝ} {c : ℝ≥0} {y : Ulam → ℝ≥0 → ℝ}
    (hy : ∀ u, CellPathRegularity (cell γ c y u)) (u : Ulam) (t : ℝ≥0) :
    0 ≤ cellAt γ c y u t := by
  classical
  rw [cellAt]
  split_ifs
  · exact cell_nonneg_of_cellRegularity (hy u) _
  · exact le_rfl

theorem cellAt_cube_le_iSup {γ : ℝ} {c : ℝ≥0} {y : Ulam → ℝ≥0 → ℝ}
    (hy : ∀ u, CellPathRegularity (cell γ c y u)) (u : Ulam) (t : ℝ≥0) :
    cellAt γ c y u t ^ (3 : ℝ) ≤ ⨆ s, cell γ c y u s ^ (3 : ℝ) := by
  classical
  rw [cellAt]
  split_ifs with h
  · exact le_ciSup (bddAbove_rpow_of_cellRegularity (hy u) (by norm_num)) _
  · simpa using iSup_rpow_nonneg_of_cellRegularity (hy u) (by norm_num : (0 : ℝ) ≤ 3)

private theorem summable_iSup_cube {γ : ℝ} {c : ℝ≥0} {y : Ulam → ℝ≥0 → ℝ}
    (hy : ∀ u, CellPathRegularity (cell γ c y u))
    (hsum : Summable fun u => ⨆ t, cell γ c y u t ^ (5 / 2 : ℝ)) :
    Summable fun u => ⨆ t, cell γ c y u t ^ (3 : ℝ) := by
  have hev : ∀ᶠ u in cofinite, (⨆ t, cell γ c y u t ^ (5 / 2 : ℝ)) ≤ 1 :=
    hsum.tendsto_cofinite_zero.eventually_le_const zero_lt_one
  apply Summable.of_norm_bounded_eventually hsum
  filter_upwards [hev] with u hu
  have hsup0 : 0 ≤ ⨆ t, cell γ c y u t ^ (3 : ℝ) :=
    iSup_rpow_nonneg_of_cellRegularity (hy u) (by norm_num)
  rw [Real.norm_of_nonneg hsup0]
  apply ciSup_le
  intro t
  have hnonneg := cell_nonneg_of_cellRegularity (hy u) t
  have hhalf : cell γ c y u t ^ (5 / 2 : ℝ) ≤ ⨆ s, cell γ c y u s ^ (5 / 2 : ℝ) :=
    le_ciSup (bddAbove_rpow_of_cellRegularity (hy u) (by norm_num)) t
  have hle : cell γ c y u t ^ (5 / 2 : ℝ) ≤ 1 := hhalf.trans hu
  have hle_one : cell γ c y u t ≤ 1 := by
    rcases hnonneg.eq_or_lt with hzero | hpos
    · rw [← hzero]
      exact zero_le_one
    · rcases (Real.rpow_le_one_iff_of_pos hpos).mp hle with hbad | hgood
      · linarith [hbad.2]
      · exact hgood.1
  calc
    cell γ c y u t ^ (3 : ℝ) ≤ cell γ c y u t ^ (5 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge' hnonneg hle_one (by norm_num) (by norm_num)
    _ ≤ _ := hhalf

/-- Almost surely, the real suprema of cell cubes form a summable family. -/
theorem ae_summable_iSup_cube_of_inputs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    {γ : ℝ} {c : ℝ≥0} (hγ : 0 < γ) (hc : 0 < c) (hgen : CellGenerationLaw μ ξ γ c)
    (hκ : KappaNegative) :
    ∀ᵐ ω ∂μ, Summable fun u => ⨆ t, cell γ c (ξ ω) u t ^ (3 : ℝ) := by
  have hq : (5 / 2 : ℝ) ∈ Ioo 2 3 := by norm_num
  have hfin := lintegral_iSup_lt_top_of_inputs hξ hγ hc hgen hκ hq
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun u =>
      hgen.aemeasurable_iSup_rpow u (5 / 2 : ℝ) (by norm_num)) hfin.ne,
    CellMoments.ae_cellPathRegularity μ hξ hγ hc] with ω hsum hy
  have hreal : Summable fun u =>
      (⨆ t, ENNReal.ofReal (cell γ c (ξ ω) u t ^ (5 / 2 : ℝ))).toReal :=
    ENNReal.summable_toReal hsum.ne
  have hhalf : Summable fun u => ⨆ t, cell γ c (ξ ω) u t ^ (5 / 2 : ℝ) := by
    apply hreal.congr
    intro u
    rw [← ofReal_iSup_rpow_of_cellRegularity (hy u) (by norm_num),
      ENNReal.toReal_ofReal (iSup_rpow_nonneg_of_cellRegularity (hy u) (by norm_num))]
  exact summable_iSup_cube hy hhalf

/-- Almost surely, the cubes of all cells at all absolute times are simultaneously summable. -/
theorem ae_summable_cellAt_cube_of_inputs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    {γ : ℝ} {c : ℝ≥0} (hγ : 0 < γ) (hc : 0 < c) (hgen : CellGenerationLaw μ ξ γ c)
    (hκ : KappaNegative) :
    ∀ᵐ ω ∂μ, ∀ t, Summable fun u => cellAt γ c (ξ ω) u t ^ 3 := by
  filter_upwards [ae_summable_iSup_cube_of_inputs hξ hγ hc hgen hκ,
    CellMoments.ae_cellPathRegularity μ hξ hγ hc] with ω hsum hy
  intro t
  apply Summable.of_nonneg_of_le (fun u => pow_nonneg (cellAt_nonneg hy u t) 3) _ hsum
  intro u
  calc
    cellAt γ c (ξ ω) u t ^ 3 = cellAt γ c (ξ ω) u t ^ (3 : ℝ) :=
      (Real.rpow_natCast _ 3).symm
    _ ≤ _ := cellAt_cube_le_iSup hy u t

/-- The corresponding `ENNReal` supremum series is almost surely finite. -/
theorem ae_tsum_iSup_cube_lt_top_of_inputs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    {γ : ℝ} {c : ℝ≥0} (hγ : 0 < γ) (hc : 0 < c) (hgen : CellGenerationLaw μ ξ γ c)
    (hκ : KappaNegative) :
    ∀ᵐ ω ∂μ, (∑' u, ⨆ t, ENNReal.ofReal (cell γ c (ξ ω) u t ^ 3)) < ⊤ := by
  filter_upwards [ae_summable_iSup_cube_of_inputs hξ hγ hc hgen hκ,
    CellMoments.ae_cellPathRegularity μ hξ hγ hc] with ω hsum hy
  calc
    _ = ∑' u, ENNReal.ofReal (⨆ t, cell γ c (ξ ω) u t ^ (3 : ℝ)) := by
      apply tsum_congr
      intro u
      calc
        _ = ⨆ t, ENNReal.ofReal (cell γ c (ξ ω) u t ^ (3 : ℝ)) := by
          apply iSup_congr
          intro t
          exact congrArg ENNReal.ofReal (Real.rpow_natCast _ 3).symm
        _ = _ := (ofReal_iSup_rpow_of_cellRegularity (hy u) (by norm_num)).symm
    _ = ENNReal.ofReal (∑' u, ⨆ t, cell γ c (ξ ω) u t ^ (3 : ℝ)) :=
      (ENNReal.ofReal_tsum_of_nonneg
        (fun u => iSup_rpow_nonneg_of_cellRegularity (hy u) (by norm_num)) hsum).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

private theorem eventually_mem_ulamBlock (u : Ulam) : ∀ᶠ k in atTop, u ∈ ulamBlock k := by
  apply eventually_atTop.2
  refine ⟨u.sum + u.length + 1, fun k hk => ?_⟩
  constructor
  · omega
  · intro j hj
    have hjs := List.le_sum_of_mem hj
    omega

private theorem eventually_ulamBlock_subset (F : Finset Ulam) :
    ∀ᶠ k in atTop, (F : Set Ulam) ⊆ ulamBlock k := by
  apply (Finset.eventually_all F).2
  intro u _
  exact eventually_mem_ulamBlock u

/-- Tail convergence over the complements of the finite Ulam blocks for any finite
nonnegative series. -/
theorem tendsto_ulamBlock_compl_tsum {f : Ulam → ℝ≥0∞} (hf : ∑' u, f u ≠ ⊤) :
    Tendsto (fun k => ∑' u : ↥(ulamBlock k)ᶜ, f u.1) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact (not_lt_of_ge bot_le ha).elim
  · intro a ha
    obtain ⟨F, hF⟩ := eventually_atTop.1
      ((tendsto_order.1 (ENNReal.tendsto_tsum_compl_atTop_zero hf)).2 a ha)
    filter_upwards [eventually_ulamBlock_subset F] with k hk
    apply lt_of_le_of_lt _ (hF F le_rfl)
    change (∑' u : ↥(ulamBlock k)ᶜ, f u.1) ≤ ∑' u : ↥(↑F : Set Ulam)ᶜ, f u.1
    rw [tsum_subtype ((ulamBlock k)ᶜ) f, tsum_subtype ((↑F : Set Ulam)ᶜ) f]
    apply ENNReal.tsum_le_tsum
    intro u
    apply Set.indicator_le_indicator_of_subset _ (fun _ => bot_le) u
    intro v hv hvF
    exact hv (hk hvF)

/-- **Lemma 20**, with the sign of `kappa` and the generation independence identities as
explicit inputs. -/
theorem lemma20_of_inputs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    {γ : ℝ} {c : ℝ≥0} (hγ : 0 < γ) (hc : 0 < c) (hgen : CellGenerationLaw μ ξ γ c)
    (hκ : KappaNegative) :
    ∀ᵐ ω ∂μ, Tendsto (fun k => ⨆ t, ∑' u : ↥(ulamBlock k)ᶜ,
      ENNReal.ofReal (cell γ c (ξ ω) u t ^ 3)) atTop (𝓝 0) := by
  filter_upwards [ae_tsum_iSup_cube_lt_top_of_inputs hξ hγ hc hgen hκ] with ω hsum
  have htail := tendsto_ulamBlock_compl_tsum
    (f := fun u => ⨆ t, ENNReal.ofReal (cell γ c (ξ ω) u t ^ 3)) hsum.ne
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
  · exact Filter.Eventually.of_forall fun _ => bot_le
  · apply Filter.Eventually.of_forall
    intro k
    apply iSup_le
    intro t
    exact ENNReal.tsum_le_tsum fun u => le_iSup
      (fun s => ENNReal.ofReal (cell γ c (ξ ω) u.1 s ^ 3)) t

end PlanarMapsGrowthFragmentations.Generations
