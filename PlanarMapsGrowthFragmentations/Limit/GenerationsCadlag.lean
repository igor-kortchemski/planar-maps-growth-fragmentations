/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.GenerationsSummability
public import PlanarMapsGrowthFragmentations.Paths.Ell3Paths

/-!
# Càdlàg paths of ranked cell systems
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.Generations

open CellScale LampertiPath

private theorem isCadlag_delayed {b : ℝ≥0∞} {f : ℝ≥0 → ℝ} (hf : IsCadlag f) :
    IsCadlag fun (t : ℝ≥0) => if b ≤ (t : ℝ≥0∞) then f (t - b.toNNReal) else 0 := by
  by_cases hbtop : b = ⊤
  · subst b
    have heq : (fun (t : ℝ≥0) => if (⊤ : ℝ≥0∞) ≤ (t : ℝ≥0∞) then
        f (t - (⊤ : ℝ≥0∞).toNNReal) else 0) = fun _ => (0 : ℝ) := by
      funext t
      simp
    rw [heq]
    exact IsCadlag.const
  have hcont : Continuous (fun s : ℝ≥0 => s - b.toNNReal) :=
    by fun_prop
  constructor
  · intro t
    by_cases hbt : b ≤ (t : ℝ≥0∞)
    · have hrc : ContinuousWithinAt f (Ici (t - b.toNNReal)) (t - b.toNNReal) :=
        continuousWithinAt_Ioi_iff_Ici.mp (hf.isRightContinuous (t - b.toNNReal))
      have hage : ContinuousWithinAt (fun s : ℝ≥0 => s - b.toNNReal) (Ioi t) t :=
        hcont.continuousWithinAt
      have hmap : MapsTo (fun s : ℝ≥0 => s - b.toNNReal) (Ioi t)
          (Ici (t - b.toNNReal)) := by
        intro s hs
        have hst : t ≤ s := hs.le
        exact tsub_le_tsub_right hst _
      have hcomp : ContinuousWithinAt (fun s : ℝ≥0 => f (s - b.toNNReal)) (Ioi t) t :=
        ContinuousWithinAt.comp (f := fun s : ℝ≥0 => s - b.toNNReal)
          (g := f) hrc hage hmap
      apply hcomp.congr
      · intro s hs
        have hts : b ≤ (s : ℝ≥0∞) := hbt.trans (by exact_mod_cast hs.le)
        exact ite_eq_left hts
      · exact ite_eq_left hbt
    · have hlt : t < b.toNNReal := by
        apply ENNReal.coe_lt_coe.mp
        rw [ENNReal.coe_toNNReal hbtop]
        exact lt_of_not_ge hbt
      apply continuousWithinAt_const.congr_of_eventuallyEq
      · filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
          (Iio_mem_nhds hlt)] with s hs
        apply ite_eq_right
        intro hbs
        have hts : (s : ℝ≥0∞) < b := by
          rw [← ENNReal.coe_toNNReal hbtop]
          exact_mod_cast hs
        exact (not_le_of_gt hts) hbs
      · exact ite_eq_right hbt
  · intro t
    by_cases htb : (t : ℝ≥0∞) ≤ b
    · refine ⟨0, ?_⟩
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hstNN : s < t := hs
      have hst : (s : ℝ≥0∞) < (t : ℝ≥0∞) := by exact_mod_cast hstNN
      apply Eq.symm
      apply ite_eq_right
      intro hbs
      have hts : (t : ℝ≥0∞) ≤ (s : ℝ≥0∞) := htb.trans hbs
      exact (not_le_of_gt hst) hts
    · have hbt : b < (t : ℝ≥0∞) := lt_of_not_ge htb
      obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT (t - b.toNNReal)
      refine ⟨l, ?_⟩
      have hbtNN : b.toNNReal < t := by
        apply ENNReal.coe_lt_coe.mp
        rw [ENNReal.coe_toNNReal hbtop]
        exact hbt
      have hage : Tendsto (fun s : ℝ≥0 => s - b.toNNReal) (𝓝[<] t)
          (𝓝[<] (t - b.toNNReal)) := by
        apply tendsto_nhdsWithin_iff.2
        constructor
        · exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
            (Ioi_mem_nhds hbtNN), self_mem_nhdsWithin] with s hsb hst
          have hsb' : b.toNNReal ≤ s := hsb.le
          exact (tsub_lt_tsub_iff_right hsb').2 hst
      apply hl.comp hage |>.congr'
      filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (Ioi_mem_nhds hbtNN)] with s hs
      have hbs : b ≤ (s : ℝ≥0∞) := by
        rw [← ENNReal.coe_toNNReal hbtop]
        have hs' : b.toNNReal ≤ s := hs.le
        exact_mod_cast hs'
      exact (ite_eq_left hbs).symm

private theorem isCadlag_cellAt {γ : ℝ} {c : ℝ≥0} {y : Ulam → ℝ≥0 → ℝ} (u : Ulam)
    (hy : IsCadlag (cell γ c y u)) : IsCadlag (cellAt γ c y u) := by
  apply isCadlag_delayed hy

/-- Almost surely, ranking gives a càdlàg `Ell3Dec` path. -/
theorem ae_isCadlag_growthFragmentation_of_inputs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    {γ : ℝ} {c : ℝ≥0} (hγ : 0 < γ) (hc : 0 < c) (hgen : CellGenerationLaw μ ξ γ c)
    (hκ : KappaNegative) :
    ∀ᵐ ω ∂μ, IsCadlag (growthFragmentation γ c (ξ ω)) := by
  filter_upwards [ae_summable_iSup_cube_of_inputs hξ hγ hc hgen hκ,
    CellMoments.ae_cellPathRegularity μ hξ hγ hc] with ω hsum hy
  apply NodeB2.isCadlag_ranked (fun u t => cellAt γ c (ξ ω) u t)
  · exact fun u t => cellAt_nonneg hy u t
  · exact fun u => isCadlag_cellAt u (hy u).2.1
  · intro T ε hε
    obtain ⟨F, hF⟩ := NodeB2.exists_forall_cubeTail_le_of_dominated
      (x := fun (t : Iic T) u => cellAt γ c (ξ ω) u t.1)
      (b := fun u => ⨆ t, cell γ c (ξ ω) u t ^ (3 : ℝ)) hsum (fun t u => by
        calc
          cellAt γ c (ξ ω) u t.1 ^ 3 = cellAt γ c (ξ ω) u t.1 ^ (3 : ℝ) :=
            (Real.rpow_natCast _ 3).symm
          _ ≤ _ := cellAt_cube_le_iSup hy u t.1) hε
    exact ⟨F, fun t ht => hF ⟨t, ht⟩⟩

/-- The expectation and path conclusions of **Corollary 4** from the explicit inputs. -/
theorem bertoinCorollary4_of_inputs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    {γ : ℝ} {c : ℝ≥0} (hγ : 0 < γ) (hc : 0 < c) (hgen : CellGenerationLaw μ ξ γ c)
    (hκ : KappaNegative) :
    (∀ q ∈ Ioo (2 : ℝ) 3,
      ∫⁻ ω, ∑' u, ⨆ t, ENNReal.ofReal (cell γ c (ξ ω) u t ^ q) ∂μ < ⊤) ∧
      ∀ᵐ ω ∂μ, (∀ t, Summable fun u => cellAt γ c (ξ ω) u t ^ 3) ∧
        IsCadlag (growthFragmentation γ c (ξ ω)) := by
  refine ⟨fun q hq => lintegral_iSup_lt_top_of_inputs hξ hγ hc hgen hκ hq, ?_⟩
  filter_upwards [ae_summable_cellAt_cube_of_inputs hξ hγ hc hgen hκ,
    ae_isCadlag_growthFragmentation_of_inputs hξ hγ hc hgen hκ] with ω hsum hcad
  exact ⟨hsum, hcad⟩

end PlanarMapsGrowthFragmentations.Generations
