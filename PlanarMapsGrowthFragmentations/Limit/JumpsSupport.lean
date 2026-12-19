/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import PlanarMapsGrowthFragmentations.Limit.JumpsMean

/-!
# Support of the driving jumps
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ZeroAtInfty

namespace PlanarMapsGrowthFragmentations.Xi

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → ℝ≥0 → ℝ}

/-- The process has almost surely no jump in any open null set for the Lévy measure
that excludes zero. -/
theorem ae_signedJump_notMem_open (hξ : IsXi ξ μ) {U : Set ℝ}
    (hU : IsOpen U) (h0 : 0 ∉ U) (hnull : levyMeasure U = 0) :
    ∀ᵐ ω ∂μ, ∀ s, signedJump (ξ ω) s ∉ U := by
  classical
  choose r hr hsub using fun x : U => Metric.isOpen_iff.mp hU x.1 x.2
  let b (x : U) : ContDiffBump x.1 :=
    ⟨r x / 4, r x / 2, div_pos (hr x) (by norm_num), by linarith [hr x]⟩
  let B (x : U) : Set ℝ := ball x.1 (b x).rOut
  have hB (x : U) : closedBall x.1 (b x).rOut ⊆ U := by
    refine (closedBall_subset_ball ?_).trans (hsub x)
    change r x / 2 < r x
    linarith [hr x]
  have hcover : (⋃ x : U, B x) = U := by
    apply subset_antisymm (iUnion_subset fun x => ball_subset_closedBall.trans (hB x))
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (b ⟨z, hz⟩).rOut_pos⟩
  obtain ⟨J, hJ, hEq⟩ := TopologicalSpace.isOpen_iUnion_countable B fun _ => isOpen_ball
  let : Countable J := hJ.to_subtype
  have htest (j : J) : ∀ᵐ ω ∂μ, ∀ s, (b j.1) (signedJump (ξ ω) s) = 0 := by
    let g : C₀(ℝ, ℝ) :=
      ⟨⟨b j.1, (b j.1).continuous⟩, (b j.1).hasCompactSupport.is_zero_at_infty⟩
    refine ae_test_eq_zero_at_jumps hξ g (b j.1).contDiff (b j.1).hasCompactSupport ?_
      (fun z => (b j.1).nonneg' z) ?_
    · have hnot : (0 : ℝ) ∉ closedBall j.1.1 (b j.1).rOut :=
        fun h => h0 (hB j.1 h)
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnot] with z hz
      exact (b j.1).zero_of_le_dist (not_le.mp (fun h => hz (mem_closedBall.mpr h))).le
    · have hUnull : ∀ᵐ z ∂levyMeasure, z ∉ U := ae_iff.mpr (by simpa using hnull)
      calc
        ∫ z, g z ∂levyMeasure = ∫ _ : ℝ, (0 : ℝ) ∂levyMeasure := by
          apply integral_congr_ae
          filter_upwards [hUnull] with z hz
          have hb : z ∉ closedBall j.1.1 (b j.1).rOut := fun h => hz (hB j.1 h)
          exact (b j.1).zero_of_le_dist (not_le.mp (fun h => hb (mem_closedBall.mpr h))).le
        _ = 0 := integral_zero _ _
  filter_upwards [ae_all_iff.mpr htest] with ω hw s hs
  rw [← hcover, ← hEq] at hs
  obtain ⟨j, hj, hjump⟩ := mem_iUnion₂.mp hs
  exact ((b j).pos_of_mem_ball hjump).ne' (hw ⟨j, hj⟩ s)

/-- All signed jumps lie between `log (1/2)` and zero almost surely. -/
theorem ae_signedJump_mem (hξ : IsXi ξ μ) :
    ∀ᵐ ω ∂μ, ∀ s, signedJump (ξ ω) s ∈ Icc (Real.log (1 / 2 : ℝ)) 0 := by
  have hPi : ∀ᵐ z ∂levyMeasure, z ∈ Icc (Real.log (1 / 2 : ℝ)) 0 := by
    rw [levyMeasure, ae_map_iff Real.measurable_log.aemeasurable
      (show MeasurableSet {z : ℝ | z ∈ Icc (Real.log (1 / 2 : ℝ)) 0} from measurableSet_Icc)]
    filter_upwards [ae_mem_nu] with x hx
    have hx0 : 0 < x := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hx.1
    exact ⟨Real.strictMonoOn_log.monotoneOn (by norm_num) hx0 hx.1, (Real.log_neg hx0 hx.2).le⟩
  have hlog : Real.log (1 / 2 : ℝ) ≤ 0 := (Real.log_neg (by norm_num) (by norm_num)).le
  have hU : IsOpen (Icc (Real.log (1 / 2 : ℝ)) 0)ᶜ := isClosed_Icc.isOpen_compl
  have h0 : (0 : ℝ) ∉ (Icc (Real.log (1 / 2 : ℝ)) 0)ᶜ := not_not.mpr ⟨hlog, le_rfl⟩
  have hnull : levyMeasure (Icc (Real.log (1 / 2 : ℝ)) 0)ᶜ = 0 := ae_iff.mp hPi
  exact (ae_signedJump_notMem_open hξ hU h0 hnull).mono fun _ hw s => not_not.mp (hw s)

/-- All jumps are nonpositive and strictly greater than minus one, almost surely. -/
theorem ae_drop_nonneg_and_lt_one (hξ : IsXi ξ μ) :
    ∀ᵐ ω ∂μ, ∀ s, 0 ≤ drop (ξ ω) s ∧ drop (ξ ω) s < 1 := by
  have hhalf : -1 < Real.log (1 / 2 : ℝ) := by
    have hexp : 2 < Real.exp 1 := by
      convert Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num) using 1
      norm_num
    rw [Real.lt_log_iff_exp_lt (by norm_num), Real.exp_neg]
    exact (inv_lt_comm₀ (Real.exp_pos _) (by norm_num)).2 (by simpa using hexp)
  filter_upwards [ae_signedJump_mem hξ] with ω hw s
  have hh := hw s
  change Real.log (1 / 2 : ℝ) ≤ signedJump (ξ ω) s ∧ signedJump (ξ ω) s ≤ 0 at hh
  unfold drop signedJump at *
  constructor <;> linarith [hh.1, hh.2]

end PlanarMapsGrowthFragmentations.Xi
