/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import PlanarMapsGrowthFragmentations.Proofs.Corollary27Discrete
public import PlanarMapsGrowthFragmentations.Proofs.Corollary27Extinction

/-!
# Approximation of the normalized extinction time
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace PlanarMapsGrowthFragmentations
namespace Corollary27Proof

open Generations

/-- The window used in the height approximation. -/
def heightWindow (k : ℕ) : ℝ≥0 := (k : ℝ≥0) + 1

/-- The perimeter threshold used in the height approximation. -/
noncomputable def perimeterThreshold (k : ℕ) : ℝ := ((heightWindow k : ℝ)⁻¹) ^ 4

theorem heightWindow_pos (k : ℕ) : 0 < heightWindow k := by unfold heightWindow; positivity

theorem perimeterThreshold_pos (k : ℕ) : 0 < perimeterThreshold k :=
  pow_pos (inv_pos.mpr (heightWindow_pos k)) _

theorem tendsto_heightWindow : Tendsto (fun k => (heightWindow k : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun k => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
  simp [heightWindow]

theorem tendsto_perimeterThreshold : Tendsto perimeterThreshold atTop (𝓝 0) := by
  have h : Tendsto (fun k => ((heightWindow k : ℝ)⁻¹) ^ 4) atTop (𝓝 ((0 : ℝ) ^ 4)) :=
    tendsto_heightWindow.inv_tendsto_atTop.pow 4
  change Tendsto (fun k => ((heightWindow k : ℝ)⁻¹) ^ 4) atTop (𝓝 0)
  simpa only [zero_pow (by decide : 4 ≠ 0)] using h

/-- Soft height approximations converge when the path is positive before its extinction time
and zero after it. -/
theorem tendsto_approxHeight_of_extinction {f : ℝ≥0 → Ell3Dec} {H : ℝ} (hH : 0 ≤ H)
    (hLive : ∀ t : ℝ≥0, (t : ℝ) < H → 0 < f t 0)
    (hDead : ∀ t : ℝ≥0, H < (t : ℝ) → f t 0 = 0) :
    Tendsto (fun k => approxHeight (heightWindow k) (perimeterThreshold k) f) atTop (𝓝 H) := by
  refine tendsto_order.2 ⟨?_, fun b hb => .of_forall fun k =>
    (approxHeight_le hH hDead).trans_lt hb⟩
  intro b hb
  by_cases h : b < 0
  · exact .of_forall fun k => h.trans_le (approxHeight_nonneg _ _ _)
  obtain ⟨s, hbs, hsH⟩ := exists_between hb
  let t : ℝ≥0 := ⟨s, (le_of_not_gt h).trans hbs.le⟩
  have hp := hLive t hsH
  filter_upwards [tendsto_heightWindow.eventually_ge_atTop s,
    tendsto_perimeterThreshold.eventually (Iio_mem_nhds hp)] with k hwin hper
  exact hbs.trans_le (le_approxHeight (show t ≤ heightWindow k from hwin)
    (perimeterThreshold_pos k) (mem_Iio.mp hper).le)

/-- The normalized extinction time agrees almost surely with the limit of soft height
approximations of the time-rescaled growth-fragmentation. -/
theorem ae_tendsto_approxHeight_growthFragmentation {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    (hs : ∀ᵐ ω ∂μ, ∀ t, Summable fun u => cellAt (1 / 2) 1 (ξ ω) u t ^ 3) :
    ∀ᵐ ω ∂μ, Tendsto (fun k => approxHeight (heightWindow k) (perimeterThreshold k)
        (fun t => growthFragmentation (1 / 2) 1 (ξ ω) (2 * tTri / aTri * t)))
      atTop (𝓝 (aTri / (2 * tTri) * (extinctionTime (1 / 2) 1 (ξ ω)).toReal : ℝ)) := by
  have ht : 0 < tTri :=
    div_pos (NNReal.sqrt_pos.mpr (by norm_num))
      (mul_pos (by norm_num) (NNReal.sqrt_pos.mpr NNReal.pi_pos))
  have ha : 0 < aTri := by unfold aTri; positivity
  let c : ℝ≥0 := 2 * tTri / aTri
  have hc : 0 < c := by dsimp [c]; positivity
  have hscale : (aTri / (2 * tTri) : ℝ) = (c : ℝ)⁻¹ := by
    rw [show (c : ℝ) = 2 * (tTri : ℝ) / aTri by simp [c]]
    exact (inv_div _ _).symm
  filter_upwards [finiteExtinction Ω μ ξ hξ, hs,
    CellMoments.ae_cellPathRegularity μ hξ (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one]
    with ω hfin hsum hreg
  let e := extinctionTime (1 / 2) 1 (ξ ω)
  have he : e ≠ ⊤ := hfin.ne
  rw [hscale]
  change Tendsto (fun k => approxHeight (heightWindow k) (perimeterThreshold k)
    (fun t => growthFragmentation (1 / 2) 1 (ξ ω) (c * t))) atTop (𝓝 ((c : ℝ)⁻¹ * e.toReal))
  refine tendsto_approxHeight_of_extinction (by positivity) ?_ ?_
  · intro t h
    have hc' : 0 < (c : ℝ) := hc
    have hct : ((c * t : ℝ≥0) : ℝ≥0∞) < e := by
      rw [← ENNReal.coe_toNNReal he, ENNReal.coe_lt_coe]
      change ((c * t : ℝ≥0) : ℝ) < e.toReal
      push_cast
      rw [← div_eq_inv_mul, lt_div_iff₀ hc'] at h
      simpa only [mul_comm] using h
    have hnz : ∃ u, cellAt (1 / 2) 1 (ξ ω) u (c * t) ≠ 0 := by
      by_contra! hzero
      exact hct.not_ge (iInf_le_of_le (c * t) (iInf_le_of_le hzero le_rfl))
    exact (ranked_head_pos_iff (fun u => cellAt_nonneg hreg u _) (hsum _)).mpr
      (hnz.imp fun u hu => lt_of_le_of_ne (cellAt_nonneg hreg u _) hu.symm)
  · intro t h
    have hc' : 0 < (c : ℝ) := hc
    have hct : e < ((c * t : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.coe_toNNReal he, ENNReal.coe_lt_coe]
      change e.toReal < ((c * t : ℝ≥0) : ℝ)
      push_cast
      rw [← div_eq_inv_mul, div_lt_iff₀ hc'] at h
      simpa only [mul_comm] using h
    have hzero := all_cellAt_zero_of_extinctionTime_lt hreg hct
    apply le_antisymm _ ((growthFragmentation (1 / 2) 1 (ξ ω) (c * t)).2.2 0)
    apply le_of_not_gt
    intro hp
    obtain ⟨u, hu⟩ := (ranked_head_pos_iff (fun u => cellAt_nonneg hreg u _)
      (hsum _)).mp hp
    exact hu.ne' (hzero u)

end Corollary27Proof
end PlanarMapsGrowthFragmentations
