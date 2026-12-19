/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.LampertiPath
public import PlanarMapsGrowthFragmentations.Paths.InverseSamplingClock

/-!
# Changing the index of the Lamperti path in Proposition 12
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.Proposition12Node

open LampertiPath K4InverseSampling

private theorem tTri_pos : 0 < tTri := by
  exact div_pos (NNReal.sqrt_pos.mpr (by norm_num))
    (mul_pos (by norm_num) (NNReal.sqrt_pos.mpr NNReal.pi_pos))

private theorem aTri_pos : 0 < aTri := by
  unfold aTri
  positivity

/-- The factor multiplying peeling time in the Lamperti transform is positive. -/
theorem peelingSpeed_pos : 0 < 2 * tTri := mul_pos (by norm_num) tTri_pos

/-- The live time interval of the limit in peeling time. -/
noncomputable def rootLifetime (y : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  lifetime (3 / 2) y / ((2 * tTri : ℝ≥0) : ℝ≥0∞)

/-- The clock expressed through the two Lamperti clocks with the same driving path. -/
noncomputable def lampertiHeight (y : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ≥0 :=
  aTri / (2 * tTri) * (clock (1 / 2) y (inverseClock (3 / 2) y (2 * tTri * s))).toNNReal

/-- A time is live exactly when its rescaled peeling time precedes the Lamperti lifetime. -/
theorem before_rootLifetime_iff {y : ℝ≥0 → ℝ} {s : ℝ≥0} :
    s ∈ beforeAbsorption (rootLifetime y) ↔
      ((2 * tTri * s : ℝ≥0) : ℝ≥0∞) < lifetime (3 / 2) y := by
  change (s : ℝ≥0∞) < _ ↔ _
  have h0 : ((2 * tTri : ℝ≥0) : ℝ≥0∞) ≠ 0 := by exact_mod_cast peelingSpeed_pos.ne'
  rw [rootLifetime, ENNReal.lt_div_iff_mul_lt (Or.inl h0) (Or.inl ENNReal.coe_ne_top),
    mul_comm (↑s : ℝ≥0∞), ← ENNReal.coe_mul]

/-- The Lamperti expression for the live height clock is strictly increasing. -/
theorem strictMonoOn_lampertiHeight {y : ℝ≥0 → ℝ} (hy : IsCadlag y) :
    StrictMonoOn (lampertiHeight y) (beforeAbsorption (rootLifetime y)) := by
  intro s hs t ht hst
  apply mul_lt_mul_of_pos_left _ (div_pos aTri_pos peelingSpeed_pos)
  apply (ENNReal.toNNReal_lt_toNNReal (clock_ne_top hy _) (clock_ne_top hy _)).mpr
  apply strictMono_clock hy
  exact strictMonoOn_inverseClock hy (before_rootLifetime_iff.mp hs)
    (before_rootLifetime_iff.mp ht) (mul_lt_mul_of_pos_left hst peelingSpeed_pos)


/-- The height clock starts at zero. -/
theorem lampertiHeight_zero {y : ℝ≥0 → ℝ} (hy : IsCadlag y) : lampertiHeight y 0 = 0 := by
  have h := inverseClock_clock (γ := 3 / 2) hy 0
  rw [clock_zero, ENNReal.toNNReal_zero] at h
  simp [lampertiHeight, h, clock_zero]

/-- The height clock is continuous on the interval of positive perimeter. -/
theorem continuousOn_lampertiHeight {y : ℝ≥0 → ℝ} (hy : IsCadlag y) :
    ContinuousOn (lampertiHeight y) (beforeAbsorption (rootLifetime y)) := by
  have hi := (continuousOn_inverseClock (γ := 3 / 2) hy).comp
    (continuous_const.mul continuous_id).continuousOn
    (fun s hs => before_rootLifetime_iff.mp hs)
  have hc := (continuous_clock (γ := 1 / 2) hy).continuousOn.comp hi
    (mapsTo_univ _ _)
  exact continuousOn_const.mul
    (ENNReal.continuousOn_toNNReal.comp hc fun _ _ => clock_ne_top hy _)

/-- The rescaled peeling path stays arbitrarily small near its lifetime. -/
theorem smallBeforeAbsorption_cellXTilde {y : ℝ≥0 → ℝ} (hy : IsCadlag y)
    (hdecay : Tendsto y atTop atBot) :
    SmallBeforeAbsorption (rootLifetime y) (fun s => cellXTilde y (2 * tTri * s)) := by
  intro ε hε
  obtain ⟨U, hU⟩ := eventually_atTop.1 (hdecay.eventually_lt_atBot (Real.log ε))
  let v := U + 1
  let T := (clock (3 / 2) y v).toNNReal / (2 * tTri)
  have hT : 2 * tTri * T = (clock (3 / 2) y v).toNNReal :=
    mul_div_cancel₀ _ peelingSpeed_pos.ne'
  have hlt : T ∈ beforeAbsorption (rootLifetime y) := by
    rw [before_rootLifetime_iff, hT, ENNReal.coe_toNNReal (clock_ne_top hy _)]
    exact clock_lt_lifetime hy v
  have hv : 0 < (clock (3 / 2) y v).toNNReal := by
    rw [← ENNReal.coe_pos, ENNReal.coe_toNNReal (clock_ne_top hy _), ← clock_zero (γ := 3 / 2)]
    exact strictMono_clock hy (by dsimp [v]; positivity)
  refine ⟨T, hlt, div_pos hv peelingSpeed_pos, ?_⟩
  intro t ht
  change |lamperti (3 / 2) y (2 * tTri * t)| < ε
  by_cases hp : t ∈ beforeAbsorption (rootLifetime y)
  · have hvt : v ≤ inverseClock (3 / 2) y (2 * tTri * t) := by
      have hh := (strictMonoOn_inverseClock hy).monotoneOn
        (before_rootLifetime_iff.mp hlt) (before_rootLifetime_iff.mp hp)
        (mul_le_mul_of_nonneg_left ht (zero_le : 0 ≤ 2 * tTri))
      rwa [hT, inverseClock_clock hy] at hh
    have he := hU _ ((le_self_add (a := U) (b := 1)).trans hvt)
    rw [lamperti_eq_exp hy (before_rootLifetime_iff.mp hp),
      abs_of_pos (Real.exp_pos _), ← Real.exp_log hε]
    exact Real.exp_lt_exp.mpr he
  · have hp' := not_lt.mp (fun h => hp (before_rootLifetime_iff.mpr h))
    rw [lamperti_eq_zero hp', abs_zero]
    exact hε

/-- At the peeling time corresponding to a driving time, the height reading gives the
index-`1/2` Lamperti value with the speed in Proposition 12. -/
theorem cellXBar_lampertiHeight {y : ℝ≥0 → ℝ} (hy : IsCadlag y)
    {s : ℝ≥0} (hs : s ∈ beforeAbsorption (rootLifetime y)) :
    cellXBar y (lampertiHeight y s) = cellXTilde y (2 * tTri * s) := by
  let v := inverseClock (3 / 2) y (2 * tTri * s)
  have he : 2 * tTri / aTri * lampertiHeight y s = (clock (1 / 2) y v).toNNReal := by
    change 2 * tTri / aTri * (aTri / (2 * tTri) * (clock (1 / 2) y v).toNNReal) = _
    field_simp [aTri_pos.ne', tTri_pos.ne']
  have hv : (((clock (1 / 2) y v).toNNReal : ℝ≥0) : ℝ≥0∞) < lifetime (1 / 2) y := by
    rw [ENNReal.coe_toNNReal (clock_ne_top hy _)]
    exact clock_lt_lifetime hy v
  rw [cellXBar, cellX, he, lamperti_eq_exp hy hv, inverseClock_clock hy,
    cellXTilde, lamperti_eq_exp hy (before_rootLifetime_iff.mp hs)]

/-- Sampling the live peeling path with the Lamperti height clock gives the full limit in
Proposition 12, including the zero path after the height lifetime. -/
theorem inverseClockPath_lampertiHeight {y : ℝ≥0 → ℝ} (hy : IsCadlag y) :
    inverseClockPath (rootLifetime y) (lampertiHeight y)
      (fun s => cellXTilde y (2 * tTri * s)) = cellXBar y := by
  classical
  funext r
  by_cases hr : ∃ s ∈ beforeAbsorption (rootLifetime y), lampertiHeight y s = r
  · rw [← hr.choose_spec.2, inverseClockPath_apply (strictMonoOn_lampertiHeight hy)
      hr.choose_spec.1, cellXBar_lampertiHeight hy hr.choose_spec.1]
  · rw [inverseClockPath, dite_eq_right hr, cellXBar, cellX]
    apply (lamperti_eq_zero _).symm
    by_contra! h
    let v := inverseClock (1 / 2) y (2 * tTri / aTri * r)
    let s := (clock (3 / 2) y v).toNNReal / (2 * tTri)
    have hs : 2 * tTri * s = (clock (3 / 2) y v).toNNReal := by
      exact mul_div_cancel₀ _ peelingSpeed_pos.ne'
    have hpre : s ∈ beforeAbsorption (rootLifetime y) := by
      rw [before_rootLifetime_iff, hs, ENNReal.coe_toNNReal (clock_ne_top hy _)]
      exact clock_lt_lifetime hy _
    have hv := congrArg ENNReal.toNNReal (clock_inverseClock hy h)
    change (clock (1 / 2) y v).toNNReal = _ at hv
    apply hr
    refine ⟨s, hpre, ?_⟩
    rw [lampertiHeight, hs, inverseClock_clock hy, hv, ENNReal.toNNReal_coe]
    field_simp [aTri_pos.ne', tTri_pos.ne']

end PlanarMapsGrowthFragmentations.Proposition12Node
