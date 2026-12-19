/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition12Coupling
public import PlanarMapsGrowthFragmentations.Proofs.Proposition12Cutoff
public import PlanarMapsGrowthFragmentations.Limit.CellMeasurable

/-!
# Lifting the limit law of the root clock to its driving path
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

universe u

namespace PlanarMapsGrowthFragmentations.Proposition12Node

private theorem decay_iff_rat (y : CadlagPath ℝ) :
    Tendsto (⇑y) atTop atBot ↔
      ∀ m : ℕ, ∃ N : ℕ, ∀ q : ℚ, (N : ℝ≥0) ≤ Real.toNNReal q → y (Real.toNNReal q) ≤ -(m : ℝ) := by
  constructor
  · intro h m
    obtain ⟨t, ht⟩ := eventually_atTop.1 (h.eventually_le_atBot (-(m : ℝ)))
    obtain ⟨N, hN⟩ := exists_nat_ge t
    exact ⟨N, fun q hq => ht _ (hN.trans hq)⟩
  · intro h
    apply tendsto_atBot.mpr
    intro b
    obtain ⟨m, hm⟩ := exists_nat_ge (-b)
    obtain ⟨N, hN⟩ := h m
    filter_upwards [eventually_ge_atTop (N : ℝ≥0)] with t ht
    let R : Set ℝ≥0 := range fun q : ℚ => Real.toNNReal q
    have hne : (𝓝[>] t ⊓ 𝓟 R).NeBot := by
      refine inf_principal_neBot_iff.2 fun U hU => ?_
      obtain ⟨v, hv, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hU
      obtain ⟨q, -, hq₁, hq₂⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).1 hv
      exact ⟨_, hsub ⟨hq₁, hq₂⟩, q, rfl⟩
    have htend := (y.isCadlag.isRightContinuous t).tendsto.mono_left
      (inf_le_left (b := 𝓟 R))
    apply (le_of_tendsto htend ?_).trans (by linarith : -(m : ℝ) ≤ b)
    filter_upwards [mem_inf_of_left self_mem_nhdsWithin,
      mem_inf_of_right (mem_principal_self _)] with s hst hs
    obtain ⟨q, rfl⟩ := hs
    exact hN q (ht.trans hst.le)

private theorem measurableSet_decay :
    MeasurableSet {y : CadlagPath ℝ | Tendsto (⇑y) atTop atBot} := by
  rw [show {y : CadlagPath ℝ | Tendsto (⇑y) atTop atBot} =
      ⋂ m : ℕ, ⋃ N : ℕ, ⋂ q : ℚ, {y : CadlagPath ℝ |
        (N : ℝ≥0) ≤ Real.toNNReal q → y (Real.toNNReal q) ≤ -(m : ℝ)} by
    ext y
    simpa only [mem_ofPred_eq, mem_iInter, mem_iUnion] using decay_iff_rat y]
  refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun q => ?_
  by_cases h : (N : ℝ≥0) ≤ Real.toNNReal q
  · simpa only [h, true_implies] using
      measurableSet_le (CadlagPath.measurable_eval (Real.toNNReal q)) measurable_const
  · simp [h]

private theorem driver_lifetime_measurable (γ : ℝ) :
    Measurable fun y : CadlagPath ℝ => lifetime γ y :=
  CellMeasurable.measurable_lifetime (fun y => y.isCadlag) CadlagPath.measurable_eval γ

private theorem driver_lamperti_measurable (γ : ℝ) (t : ℝ≥0) :
    Measurable fun y : CadlagPath ℝ => lamperti γ y t :=
  (CellMeasurable.measurable_lamperti (fun y => y.isCadlag) CadlagPath.measurable_eval γ).comp
    (measurable_id.prodMk measurable_const)

private theorem driver_height_measurable (t : ℝ≥0) :
    Measurable fun y : CadlagPath ℝ => (stoppedLampertiHeight y t : ℝ) := by
  classical
  have hm := (CellMeasurable.measurable_inverseClock (fun y : CadlagPath ℝ => y.isCadlag)
    CadlagPath.measurable_eval (3 / 2)).comp (measurable_id.prodMk
      (measurable_const (a := 2 * tTri * t)))
  have hb := (CellMeasurable.measurable_clock (fun y : CadlagPath ℝ => y.isCadlag)
    CadlagPath.measurable_eval (1 / 2)).comp (measurable_id.prodMk hm)
  have hc : Measurable fun y : CadlagPath ℝ => rootLifetime y :=
    (driver_lifetime_measurable (3 / 2)).div_const _
  have hB := ENNReal.measurable_toNNReal.comp (driver_lifetime_measurable (1 / 2))
  apply NNReal.continuous_coe.measurable.comp
  apply Measurable.ite (measurableSet_lt measurable_const hc)
  · exact measurable_const.mul (ENNReal.measurable_toNNReal.comp hb)
  · exact measurable_const.mul hB

/-- The good driving paths and their observed limit pairs form a measurable relation.
Agreement at rational times suffices because the limit pair is càdlàg on good drivers. -/
def LimitDriverMatches (y : CadlagPath ℝ) (z : CadlagPath (ℝ × ℝ) × ℝ≥0∞) : Prop :=
  Tendsto (⇑y) atTop atBot ∧ lifetime (3 / 2) y ≠ ⊤ ∧ lifetime (1 / 2) y ≠ ⊤ ∧
    z.2 = rootLifetime y ∧
    ∀ q : ℚ, z.1 (Real.toNNReal q) = fullLimitPair y (Real.toNNReal q)

/-- The graph of the limiting observation is measurable on the regular driving paths. -/
theorem measurableSet_limitDriverMatches :
    MeasurableSet {p : CadlagPath ℝ × (CadlagPath (ℝ × ℝ) × ℝ≥0∞) |
      LimitDriverMatches p.1 p.2} := by
  unfold LimitDriverMatches
  apply MeasurableSet.inter (measurable_fst measurableSet_decay)
  apply MeasurableSet.inter
    (((measurableSet_eq_fun (driver_lifetime_measurable (3 / 2)) measurable_const).compl).preimage
      measurable_fst)
  apply MeasurableSet.inter
    (((measurableSet_eq_fun (driver_lifetime_measurable (1 / 2)) measurable_const).compl).preimage
      measurable_fst)
  apply MeasurableSet.inter (measurableSet_eq_fun
    (measurable_snd.comp measurable_snd)
    (((driver_lifetime_measurable (3 / 2)).div_const _).comp measurable_fst))
  let P (q : ℚ) : Set (CadlagPath ℝ × (CadlagPath (ℝ × ℝ) × ℝ≥0∞)) :=
    {p | p.2.1 (Real.toNNReal q) = fullLimitPair p.1 (Real.toNNReal q)}
  have hmP (q : ℚ) : MeasurableSet (P q) := by
    let t := Real.toNNReal q
    have hm : Measurable fun p : CadlagPath ℝ × (CadlagPath (ℝ × ℝ) × ℝ≥0∞) => p.2.1 t :=
      (CadlagPath.measurable_eval t).comp (measurable_fst.comp measurable_snd)
    exact measurableSet_eq_fun hm
      (((driver_lamperti_measurable (3 / 2) (2 * tTri * t)).prodMk
        (driver_height_measurable t)).comp measurable_fst)
  have he : (⋂ q, P q) =
      {p | ∀ q : ℚ, p.2.1 (Real.toNNReal q) = fullLimitPair p.1 (Real.toNNReal q)} := by
    ext p
    simp only [mem_iInter, P, mem_ofPred_eq]
  exact Eq.mp (congrArg MeasurableSet he) (MeasurableSet.iInter hmP)

/-- Agreement with a regular driver recovers the limit pair at every time. -/
theorem LimitDriverMatches.path_eq {y : CadlagPath ℝ}
    {z : CadlagPath (ℝ × ℝ) × ℝ≥0∞} (h : LimitDriverMatches y z) :
    ⇑z.1 = fullLimitPair y := by
  have hX : IsCadlag (fun t => cellXTilde y (2 * tTri * t)) :=
    isCadlag_comp_monotone (LampertiPath.isCadlag_lamperti y.isCadlag h.1)
      (continuous_const.mul continuous_id)
      (fun _ _ hle => mul_le_mul_of_nonneg_left hle (zero_le : 0 ≤ 2 * tTri))
  have hH := (NNReal.continuous_coe.comp
    (continuous_stoppedLampertiHeight y.isCadlag h.2.1 h.2.2.1)).isCadlag
  let z' : CadlagPath (ℝ × ℝ) := ⟨fullLimitPair y,
    hX.continuous_comp₂ (φ := Prod.mk) hH continuous_id⟩
  have he : z.1 = z' := CadlagPath.evalRat_injective (funext h.2.2.2.2)
  rw [he]
  rfl

end PlanarMapsGrowthFragmentations.Proposition12Node
