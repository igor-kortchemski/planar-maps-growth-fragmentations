/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.CellMeasurable
public import PlanarMapsGrowthFragmentations.Limit.JumpsCompensation
public import PlanarMapsGrowthFragmentations.Limit.JumpsIndependence
public import PlanarMapsGrowthFragmentations.Limit.XiPathLaw
public import BGW.Skorokhod.JumpDetection

/-!
# Clock observations and future jumps at a deterministic cut
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open BGW.Skorokhod

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

open LampertiPath

/-- A càdlàg version of a driver satisfies the same driving law. -/
theorem isXi_cadlag_version {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ) {Z : Ω → DLoc} (hZ : Measurable Z)
    (hv : (fun ω => (Z ω).1) =ᵐ[μ] ξ) : IsXi (fun ω => (Z ω).1) μ := by
  refine ⟨fun s => (DLoc.measurable_eval s).comp hZ, ae_of_all _ fun ω => (Z ω).2, ?_, ?_, ?_⟩
  · filter_upwards [hξ.zero, hv] with ω hw he
    exact (congrFun he _).trans hw
  · intro n u hu
    exact (hξ.indep n u hu).congr fun i => hv.mono fun ω hw => by simp [← hw]
  · intro s t hst q hq
    refine (mgf_congr (hv.mono fun ω hw => ?_)).trans (hξ.laplace s t hst q hq)
    rw [show (Z ω).1 = ξ ω from hw]

/-- The clock is jointly measurable on the space of càdlàg drivers. -/
theorem measurable_dloc_clock (γ : ℝ) :
    Measurable (fun z : DLoc × ℝ≥0 => clock γ z.1.1 z.2) :=
  CellMeasurable.measurable_clock (fun f : DLoc => f.2) DLoc.measurable_eval γ

/-- The history up to a deterministic cut, extended constantly beyond the cut. -/
def driverHistory (r : ℝ≥0) (f : DLoc) : DLoc :=
  extendToDLoc r (DLoc.restrict r f)

theorem measurable_driverHistory (r : ℝ≥0) : Measurable (driverHistory r) :=
  (measurable_extendToDLoc r).comp (DLoc.measurable_restrict r)

theorem clock_driverHistory {r s : ℝ≥0} (hs : s ≤ r) (γ : ℝ) (f : DLoc) :
    clock γ (driverHistory r f).1 s = clock γ f.1 s := by
  unfold clock
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have ht' : t.toNNReal ≤ r := Real.toNNReal_le_iff_le_coe.mpr (ht.2.trans hs)
  change ENNReal.ofReal (Real.exp (γ * f.1 (min t.toNNReal r))) =
    ENNReal.ofReal (Real.exp (γ * f.1 t.toNNReal))
  rw [min_eq_left ht']

/-- The path history and the future increments at a deterministic cut are independent. -/
theorem indepFun_driverHistory_shift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → DLoc} (hξ : IsXi (fun ω => (Z ω).1) μ) (r : ℝ≥0) :
    IndepFun (fun ω => driverHistory r (Z ω))
      (fun ω s => (Z ω).1 (r + s) - (Z ω).1 r) μ := by
  let A (ω : Ω) (s : Iic r) := (Z ω).1 s
  apply indep_of_indep_of_le (Xi.indepFun_process_shift hξ r) _ le_rfl
  change MeasurableSpace.comap (fun ω => driverHistory r (Z ω))
    (⨆ t, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤
      MeasurableSpace.comap A inferInstance
  rw [MeasurableSpace.comap_iSup, iSup_le_iff]
  intro t
  rw [MeasurableSpace.comap_comp]
  let st : Iic r := ⟨min t r, min_le_right _ _⟩
  change MeasurableSpace.comap ((fun x : Iic r → ℝ => x st) ∘ A) inferInstance ≤
    MeasurableSpace.comap A inferInstance
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply st).comap_le

/-- A countable evaluation test for a jump above a threshold near the start. -/
def earlyJump (ε : ℚ) (δ : ℝ≥0) : Set (ℝ≥0 → ℝ) :=
  {x | ∃ ε' : ℚ, ε < ε' ∧ ∀ n : ℕ, ∃ a b : ℚ≥0,
    0 < a ∧ a < b ∧ (b : ℝ≥0) < δ ∧ ((b : ℝ) - a < 1 / (n + 1)) ∧
      (ε' : ℝ) ≤ |x (b : ℝ≥0) - x (a : ℝ≥0)|}

theorem measurableSet_earlyJump (ε : ℚ) (δ : ℝ≥0) : MeasurableSet (earlyJump ε δ) := by
  let _ : Countable ℚ≥0 := NNRat.coe_injective.countable
  have hm (r : ℝ≥0) : Measurable (fun x : ℝ≥0 → ℝ => x r) := measurable_pi_apply r
  rw [show earlyJump ε δ =
      ⋃ e : ℚ, ⋃ _ : ε < e, ⋂ n : ℕ, ⋃ a : ℚ≥0, ⋃ b : ℚ≥0,
        ⋃ _ : 0 < a ∧ a < b ∧ (b : ℝ≥0) < δ ∧ ((b : ℝ) - a < 1 / (n + 1)),
          {x : ℝ≥0 → ℝ | (e : ℝ) ≤ |x (b : ℝ≥0) - x (a : ℝ≥0)|} by
    ext x
    simp only [earlyJump, mem_ofPred_eq, mem_iUnion, mem_iInter, exists_prop, and_assoc]]
  exact MeasurableSet.iUnion fun e => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun a =>
      MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun _ =>
        measurableSet_le measurable_const
          (continuous_abs.measurable.comp ((hm (b : ℝ≥0)).sub (hm (a : ℝ≥0))))

theorem mem_earlyJump_iff {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {ε : ℚ} (hε : 0 < ε)
    (δ : ℝ≥0) :
    f ∈ earlyJump ε δ ↔ ∃ s : ℝ≥0, 0 < s ∧ s < δ ∧ (ε : ℝ) < BGW.Skorokhod.jumpSize f s := by
  rw [show f ∈ earlyJump ε δ ↔ firstJumpAbove (0 : ℝ≥0) (ε : ℝ) f < (δ : ℝ≥0∞) by
    simpa only [NNRat.cast_zero, earlyJump, mem_ofPred_eq] using
      (firstJumpAbove_lt_iff hf (0 : ℚ≥0) hε δ).symm]
  simp only [firstJumpAbove, iInf_lt_iff, mem_ofPred_eq, ENNReal.coe_lt_coe]
  constructor
  · rintro ⟨s, ⟨hs, hj⟩, hδ⟩
    exact ⟨s, hs, hδ, hj⟩
  · rintro ⟨s, hs, hδ, hj⟩
    exact ⟨s, ⟨hs, hj⟩, hδ⟩

/-- Shifting at a deterministic cut preserves the mass of the early-jump event. -/
theorem measure_earlyJump_shift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ)
    (r : ℝ≥0) (ε : ℚ) (δ : ℝ≥0) :
    μ ((fun ω s => ξ ω (r + s) - ξ ω r) ⁻¹' earlyJump ε δ) = μ (ξ ⁻¹' earlyJump ε δ) := by
  have hs := Xi.isXi_shift hξ r
  have heq := Xi.pathLaw_eq hs hξ
  have hm := measurableSet_earlyJump ε δ
  simpa only [Measure.map_apply (measurable_pi_iff.mpr hs.measurable) hm,
    Measure.map_apply (measurable_pi_iff.mpr hξ.measurable) hm] using
      congrArg (fun m => m (earlyJump ε δ)) heq

/-- Translating a positive jump to the beginning of a shifted path preserves its size. -/
theorem jumpSize_shift {f : DLoc} (r : ℝ≥0) {s : ℝ≥0} (hs : r < s) :
    BGW.Skorokhod.jumpSize (fun t => f.1 (r + t) - f.1 r) (s - r) =
      BGW.Skorokhod.jumpSize f.1 s := by
  let g (t : ℝ≥0) := f.1 (r + t) - f.1 r
  have hpos : 0 < s - r := tsub_pos_of_lt hs
  have hg : IsCadlag g := (DLoc.shift r f).2
  have hleft := BGW.StableTrees.leftLim_add_time_of_eq f.2 hg hpos (c := f.1 r)
    (fun t => by unfold g; ring)
  have he : r + (s - r) = s := add_tsub_cancel_of_le hs.le
  change Function.leftLim f.1 (r + (s - r)) = f.1 r + Function.leftLim g (s - r) at hleft
  rw [he] at hleft
  unfold BGW.Skorokhod.jumpSize
  change |g (s - r) - Function.leftLim g (s - r)| = _
  rw [show g (s - r) = f.1 s - f.1 r by simp only [g, he], hleft]
  ring_nf

end Lemma17Node
end PlanarMapsGrowthFragmentations
