/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LadderJumpEstimateAux
public import PlanarMapsGrowthFragmentations.Defs.CellSystem
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Measurability of the marked jump sum
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
open BGW.Skorokhod

namespace PlanarMapsGrowthFragmentations.Xi

/-- The signed jump at time `s`, with the convention that there is no jump at zero. -/
noncomputable def signedJump (f : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ := f s - Function.leftLim f s

/-- All strictly positive times with nonzero jump. -/
def jumpTimes (f : ℝ≥0 → ℝ) : Set ℝ≥0 := {s | 0 < s ∧ signedJump f s ≠ 0}

@[simp] theorem signedJump_zero (f : ℝ≥0 → ℝ) : signedJump f 0 = 0 := by
  simp [signedJump, leftLim_eq_of_isBot isBot_zero]

/-- The Laplace identity at zero determines the total mass of the law. -/
theorem isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ) : IsProbabilityMeasure μ := by
  have h := hξ.laplace 0 0 le_rfl 0 le_rfl
  have hmass : (μ univ).toReal = 1 := by
    simpa [mgf_zero', Measure.real] using h
  have hfin : μ univ ≠ ∞ := by
    intro ht
    simp [ht] at hmass
  exact ⟨by simpa [hmass] using (ENNReal.ofReal_toReal hfin).symm⟩

/-- A coordinatewise measurable process with almost surely càdlàg paths has a
measurable càdlàg-path version. -/
theorem exists_measurable_cadlag_version {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → ℝ≥0 → ℝ} (hm : ∀ t, Measurable (fun ω => ξ ω t))
    (hc : ∀ᵐ ω ∂μ, IsCadlag (ξ ω)) :
    ∃ Z : Ω → DLoc, Measurable Z ∧ (fun ω => (Z ω).1) =ᵐ[μ] ξ := by
  classical
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hc)
  let Z (ω : Ω) : DLoc := if h : ω ∈ N then ⟨0, IsCadlag.const⟩
    else ⟨ξ ω, not_not.mp fun hb => h (hN hb)⟩
  refine ⟨Z, ?_, ?_⟩
  · apply Measurable.of_comap_le
    change MeasurableSpace.comap Z (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t)
      inferInstance) ≤ _
    rw [MeasurableSpace.comap_iSup, iSup_le_iff]
    intro t
    rw [MeasurableSpace.comap_comp]
    apply Measurable.comap_le
    have he : DLoc.eval t ∘ Z = fun ω => if ω ∈ N then 0 else ξ ω t := by
      funext ω
      by_cases hw : ω ∈ N <;> simp [Z, hw, DLoc.eval]
    rw [he]
    exact measurable_const.ite hNm (hm t)
  · have hnot : ∀ᵐ ω ∂μ, ω ∉ N := ae_iff.mpr (by simpa using hN0)
    exact hnot.mono fun ω hw => by simp [Z, hw]

/-- The counting measure on triples of jump time, left value and signed jump. -/
noncomputable def jumpMeasure (f : DLoc) : Measure (ℝ≥0 × ℝ × ℝ) :=
  Measure.sum fun s : jumpTimes f.1 =>
    Measure.dirac (s.1, Function.leftLim f.1 s.1, signedJump f.1 s.1)

/-- The marked jump measure is measurable as a function of the càdlàg path. -/
theorem measurable_jumpMeasure : Measurable jumpMeasure := by
  have hl := BGW.StableTrees.measurable_leftLim_of_cadlag DLoc.measurable_eval₂ fun f => f.2
  have hj : Measurable (fun p : DLoc × ℝ≥0 => signedJump p.1.1 p.2) :=
    DLoc.measurable_eval₂.sub hl
  apply BGW.StableTrees.measurable_sum_dirac_at_jumps
    (P := fun p => p.2 ∈ jumpTimes p.1.1)
    (F := fun p => (p.2, Function.leftLim p.1.1 p.2, signedJump p.1.1 p.2))
  · exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_eq_fun hj measurable_const).compl
  · exact measurable_snd.prodMk (hl.prodMk hj)
  · exact fun _ _ hs => ⟨hs.1, sub_ne_zero.mp hs.2⟩

/-- Integration against the marked jump measure sums the test over the jumps. -/
theorem lintegral_jumpMeasure (f : DLoc) {H : ℝ≥0 × ℝ × ℝ → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ p, H p ∂jumpMeasure f =
      ∑' s : jumpTimes f.1, H (s.1, Function.leftLim f.1 s.1, signedJump f.1 s.1) := by
  rw [jumpMeasure, lintegral_sum_measure]
  exact tsum_congr fun _ => lintegral_dirac' _ hH

/-- The marked jump sum of any driving process admits a measurable version. -/
theorem aemeasurable_jumpSum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ) {H : ℝ≥0 × ℝ × ℝ → ℝ≥0∞}
    (hH : Measurable H) :
    AEMeasurable (fun ω =>
      ∑' s : jumpTimes (ξ ω), H (s.1, Function.leftLim (ξ ω) s.1, signedJump (ξ ω) s.1)) μ := by
  obtain ⟨Z, hZ, heq⟩ := exists_measurable_cadlag_version hξ.measurable hξ.cadlag
  apply ((Measure.measurable_lintegral hH).comp (measurable_jumpMeasure.comp hZ)).aemeasurable.congr
  filter_upwards [heq] with ω hw
  change (Z ω).1 = ξ ω at hw
  change (∫⁻ p, H p ∂jumpMeasure (Z ω)) = _
  rw [lintegral_jumpMeasure _ hH]
  exact congrArg (fun f : ℝ≥0 → ℝ =>
    ∑' s : jumpTimes f, H (s.1, Function.leftLim f s.1, signedJump f s.1)) hw

end PlanarMapsGrowthFragmentations.Xi
