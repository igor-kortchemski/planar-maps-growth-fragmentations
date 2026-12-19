/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import PlanarMapsGrowthFragmentations.Limit.JumpsSmallTime

/-!
# Absence of jumps at deterministic times
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal
open BGW.Probability.Levy

namespace PlanarMapsGrowthFragmentations.Xi

/-- At each deterministic time, the driving process has almost surely zero signed jump. -/
theorem ae_signedJump_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ) (t : ℝ≥0) :
    ∀ᵐ ω ∂μ, signedJump (ξ ω) t = 0 := by
  let := isProbabilityMeasure hξ
  rcases eq_or_lt_of_le (zero_le (a := t)) with ht | ht
  · subst t
    simp
  let d (n : ℕ) : ℝ≥0 := (n + 1 : ℝ≥0)⁻¹
  let s (n : ℕ) : ℝ≥0 := t - d n
  let X (n : ℕ) (ω : Ω) : ℝ := ξ ω t - ξ ω (s n)
  let Y (n : ℕ) (ω : Ω) : ℝ := ξ ω (t - s n)
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa [d, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
  have hslt (n : ℕ) : s n < t := tsub_lt_self ht (by dsimp [d]; positivity)
  have hs : Tendsto s atTop (𝓝 t) := by
    simpa [s] using (tendsto_const_nhds (x := t)).sub hd
  have hsleft : Tendsto s atTop (𝓝[<] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs, Eventually.of_forall hslt⟩
  have hsmall : Tendsto (fun n => t - s n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := t)).sub hs
  have hmX (n : ℕ) : Measurable (X n) := (hξ.measurable t).sub (hξ.measurable (s n))
  have hmY (n : ℕ) : Measurable (Y n) := hξ.measurable (t - s n)
  have Xlim : TendstoInMeasure μ X atTop (fun ω => signedJump (ξ ω) t) := by
    apply tendstoInMeasure_of_tendsto_ae
      (fun n => (hmX n).aestronglyMeasurable)
    filter_upwards [hξ.cadlag] with ω hw
    exact tendsto_const_nhds.sub ((hw.tendsto_nhdsLT_leftLim t).comp hsleft)
  have Ylim : TendstoInMeasure μ Y atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_ae
      (fun n => (hmY n).aestronglyMeasurable)
    filter_upwards [hξ.cadlag, hξ.zero] with ω hw h0
    have hc := continuousWithinAt_Ioi_iff_Ici.mp (hw.isRightContinuous 0)
    have hcont : ContinuousAt (ξ ω) 0 := by
      have hI : Ici (0 : ℝ≥0) = univ := eq_univ_of_forall fun x => (show (0 : ℝ≥0) ≤ x from zero_le)
      rw [hI, continuousWithinAt_univ] at hc
      exact hc
    simpa only [Y, Function.comp_def, h0] using hcont.tendsto.comp hsmall
  obtain ⟨ν, _, hν⟩ := exists_levy_convolution_semigroup triple valid_triple
  have hmap (n : ℕ) : μ.map (X n) = μ.map (Y n) := by
    have hY : (fun ω => ξ ω (t - s n) - ξ ω 0) =ᵐ[μ] Y n :=
      hξ.zero.mono fun ω hω => by simp [Y, hω]
    rw [show μ.map (X n) = (ν (t - s n) : Measure ℝ) from
        map_increment_eq_semigroup hξ hν (hslt n).le,
      ← Measure.map_congr hY]
    simpa only [tsub_zero] using
      (map_increment_eq_semigroup hξ hν (zero_le (a := t - s n))).symm
  have Xzero : TendstoInMeasure μ X atTop (fun _ => 0) := by
    intro ε hε
    refine (Ylim ε hε).congr' (Eventually.of_forall fun n => ?_)
    have hm : MeasurableSet {x : ℝ | ε ≤ edist x 0} :=
      measurableSet_le measurable_const (measurable_id.edist measurable_const)
    change μ (Y n ⁻¹' {x : ℝ | ε ≤ edist x 0}) = μ (X n ⁻¹' {x : ℝ | ε ≤ edist x 0})
    simpa only [Measure.map_apply (hmX n) hm, Measure.map_apply (hmY n) hm] using
      (congrArg (fun m : Measure ℝ => m {x : ℝ | ε ≤ edist x 0}) (hmap n)).symm
  exact tendstoInMeasure_ae_unique Xlim Xzero

end PlanarMapsGrowthFragmentations.Xi
