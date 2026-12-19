/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TimeChange.AbsorbedConvergenceAux
public import PlanarMapsGrowthFragmentations.Limit.LampertiPath

/-!
# Joint measurability for driving paths and Lamperti transforms

Every driving path is càdlàg and every fixed-time coordinate is measurable. These hypotheses give
joint measurability of the path, its left limits, and all the components of the Lamperti transform.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.CellMeasurable

open BGW.Probability.TimeChange BGW.Skorokhod

variable {Ω : Type*} [MeasurableSpace Ω] {Z : Ω → ℝ≥0 → ℝ}

private noncomputable def cadlagPath (Z : Ω → ℝ≥0 → ℝ) (hZ : ∀ ω, IsCadlag (Z ω)) :
    Ω → DLoc := fun ω => ⟨Z ω, hZ ω⟩

private theorem measurable_cadlagPath (hZ : ∀ ω, IsCadlag (Z ω))
    (hmeas : ∀ u, Measurable (fun ω => Z ω u)) : Measurable (cadlagPath Z hZ) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (cadlagPath Z hZ)
    (⨆ u : ℝ≥0, MeasurableSpace.comap (DLoc.eval u) inferInstance) ≤ _
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp,
    Function.comp_def]
  intro u
  exact (hmeas u).comap_le

/-- Coordinate measurability and càdlàg paths give joint measurability of evaluation. -/
theorem measurable_eval (hZ : ∀ ω, IsCadlag (Z ω))
    (hmeas : ∀ u, Measurable (fun ω => Z ω u)) : Measurable (fun p : Ω × ℝ≥0 => Z p.1 p.2) := by
  have hpath := measurable_cadlagPath hZ hmeas
  have hc : Measurable (fun p : Ω × ℝ≥0 => (cadlagPath Z hZ p.1, p.2)) :=
    (hpath.comp measurable_fst).prodMk measurable_snd
  simpa only [cadlagPath, Function.comp_def] using DLoc.measurable_eval₂.comp hc

/-- Left limits of a jointly measurable càdlàg family are jointly measurable. -/
theorem measurable_leftLim (hZ : ∀ ω, IsCadlag (Z ω))
    (hmeas : ∀ u, Measurable (fun ω => Z ω u)) :
    Measurable (fun p : Ω × ℝ≥0 => Function.leftLim (Z p.1) p.2) := by
  have hF := measurable_eval hZ hmeas
  apply measurable_of_tendsto_metrizable (f := fun n : ℕ => fun p : Ω × ℝ≥0 =>
    Z p.1 (p.2 - 1 / (n + 1 : ℝ≥0)))
    (fun n => hF.comp (measurable_fst.prodMk (measurable_snd.sub measurable_const)))
  apply tendsto_pi_nhds.mpr
  rintro ⟨f, t⟩
  by_cases ht : t = 0
  · subst t
    simpa only [zero_tsub, leftLim_eq_of_isBot isBot_zero] using
      (tendsto_const_nhds (x := Z f 0) (f := atTop (α := ℕ)))
  · have htpos : 0 < t := pos_iff_ne_zero.mpr ht
    apply ((hZ f).tendsto_nhdsLT_leftLim t).comp
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun n => tsub_lt_self htpos (by positivity)⟩
    simpa only [tsub_zero] using (tendsto_const_nhds (x := t)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))

/-- The lifetime is measurable. -/
theorem measurable_lifetime (hZ : ∀ ω, IsCadlag (Z ω))
    (hmeas : ∀ u, Measurable (fun ω => Z ω u)) (γ : ℝ) :
    Measurable (fun ω => lifetime γ (Z ω)) := by
  simpa only [LampertiPath.lifetime_eq_exponentialClockLifetime (hZ _)] using
    measurable_exponentialClockLifetime (measurable_eval hZ hmeas)
      (fun ω => exponentialClockLocallyIntegrable_of_isCadlag (hZ ω))

/-- The clock is jointly measurable. -/
theorem measurable_clock (hZ : ∀ ω, IsCadlag (Z ω))
    (hmeas : ∀ u, Measurable (fun ω => Z ω u)) (γ : ℝ) :
    Measurable (fun p : Ω × ℝ≥0 => clock γ (Z p.1) p.2) := by
  simpa only [LampertiPath.clock_eq_exponentialClock (hZ _)] using
    (measurable_exponentialClock (measurable_eval hZ hmeas)).ennreal_ofReal

/-- The inverse clock is jointly measurable. -/
theorem measurable_inverseClock (hZ : ∀ ω, IsCadlag (Z ω))
    (hmeas : ∀ u, Measurable (fun ω => Z ω u)) (γ : ℝ) :
    Measurable (fun p : Ω × ℝ≥0 => LampertiPath.inverseClock γ (Z p.1) p.2) := by
  have hF := measurable_eval hZ hmeas
  have hI : Measurable (fun p : Ω × ℝ => exponentialClockInverse γ (Z p.1) p.2) :=
    measurable_exponentialClockInverse hF
      (fun ω => exponentialClockLocallyIntegrable_of_isCadlag (hZ ω))
  have hc : Measurable (fun p : Ω × ℝ≥0 => (p.1, (p.2 : ℝ))) :=
    measurable_fst.prodMk (NNReal.continuous_coe.measurable.comp measurable_snd)
  simpa only [LampertiPath.inverseClock_eq_toNNReal (hZ _), Function.comp_def] using
    (ENNReal.measurable_toNNReal.comp hI).comp hc

/-- The Lamperti transform is jointly measurable. -/
theorem measurable_lamperti (hZ : ∀ ω, IsCadlag (Z ω))
    (hmeas : ∀ u, Measurable (fun ω => Z ω u)) (γ : ℝ) :
    Measurable (fun p : Ω × ℝ≥0 => lamperti γ (Z p.1) p.2) := by
  have hF := measurable_eval hZ hmeas
  have hA : Measurable (fun p : Ω × ℝ => absorbedExponentialTimeChange γ (Z p.1) p.2) :=
    measurable_absorbedExponentialTimeChange hF
      (fun ω => exponentialClockLocallyIntegrable_of_isCadlag (hZ ω))
  have hc : Measurable (fun p : Ω × ℝ≥0 => (p.1, (p.2 : ℝ))) :=
    measurable_fst.prodMk (NNReal.continuous_coe.measurable.comp measurable_snd)
  simpa only [LampertiPath.lamperti_eq_absorbed (hZ _), Function.comp_def] using hA.comp hc

end PlanarMapsGrowthFragmentations.CellMeasurable
