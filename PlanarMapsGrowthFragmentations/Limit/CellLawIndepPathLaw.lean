/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.CellLawIndepCore

/-!
# Common càdlàg-path laws for driving-path functionals

Càdlàg versions of the drivers have the same projective path law. Supremum powers and lifetime
powers are globally measurable on `DLoc`, so their expectations do not depend on the Ulam word.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.CellLaw.Independence

open BGW.Skorokhod CellLaw.Driving CellLaw.Measurable LampertiPath

private theorem finiteDimensionalLaw_dloc {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    {ξ : Ω → ℝ≥0 → ℝ} {ξ' : Ω' → ℝ≥0 → ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] (hξ : IsXi ξ μ) (hξ' : IsXi ξ' μ')
    {Z : Ω → DLoc} {Z' : Ω' → DLoc} {e : ∀ᵐ ω ∂μ, ∀ t, (Z ω).1 t = ξ ω t}
    {e' : ∀ᵐ ω ∂μ', ∀ t, (Z' ω).1 t = ξ' ω t} (s : Finset ℝ≥0) :
    μ.map (fun ω (q : s) => (Z ω).1 q) = μ'.map (fun ω' (q : s) => (Z' ω').1 q) := by
  calc
    _ = μ.map (fun ω (q : s) => ξ ω q) := Measure.map_congr (e.mono fun ω h => by
      funext q
      exact h q)
    _ = μ'.map (fun ω' (q : s) => ξ' ω' q) := Xi.finiteDimensionalLaw_eq hξ hξ' s
    _ = _ := Measure.map_congr (e'.mono fun ω h => by
      funext q
      exact (h q).symm)

/-- Càdlàg versions of two `IsXi` drivers have the same `DLoc` law. -/
theorem dlocLaw_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} {ξ : Ω → ℝ≥0 → ℝ} {ξ' : Ω' → ℝ≥0 → ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] (hξ : IsXi ξ μ) (hξ' : IsXi ξ' μ')
    {Z : Ω → DLoc} {Z' : Ω' → DLoc} (hZ : Measurable Z) (hZ' : Measurable Z')
    (e : ∀ᵐ ω ∂μ, ∀ t, (Z ω).1 t = ξ ω t)
    (e' : ∀ᵐ ω' ∂μ', ∀ t, (Z' ω').1 t = ξ' ω' t) : μ.map Z = μ'.map Z' := by
  let ev : DLoc → (ℝ≥0 → ℝ) := fun z t => z.1 t
  have hev : Measurable ev := Measurable.of_eval fun t => DLoc.measurable_eval t
  let P (s : Finset ℝ≥0) := μ.map (fun ω (q : s) => (Z ω).1 q)
  have hP (s : Finset ℝ≥0) : IsProbabilityMeasure (P s) := by
    dsimp only [P]
    infer_instance
  have hp : IsProjectiveLimit ((μ.map Z).map ev) P := by
    intro s
    rw [Measure.map_map (Finset.measurable_restrict s) hev,
      Measure.map_map ((Finset.measurable_restrict s).comp hev) hZ]
    rfl
  have hp' : IsProjectiveLimit ((μ'.map Z').map ev) P := by
    intro s
    rw [Measure.map_map (Finset.measurable_restrict s) hev,
      Measure.map_map ((Finset.measurable_restrict s).comp hev) hZ']
    exact (finiteDimensionalLaw_dloc hξ hξ' (e := e) (e' := e') s).symm
  have hmaps : (μ.map Z).map ev = (μ'.map Z').map ev := hp.unique hp'
  have hcomap : MeasurableSpace.comap ev (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)) =
      (inferInstance : MeasurableSpace DLoc) := by
    change MeasurableSpace.comap ev inferInstance =
      ⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
      ev, Function.comp_def]
    apply iSup_congr
    intro t
    change MeasurableSpace.comap (DLoc.eval t) Real.measurableSpace =
      MeasurableSpace.comap (DLoc.eval t) inferInstance
    rfl
  apply Measure.ext
  intro A hA
  have hA' : MeasurableSet[MeasurableSpace.comap ev
      (inferInstance : MeasurableSpace (ℝ≥0 → ℝ))] A := by
    rw [hcomap]
    exact hA
  obtain ⟨B, hB, rfl⟩ := hA'
  rw [← Measure.map_apply hev hB, ← Measure.map_apply hev hB]
  exact congrArg (fun ν : Measure (ℝ≥0 → ℝ) => ν B) hmaps

private theorem le_iSup_nnrat_ennreal {f : ℝ≥0 → ℝ≥0∞}
    (hf : IsRightContinuous f) (t : ℝ≥0) : f t ≤ ⨆ q : ℚ≥0, f (q : ℝ≥0) := by
  refine le_of_not_gt fun ht => ?_
  let R : ℝ≥0∞ := ⨆ q : ℚ≥0, f (q : ℝ≥0)
  change R < f t at ht
  rcases mem_nhdsWithin.mp (hf t (Ioi_mem_nhds ht)) with ⟨U, hUopen, htU, hU⟩
  rcases Metric.isOpen_iff.mp hUopen t htU with ⟨ε, hε, hball⟩
  obtain ⟨q, htq, hqε⟩ := exists_rat_btwn (show (t : ℝ) < t + ε / 2 by linarith)
  have hq0 : 0 ≤ q := by exact_mod_cast (t.2.trans htq.le)
  let q' : ℚ≥0 := ⟨q, hq0⟩
  have hqt : t < (q' : ℝ≥0) := by exact_mod_cast htq
  have hballq : (q' : ℝ≥0) ∈ Metric.ball t ε := by
    rw [Metric.mem_ball]
    change |(q : ℝ) - (t : ℝ)| < ε
    rw [abs_of_pos (sub_pos.mpr htq)]
    linarith
  have hmem := hU ⟨hball hballq, hqt⟩
  exact (not_le_of_gt hmem) (le_iSup (fun q : ℚ≥0 => f (q : ℝ≥0)) q')

/-- The rational-time running supremum of a Lamperti power is measurable on `DLoc`. -/
theorem measurable_iSup_lamperti_dloc (γ q : ℝ) (hq : 0 < q) :
    Measurable fun z : DLoc => ⨆ r : ℚ≥0, ENNReal.ofReal (lamperti γ z.1 (r : ℝ≥0) ^ q) := by
  let _ : Countable ℚ≥0 := NNRat.coe_injective.countable
  have hcont : Continuous (fun x : ℝ => x ^ q) :=
    continuous_id.rpow continuous_const fun _ => Or.inr hq
  have hcell : Measurable fun p : DLoc × ℝ≥0 => lamperti γ p.1.1 p.2 :=
    CellMeasurable.measurable_lamperti (fun z => z.2) (fun t => DLoc.measurable_eval t) γ
  apply Measurable.iSup
  intro r
  exact Measurable.ennreal_ofReal (hcont.measurable.comp
    (hcell.comp (measurable_id.prodMk measurable_const)))

/-- For a decaying càdlàg driver, the rational-time and full Lamperti suprema agree. -/
theorem iSup_lamperti_rat_eq {γ q : ℝ} {y : ℝ≥0 → ℝ} (hy : IsCadlag y)
    (hdecay : Tendsto y atTop atBot) (hq : 0 < q) :
    (⨆ r : ℚ≥0, ENNReal.ofReal (lamperti γ y (r : ℝ≥0) ^ q)) =
      ⨆ t, ENNReal.ofReal (lamperti γ y t ^ q) := by
  have hcont : Continuous (fun x : ℝ => x ^ q) :=
    continuous_id.rpow continuous_const fun _ => Or.inr hq
  have hright : IsRightContinuous (fun t => ENNReal.ofReal (lamperti γ y t ^ q)) :=
    (isCadlag_lamperti hy hdecay).1.continuous_comp hcont |>.continuous_comp
      ENNReal.continuous_ofReal
  apply le_antisymm
  · exact iSup_le fun r => le_iSup (fun t => ENNReal.ofReal (lamperti γ y t ^ q)) (r : ℝ≥0)
  · exact iSup_le fun t => le_iSup_nnrat_ennreal hright t

/-- The fifth power of the finite part of the Lamperti lifetime is measurable on `DLoc`. -/
theorem measurable_lifetime_five_dloc (γ : ℝ) :
    Measurable fun z : DLoc => ENNReal.ofReal (((lifetime γ z.1).toNNReal : ℝ) ^ 5) := by
  have hlife : Measurable fun z : DLoc => lifetime γ z.1 :=
    CellMeasurable.measurable_lifetime (fun z => z.2) (fun t => DLoc.measurable_eval t) γ
  have hreal : Measurable fun z : DLoc => ((lifetime γ z.1).toNNReal : ℝ) :=
    NNReal.continuous_coe.measurable.comp (ENNReal.measurable_toNNReal.comp hlife)
  exact Measurable.ennreal_ofReal (hreal.pow_const 5)

end PlanarMapsGrowthFragmentations.CellLaw.Independence
