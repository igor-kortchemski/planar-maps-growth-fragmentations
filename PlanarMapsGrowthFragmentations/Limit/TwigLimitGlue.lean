/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.TwigLimitCoupling
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Attaching the driving path to a coupled unit career
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

/-- The evaluation law determines a law on the càdlàg space. -/
theorem cadlagLaw_eq_of_map_coe_eq {μ ν : Measure (CadlagPath ℝ)}
    (h : μ.map (fun f : CadlagPath ℝ => (f : ℝ≥0 → ℝ)) =
      ν.map (fun f : CadlagPath ℝ => (f : ℝ≥0 → ℝ))) :
    μ = ν := by
  let c (f : CadlagPath ℝ) := (f : ℝ≥0 → ℝ)
  have hc : Measurable c := CadlagPath.measurable_coe
  have he : (inferInstance : MeasurableSpace (CadlagPath ℝ)) =
      MeasurableSpace.comap c inferInstance := by
    rw [CadlagPath.measurableSpace_eq_iSup_comap_eval]
    change _ = MeasurableSpace.comap c
      (⨆ t : ℝ≥0, MeasurableSpace.comap (fun f : ℝ≥0 → ℝ => f t) inferInstance)
    rw [MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp, Function.comp_def, c]
  ext s hs
  have hs' : @MeasurableSet _ (MeasurableSpace.comap c inferInstance) s := he ▸ hs
  obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs'
  rw [← Measure.map_apply hc ht, ← Measure.map_apply hc ht]
  exact congrArg (fun m => m t) h

/-- Two observations with the same law can be made equal on a probability space
whose marginals retain both original laws. -/
theorem exists_measurePreserving_glue {Ω Ω' X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [Nonempty Ω'] [StandardBorelSpace Ω']
    [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {f : Ω → X} {g : Ω' → X} (hf : Measurable f) (hg : Measurable g)
    (he : μ.map f = ν.map g) :
    ∃ P : Measure (Ω × Ω'), IsProbabilityMeasure P ∧ MeasurePreserving Prod.fst P μ ∧
      MeasurePreserving Prod.snd P ν ∧
      ∀ᵐ z ∂P, f z.1 = g z.2 := by
  let κ := condDistrib (id : Ω' → Ω') g ν
  let K := κ.comap f hf
  let P := μ ⊗ₘ K
  let F (z : Ω × Ω') := (f z.1, z.2)
  have hF : Measurable F := (hf.comp measurable_fst).prodMk measurable_snd
  have hmap : P.map F = ν.map (fun z => (g z, z)) := by
    change P.map F = ν.map (fun z => (g z, id z))
    rw [← compProd_map_condDistrib hg.aemeasurable (aemeasurable_id (μ := ν)), ← he]
    ext s hs
    rw [Measure.map_apply hF hs, Measure.compProd_apply (hF hs), Measure.compProd_apply hs,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
    simp only [K, Kernel.comap_apply, F, preimage_preimage]
    rfl
  have hfst : MeasurePreserving Prod.fst P μ := ⟨measurable_fst, Measure.fst_compProd μ K⟩
  have hP : IsProbabilityMeasure P := ⟨by simp [P]⟩
  have hsnd : MeasurePreserving Prod.snd P ν := by
    refine ⟨measurable_snd, ?_⟩
    change P.map (Prod.snd ∘ F) = ν
    calc
      _ = (P.map F).map Prod.snd := (Measure.map_map measurable_snd hF).symm
      _ = _ := congrArg (Measure.map Prod.snd) hmap
      _ = ν := (Measure.map_map measurable_snd (hg.prodMk measurable_id)).trans Measure.map_id
  have hgraph : MeasurableSet {z : X × Ω' | z.1 = g z.2} :=
    measurableSet_eq_fun measurable_fst (hg.comp measurable_snd)
  refine ⟨P, hP, hfst, hsnd, ?_⟩
  change ∀ᵐ z ∂P, (F z).1 = g (F z).2
  apply (ae_map_iff hF.aemeasurable hgraph).mp
  rw [hmap]
  exact (ae_map_iff (hg.prodMk measurable_id).aemeasurable hgraph).mpr
    (ae_of_all _ fun _ => rfl)

/-- The input representation can retain a limiting input on a standard Borel space. -/
theorem exists_input_driver_coupling {C Ω : Type*} [MeasurableSpace C] [Nonempty C]
    [StandardBorelSpace C] [MeasurableSpace Ω] [Nonempty Ω] [StandardBorelSpace Ω]
    {μ : ℕ → Measure C} [∀ n, IsProbabilityMeasure (μ n)]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {Y : ℕ → C → ℝ≥0 → ℝ}
    {Z : Ω → ℝ≥0 → ℝ} (h : TendstoInLaw atTop μ Y ν Z) :
    ∃ P : Measure (unitInterval × Ω), IsProbabilityMeasure P ∧
      MeasurePreserving Prod.snd P ν ∧
      ∃ W : ℕ → (unitInterval × Ω) → C,
        (∀ n, MeasurePreserving (W n) P (μ n)) ∧
          ∀ᵐ ω ∂P, J1Tendsto (fun n => Y n (W n ω)) (Z ω.2) := by
  obtain ⟨W, V, hW, hV, hVl, hconv⟩ := exists_input_representation h
  have hY : AEPath ν Z := h.aePath_limit
  let g (ω : Ω) := CadlagPath.ofFun (Z ω)
  have hg : AEMeasurable g ν := hY.aemeasurable_ofFun
  let G := hg.mk g
  have hG : Measurable G := hg.measurable_mk
  have hGe : (fun ω => (G ω : ℝ≥0 → ℝ)) =ᵐ[ν] Z := by
    filter_upwards [hg.ae_eq_mk, hY.ofFun_ae_eq] with ω hh hY
    exact (congrArg (fun z : CadlagPath ℝ => (z : ℝ≥0 → ℝ)) hh.symm).trans hY
  have hmap : (volume : Measure unitInterval).map V = ν.map G := by
    apply cadlagLaw_eq_of_map_coe_eq
    rw [Measure.map_map CadlagPath.measurable_coe hV, Measure.map_map CadlagPath.measurable_coe hG]
    exact hVl.trans (Measure.map_congr hGe).symm
  obtain ⟨P, hP, hf, hs, he⟩ := exists_measurePreserving_glue hV hG hmap
  refine ⟨P, hP, hs, (fun n => W n ∘ Prod.fst), fun n => (hW n).comp hf, ?_⟩
  filter_upwards [hf.quasiMeasurePreserving.ae hconv, hs.quasiMeasurePreserving.ae hGe, he]
    with ω hJ hg he
  rw [he, hg] at hJ
  exact hJ

end Lemma17Node
end PlanarMapsGrowthFragmentations
