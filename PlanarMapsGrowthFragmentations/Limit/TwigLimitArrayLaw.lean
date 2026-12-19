/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Independence.Integration
public import PlanarMapsGrowthFragmentations.Limit.TwigLimitDriverLaw
public import PlanarMapsGrowthFragmentations.Limit.TwigLimitMap
public import PlanarMapsGrowthFragmentations.Limit.TwigLimitFinite

/-!
# Laws of the independent arrays used in the coupling
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

/-- Pairing independent arrays of independent entries gives independent pairs
with the entrywise product laws. -/
theorem measurePreserving_zip {ι X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    MeasurePreserving (fun z : (ι → X) × (ι → Y) => fun u => (z.1 u, z.2 u))
      ((Measure.infinitePi fun _ : ι => P).prod (Measure.infinitePi fun _ : ι => Q))
      (Measure.infinitePi fun _ : ι => P.prod Q) := by
  let f (z : (ι → X) × (ι → Y)) (u : ι) := (z.1 u, z.2 u)
  have hf : Measurable f := Measurable.of_eval fun u =>
    ((measurable_pi_apply u).comp measurable_fst).prodMk
      ((measurable_pi_apply u).comp measurable_snd)
  let M := (Measure.infinitePi fun _ : ι => P).prod (Measure.infinitePi fun _ : ι => Q)
  refine ⟨hf, ?_⟩
  apply Measure.eq_infinitePi
  intro s t ht
  classical
  let R := Measure.infinitePi fun _ : ι => P
  let S := Measure.infinitePi fun _ : ι => Q
  let g (i : ι) (x : X) := Q (Prod.mk x ⁻¹' t i)
  have hg (i : ι) : Measurable (g i) := measurable_measure_prodMk_left (ht i)
  let H (i : ι) (x : ι → X) := g i (x i)
  have hh (i : ι) : Measurable (H i) := (hg i).comp (measurable_pi_apply i)
  have hI : iIndepFun H R := iIndepFun_infinitePi hg
  have he (x : ι → X) : Prod.mk x ⁻¹' (f ⁻¹' (s : Set ι).pi t) =
      (s : Set ι).pi (fun i => Prod.mk (x i) ⁻¹' t i) := rfl
  change M.map f ((s : Set ι).pi t) = _
  have hbox := MeasurableSet.pi s.countable_toSet fun i _ => ht i
  rw [Measure.map_apply hf hbox, Measure.prod_apply (hf hbox)]
  simp_rw [he, Measure.infinitePi_pi _ (fun i _ => measurable_prodMk_left (ht i))]
  change (∫⁻ x, ∏ i ∈ s, H i x ∂R) = _
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun s H hI hh]
  apply Finset.prod_congr rfl
  intro i _
  rw [Measure.prod_apply (ht i)]
  exact (measurePreserving_eval_infinitePi (fun _ : ι => P) i).lintegral_comp (hg i)

/-- Joint càdlàg regularity follows coordinatewise for a finite collection of real paths. -/
theorem isCadlag_pi_paths {ι : Type*} {f : ι → ℝ≥0 → ℝ} (h : ∀ i, IsCadlag (f i)) :
    IsCadlag (fun t i => f i t) := by
  refine ⟨fun t => continuousWithinAt_pi.mpr fun i => (h i).isRightContinuous t, fun t => ?_⟩
  choose v hv using fun i => (h i).tendsto_nhdsLT t
  exact ⟨v, tendsto_pi_nhds.mpr hv⟩

/-- Passing from measurable càdlàg paths to their evaluations preserves and reflects
independence. -/
theorem iIndepFun_cadlag_of_coe {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : ι → Ω → CadlagPath ℝ} (h : iIndepFun (fun i ω => (Z i ω : ℝ≥0 → ℝ)) μ) :
    iIndepFun Z μ := by
  rw [iIndepFun_iff_iIndep] at h ⊢
  convert h using 2 with i
  refine (congrArg (MeasurableSpace.comap (Z i))
    (CadlagPath.measurableSpace_eq_iSup_comap_eval (E := ℝ))).trans ?_
  change MeasurableSpace.comap (Z i)
    (⨆ t : ℝ≥0, MeasurableSpace.comap (fun f : CadlagPath ℝ => f t) inferInstance) =
    MeasurableSpace.comap (fun ω => (Z i ω : ℝ≥0 → ℝ))
      (⨆ t : ℝ≥0, MeasurableSpace.comap (fun f : ℝ≥0 → ℝ => f t) inferInstance)
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, Function.comp_def]

/-- Any driving system has an array of measurable càdlàg versions with the canonical
product law of its drivers. -/
theorem exists_cadlag_driver_array {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    {ν : Measure (CadlagPath ℝ)} [IsProbabilityMeasure ν]
    (hν : IsXi (fun f t => f t) ν) :
    ∃ Z : Ω → Ulam → CadlagPath ℝ, MeasurePreserving Z μ (Measure.infinitePi fun _ : Ulam => ν) ∧
      ∀ᵐ ω ∂μ, ∀ u, (Z ω u : ℝ≥0 → ℝ) = ξ ω u := by
  choose X hX he using fun u : Ulam =>
    Xi.exists_measurable_cadlag_version (hξ.isXi u).measurable (hξ.isXi u).cadlag
  let Z (ω : Ω) (u : Ulam) := dlocCadlagEquiv (X u ω)
  have hm (u : Ulam) : Measurable (fun ω => Z ω u) :=
    dlocCadlagEquiv.measurable.comp (hX u)
  have hZ (u : Ulam) : (fun ω => (Z ω u : ℝ≥0 → ℝ)) =ᵐ[μ] fun ω => ξ ω u := he u
  have hI : iIndepFun (fun u ω => Z ω u) μ :=
    iIndepFun_cadlag_of_coe (hξ.indep.congr fun u => (hZ u).symm)
  have hmap (u : Ulam) : μ.map (fun ω => Z ω u) = ν := by
    apply cadlagLaw_eq_of_map_coe_eq
    rw [Measure.map_map CadlagPath.measurable_coe (hm u)]
    exact (Measure.map_congr (hZ u)).trans (Xi.pathLaw_eq (hξ.isXi u) hν)
  refine ⟨Z, ⟨Measurable.of_eval hm, ?_⟩, ae_all_iff.2 hZ⟩
  simpa only [hmap] using hI.map_fun_eq_infinitePi_map hm

end Lemma17Node
end PlanarMapsGrowthFragmentations
