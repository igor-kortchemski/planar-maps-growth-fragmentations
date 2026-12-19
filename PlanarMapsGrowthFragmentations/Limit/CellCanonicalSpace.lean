/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.CellLawIndepPathLaw
public import PlanarMapsGrowthFragmentations.Proofs.ExistsCellSystem
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Canonical path coordinates for a cell system

A driving family samples the product of the common càdlàg path law. A Borel conull subset of
the one-coordinate law provides versions that are regular on the entire product space.
-/

@[expose] public section

open BGW.Skorokhod Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.CellCanonical

open CellLaw.Measurable LampertiPath

/-- The probability space of a single càdlàg coordinate at each Ulam word. -/
abbrev PathFamily := Ulam → DLoc

/-- The common path law repeated independently over the Ulam tree. -/
noncomputable def productLaw (ν : Measure DLoc) : Measure PathFamily :=
  Measure.infinitePi (fun _ : Ulam => ν)

instance {ν : Measure DLoc} [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (productLaw ν) := by
  unfold productLaw
  infer_instance

private theorem indepFun_dloc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → PathFamily} (h : iIndepFun (fun u ω t => (Z ω u).1 t) μ) :
    iIndepFun (fun u ω => Z ω u) μ := by
  rw [iIndepFun_iff_iIndep] at h ⊢
  convert h using 2
  rename_i u
  change MeasurableSpace.comap (fun ω => Z ω u)
      (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance) =
    MeasurableSpace.comap (fun ω t => (Z ω u).1 t) (MeasurableSpace.pi)
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rfl

/-- The original driving family has a measurable realization of the canonical product law. -/
theorem exists_product_realization {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    {ν : Measure DLoc} [IsProbabilityMeasure ν] (hν : IsXi (fun p t => p.1 t) ν) :
    ∃ Z : Ω → PathFamily, MeasurePreserving Z μ (productLaw ν) ∧
      ∀ᵐ ω ∂μ, ∀ u, (Z ω u).1 = ξ ω u := by
  choose Z hZm hZe using fun u : Ulam =>
    Xi.exists_measurable_cadlag_version (hξ.isXi u).measurable (hξ.isXi u).cadlag
  have hind : iIndepFun (fun u ω => Z u ω) μ :=
    indepFun_dloc (Z := fun ω u => Z u ω) (hξ.indep.congr fun u => (hZe u).symm)
  refine ⟨fun ω u => Z u ω, ⟨measurable_pi_iff.mpr hZm, ?_⟩, ae_all_iff.mpr hZe⟩
  rw [hind.map_fun_eq_infinitePi_map hZm]
  congr 1
  funext u
  have h := CellLaw.Independence.dlocLaw_eq (hξ.isXi u) hν (hZm u) measurable_id
    ((hZe u).mono fun _ hz t => congrFun hz t) (ae_of_all _ fun _ _ => rfl)
  simpa only [Measure.map_id] using h

/-- A measurable representative of a single coordinate, regular at every input path. -/
structure RegularPath (γ : ℝ) (ν : Measure DLoc) where
  path : DLoc → DLoc
  measurable_path : Measurable path
  regular : ∀ z, RegularCellDrivers γ (fun _ => (path z).1)
  ae_eq : path =ᵐ[ν] id

private theorem ae_regular_path {ν : Measure DLoc} [IsProbabilityMeasure ν]
    (hν : IsXi (fun p t => p.1 t) ν) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᵐ z ∂ν, RegularCellDrivers γ (fun _ => z.1) := by
  filter_upwards [hν.zero, Xi.ae_tendsto_atBot hν, CellMoments.ae_lifetime_lt_top hν hγ,
    Xi.ae_drop_nonneg_and_lt_one hν, Xi.ae_jumps_dense hν, Xi.ae_daughterMass_injective hν]
    with z hz hdecay hlife hdrop hdense hties
  have hmem {t : ℝ≥0} (ht : 0 < drop z.1 t) : t ∈ Xi.jumpTimes z.1 := by
    refine ⟨pos_of_ne_zero (by rintro rfl; simp [drop, leftLim_eq_of_isBot isBot_zero] at ht),
      ?_⟩
    rw [Xi.signedJump, sub_ne_zero]
    intro heq
    rw [drop, heq, sub_self] at ht
    exact (lt_irrefl 0 ht).elim
  have hmass (t : ℝ≥0) :
      Xi.daughterMass z.1 t = Real.exp (leftLim z.1 t) - Real.exp (z.1 t) := by
    simp only [Xi.daughterMass, Xi.signedJump]
    rw [Real.exp_sub, mul_sub, mul_one, mul_div_cancel₀ _ (Real.exp_ne_zero _)]
  refine ⟨fun _ => z.2, fun _ => hz, fun _ => hdecay, fun _ => hlife.ne,
    fun _ t => (hdrop t).1, fun _ => ?_, fun _ s hs t ht heq => ?_⟩
  · apply infinite_of_forall_exists_gt
    intro a
    obtain ⟨t, ht, hne⟩ := hdense a (a + 1) (lt_add_one a)
    refine ⟨t, lt_of_le_of_ne (hdrop t).1 ?_, ht.1⟩
    intro hzero
    apply hne
    exact sub_eq_zero.mpr (sub_eq_zero.mp hzero.symm).symm
  · exact congrArg Subtype.val
      (hties (a₁ := ⟨s, hmem hs⟩) (a₂ := ⟨t, hmem ht⟩) (by
        change Xi.daughterMass z.1 s = Xi.daughterMass z.1 t
        rwa [hmass, hmass]))

/-- There is a common Borel conull set of regular paths for the one-coordinate law. -/
theorem exists_regularPath {ν : Measure DLoc} [IsProbabilityMeasure ν]
    (hν : IsXi (fun p t => p.1 t) ν) {γ : ℝ} (hγ : 0 < γ) :
    Nonempty (RegularPath γ ν) := by
  classical
  have hae := ae_regular_path hν hγ
  obtain ⟨z₀, hz₀⟩ := hae.exists
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hae)
  have hout : ∀ᵐ z ∂ν, z ∉ N := ae_iff.mpr (by simpa using hN0)
  refine ⟨⟨fun z => if z ∈ N then z₀ else z, measurable_const.ite hNm measurable_id,
    ?_, hout.mono fun z hz => ite_eq_right hz⟩⟩
  intro z
  by_cases hz : z ∈ N
  · simpa only [ite_eq_left hz] using hz₀
  · rw [ite_eq_right hz]
    exact not_not.mp fun hb => hz (hN hb)

/-- Read each coordinate using the same regular version of its one-path law. -/
def drivers {γ : ℝ} {ν : Measure DLoc} (R : RegularPath γ ν)
    (z : PathFamily) (u : Ulam) : ℝ≥0 → ℝ := (R.path (z u)).1

theorem regular_drivers {γ : ℝ} {ν : Measure DLoc} (R : RegularPath γ ν) (z : PathFamily) :
    RegularCellDrivers γ (drivers R z) :=
  ⟨fun u => (R.regular (z u)).cadlag u, fun u => (R.regular (z u)).zero u,
    fun u => (R.regular (z u)).decay u, fun u => (R.regular (z u)).lifetime u,
    fun u => (R.regular (z u)).nonneg u, fun u => (R.regular (z u)).infinite u,
    fun u => (R.regular (z u)).ties u⟩

theorem measurable_drivers {γ : ℝ} {ν : Measure DLoc} (R : RegularPath γ ν)
    (u : Ulam) (t : ℝ≥0) : Measurable fun z => drivers R z u t :=
  (DLoc.measurable_eval t).comp (R.measurable_path.comp (measurable_pi_apply u))

/-- The regular coordinates preserve the original driving family almost surely. -/
theorem ae_drivers_realization {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : Measure DLoc} [IsProbabilityMeasure ν] {γ : ℝ} (R : RegularPath γ ν)
    {Z : Ω → PathFamily} (hZ : MeasurePreserving Z μ (productLaw ν))
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} (h : ∀ᵐ ω ∂μ, ∀ u, (Z ω u).1 = ξ ω u) :
    (fun ω => drivers R (Z ω)) =ᵐ[μ] ξ := by
  have hcoord (u : Ulam) : ∀ᵐ ω ∂μ, R.path (Z ω u) = Z ω u := by
    have hu := (measurePreserving_eval_infinitePi (fun _ : Ulam => ν) u).comp hZ
    exact hu.quasiMeasurePreserving.ae R.ae_eq
  filter_upwards [h, ae_all_iff.mpr hcoord] with ω hω hR
  funext u
  rw [drivers, hR u, hω u]

end PlanarMapsGrowthFragmentations.CellCanonical
