/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.ExistsCellSystem
public import PlanarMapsGrowthFragmentations.Limit.CellLawDriving
public import PlanarMapsGrowthFragmentations.Limit.TwigLimitGlue

/-!
# Canonical laws of Lévy drivers and regular single-row versions
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open BGW.Skorokhod

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

open CellLaw.Measurable CellMoments

/-- Independent increments and the Lévy law transfer along a probability-preserving map. -/
theorem isXi_comp_measurePreserving {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {f : Ω → Ω'} (hf : MeasurePreserving f μ ν) {ξ : Ω' → ℝ≥0 → ℝ} (hξ : IsXi ξ ν) :
    IsXi (ξ ∘ f) μ := by
  refine ⟨fun t => (hξ.measurable t).comp hf.measurable, hf.quasiMeasurePreserving.ae hξ.cadlag,
    hf.quasiMeasurePreserving.ae hξ.zero, ?_, ?_⟩
  · intro n t ht
    let F (i : Fin n) (ω : Ω') := ξ ω (t i.succ) - ξ ω (t i.castSucc)
    have hF (i : Fin n) : Measurable (F i) :=
      (hξ.measurable _).sub (hξ.measurable _)
    apply (iIndepFun_iff_map_fun_eq_pi_map
      (fun i => ((hF i).comp hf.measurable).aemeasurable)).2
    have hh := (hξ.indep n t ht).map_fun_eq_pi_map (fun i => (hF i).aemeasurable)
    change μ.map ((fun ω i => F i ω) ∘ f) = _
    rw [← Measure.map_map (measurable_pi_iff.mpr hF) hf.measurable, hf.map_eq, hh]
    congr 1
    funext i
    exact (Measure.map_map (hF i) hf.measurable).symm.trans (congrArg (Measure.map (F i)) hf.map_eq)
      |>.symm
  · intro s t hst q hq
    have he : Measurable (fun ω => Real.exp (q * (ξ ω t - ξ ω s))) :=
      Real.measurable_exp.comp (measurable_const.mul
        ((hξ.measurable t).sub (hξ.measurable s)))
    rw [← hξ.laplace s t hst q hq]
    exact (integral_map_of_stronglyMeasurable hf.measurable he.stronglyMeasurable).symm.trans
      (by rw [hf.map_eq]; rfl)

/-- The two representations of local càdlàg paths have the same evaluation σ-algebra. -/
def dlocCadlagEquiv : DLoc ≃ᵐ CadlagPath ℝ where
  toEquiv := ⟨fun f => ⟨f.1, f.2⟩, fun f => ⟨f.toFun, f.isCadlag⟩, fun _ => rfl, fun _ => rfl⟩
  measurable_toFun := CadlagPath.measurable_iff.mpr DLoc.measurable_eval
  measurable_invFun := by
    apply Measurable.of_comap_le
    change MeasurableSpace.comap _ (⨆ t, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤ _
    rw [MeasurableSpace.comap_iSup, iSup_le_iff]
    intro t
    rw [MeasurableSpace.comap_comp]
    exact (CadlagPath.measurable_eval (E := ℝ) t).comap_le

/-- The canonical Lévy driver can be realized on the standard Borel càdlàg space. -/
theorem exists_cadlag_driver_law :
    ∃ ν : ProbabilityMeasure (CadlagPath ℝ),
      IsXi (fun f t => f t) (ν : Measure (CadlagPath ℝ)) := by
  obtain ⟨μ, hμ⟩ := Xi.exists_process
  let ν := ProbabilityMeasure.map μ dlocCadlagEquiv
  have hm : MeasurePreserving dlocCadlagEquiv.symm (ν : Measure (CadlagPath ℝ)) μ := by
    refine ⟨dlocCadlagEquiv.symm.measurable, ?_⟩
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map dlocCadlagEquiv.symm.measurable
      dlocCadlagEquiv.measurable]
    rw [dlocCadlagEquiv.symm_comp_self, Measure.map_id]
  exact ⟨ν, isXi_comp_measurePreserving hm hμ⟩

/-- An almost sure change of measurable versions preserves the Lévy driver law. -/
theorem isXi_congr_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ ζ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ) (hm : ∀ t, Measurable fun ω => ζ ω t)
    (he : ζ =ᵐ[μ] ξ) : IsXi ζ μ := by
  refine ⟨hm, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hξ.cadlag, he] with ω hc hw
    rwa [hw]
  · filter_upwards [hξ.zero, he] with ω hc hw
    rwa [hw]
  · intro n t ht
    exact (hξ.indep n t ht).congr fun i => he.mono fun ω hw => by simp [← hw]
  · intro s t hst q hq
    exact (mgf_congr (he.mono fun ω hw => by rw [hw])).trans (hξ.laplace s t hst q hq)

/-- A single Lévy driver almost surely satisfies the regularity conditions used
to build a cell. -/
theorem ae_regular_single_driver {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᵐ ω ∂μ, RegularCellDrivers γ (fun _ => ξ ω) := by
  filter_upwards [hξ.cadlag, hξ.zero, Xi.ae_tendsto_atBot hξ,
    ae_lifetime_lt_top hξ hγ, Xi.ae_drop_nonneg_and_lt_one hξ,
    Xi.ae_jumps_dense hξ, Xi.ae_daughterMass_injective hξ] with ω
    hcad hz hdecay hlife hj hdense hinj
  suffices hh : {t | 0 < drop (ξ ω) t}.Infinite ∧
      InjOn (fun s => Real.exp (Function.leftLim (ξ ω) s) - Real.exp (ξ ω s))
        {t | 0 < drop (ξ ω) t} by
    exact ⟨fun _ => hcad, fun _ => hz, fun _ => hdecay, fun _ => hlife.ne,
      fun _ t => (hj t).1, fun _ => hh.1, fun _ => hh.2⟩
  constructor
  · apply infinite_of_forall_exists_gt
    intro a
    obtain ⟨s, hs, hne⟩ := hdense a (a + 1) (lt_add_one a)
    refine ⟨s, ?_, hs.1⟩
    have hs0 : 0 < s := bot_le.trans_lt hs.1
    exact lt_of_le_of_ne (hj s).1 (by
      intro heq
      apply hne
      rw [Xi.signedJump]
      have hd : drop (ξ ω) s = 0 := heq.symm
      rw [drop] at hd
      exact sub_eq_zero.mpr (sub_eq_zero.mp hd).symm)
  · intro s hs t ht hst
    have hmem (r : ℝ≥0) (hr : 0 < drop (ξ ω) r) : r ∈ Xi.jumpTimes (ξ ω) := by
      refine ⟨pos_of_ne_zero (by rintro rfl; simp [drop, leftLim_eq_of_isBot isBot_zero] at hr),
        ?_⟩
      rw [Xi.signedJump, sub_ne_zero]
      intro heq
      rw [drop, heq, sub_self] at hr
      exact lt_irrefl 0 hr
    have heq : Xi.daughterMass (ξ ω) s = Xi.daughterMass (ξ ω) t := by
      simp only [Xi.daughterMass, Xi.signedJump]
      rw [show Real.exp (Function.leftLim (ξ ω) s) *
        (1 - Real.exp ((ξ ω) s - Function.leftLim (ξ ω) s)) =
          Real.exp (Function.leftLim (ξ ω) s) - Real.exp ((ξ ω) s) by
        rw [Real.exp_sub, mul_sub, mul_one, mul_div_cancel₀ _ (Real.exp_ne_zero _)]]
      rw [show Real.exp (Function.leftLim (ξ ω) t) *
        (1 - Real.exp ((ξ ω) t - Function.leftLim (ξ ω) t)) =
          Real.exp (Function.leftLim (ξ ω) t) - Real.exp ((ξ ω) t) by
        rw [Real.exp_sub, mul_sub, mul_one, mul_div_cancel₀ _ (Real.exp_ne_zero _)]]
      exact hst
    exact congrArg Subtype.val (hinj (a₁ := (⟨s, hmem s hs⟩ : Xi.jumpTimes (ξ ω)))
      (a₂ := (⟨t, hmem t ht⟩ : Xi.jumpTimes (ξ ω))) heq)

/-- Replace a single row on a measurable null cover so that every sampled input
supplies a regular driver. Independent copies of this row can be mixed freely. -/
theorem exists_regular_single_driver {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ R : Ω → ℝ≥0 → ℝ, IsXi R μ ∧ (∀ ω, RegularCellDrivers γ (fun _ => R ω)) ∧
      R =ᵐ[μ] ξ := by
  classical
  have h := ae_regular_single_driver hξ hγ
  obtain ⟨ω₀, h₀⟩ := h.exists
  obtain ⟨N, hN, hm, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  let R (ω : Ω) := if ω ∈ N then ξ ω₀ else ξ ω
  have he : R =ᵐ[μ] ξ := (measure_eq_zero_iff_ae_notMem.mp hz).mono
    fun ω hω => ite_eq_right hω
  refine ⟨R, isXi_congr_ae hξ ?_ he, ?_, he⟩
  · intro t
    have hh : (fun ω => R ω t) = fun ω => if ω ∈ N then ξ ω₀ t else ξ ω t := by
      funext ω
      by_cases hw : ω ∈ N <;> simp [R, hw]
    rw [hh]
    exact Measurable.ite hm measurable_const (hξ.measurable t)
  · intro ω
    by_cases hw : ω ∈ N
    · simpa only [R, hw, ↓reduceIte] using h₀
    · have hgood : RegularCellDrivers γ (fun _ => ξ ω) :=
        not_not.mp fun hb => hw (hN hb)
      simpa only [R, hw, ↓reduceIte] using hgood

end Lemma17Node
end PlanarMapsGrowthFragmentations
