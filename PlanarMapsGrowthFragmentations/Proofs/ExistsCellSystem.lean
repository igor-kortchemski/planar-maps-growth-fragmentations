/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Statements.Limit
public import BGW.Probability.Levy.CadlagLaw
public import Mathlib.Probability.Independence.InfinitePi
public import PlanarMapsGrowthFragmentations.Limit.XiMarginal

/-!
# Proof of `ExistsCellSystem`: auxiliary results
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
open BGW.Probability.Levy BGW.Skorokhod

namespace PlanarMapsGrowthFragmentations.Xi

/-- A single driver on the space of local càdlàg paths. -/
theorem exists_process :
    ∃ μ : ProbabilityMeasure DLoc, IsXi (fun p t => p.1 t) (μ : Measure DLoc) := by
  obtain ⟨ν, ⟨h0, hadd, hc⟩, hν⟩ := exists_levy_convolution_semigroup triple valid_triple
  obtain ⟨μ, hzero, hind, hinc⟩ := exists_cadlag_convolution_law ν h0 hadd hc
  refine ⟨μ, ⟨DLoc.measurable_eval, ae_of_all _ fun p => p.2, ?_, hind, ?_⟩⟩
  · change ∀ᵐ p ∂(μ : Measure DLoc), DLoc.eval 0 p = 0
    rw [← ae_map_iff (DLoc.measurable_eval 0).aemeasurable
      (show MeasurableSet {x : ℝ | x = 0} from measurableSet_singleton 0), hzero]
    simp
  · intro s t hst q hq
    have hm : Measurable (fun p : DLoc => p.1 t - p.1 s) :=
      (DLoc.measurable_eval t).sub (DLoc.measurable_eval s)
    rw [← mgf_id_map hm.aemeasurable, hinc s t hst, marginal_mgf hν _ hq, NNReal.coe_sub hst]

/-- Independent copies of a driver on the product space indexed by the Ulam tree. -/
theorem cellSystem_of_process {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ) : ExistsCellSystem := by
  let P : Measure (Ulam → Ω) := Measure.infinitePi (fun _ : Ulam => μ)
  have hmap (u : Ulam) : P.map (Function.eval u) = μ :=
    Measure.infinitePi_map_eval (fun _ : Ulam => μ) u
  have hm (u : Ulam) : Measurable (Function.eval u : (Ulam → Ω) → Ω) := by fun_prop
  refine ⟨Ulam → Ω, inferInstance, P, fun ω u => ξ (ω u), inferInstance, ⟨?_, ?_⟩⟩
  · intro u
    refine ⟨fun t => (hξ.measurable t).comp (hm u), ?_, ?_, ?_, ?_⟩
    · exact (ae_of_ae_map (hm u).aemeasurable ((hmap u).symm ▸ hξ.cadlag))
    · exact (ae_of_ae_map (hm u).aemeasurable ((hmap u).symm ▸ hξ.zero))
    · intro n t ht
      let F (i : Fin n) (ω : Ω) := ξ ω (t i.succ) - ξ ω (t i.castSucc)
      have hF (i : Fin n) : Measurable (F i) :=
        (hξ.measurable _).sub (hξ.measurable _)
      apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => ((hF i).comp (hm u)).aemeasurable)).2
      have hh := (hξ.indep n t ht).map_fun_eq_pi_map (fun i => (hF i).aemeasurable)
      change P.map ((fun ω i => F i ω) ∘ Function.eval u) = _
      rw [← Measure.map_map (measurable_pi_iff.mpr hF) (hm u), hmap u, hh]
      congr 1
      funext i
      rw [← Measure.map_map (hF i) (hm u), hmap u]
    · intro s t hst q hq
      have hF : Measurable (fun ω => ξ ω t - ξ ω s) :=
        (hξ.measurable t).sub (hξ.measurable s)
      unfold mgf
      rw [← hξ.laplace s t hst q hq]
      unfold mgf
      have he : Measurable (fun ω => Real.exp (q * ((fun ω => ξ ω t - ξ ω s) ω))) :=
        Real.measurable_exp.comp (measurable_const.mul hF)
      rw [← hmap u, integral_map (hm u).aemeasurable he.aestronglyMeasurable]
  · exact iIndepFun_infinitePi (P := fun _ : Ulam => μ)
      (X := fun _ : Ulam => ξ) (fun _ => measurable_pi_iff.mpr hξ.measurable)

/-- The countable family of drivers exists. -/
theorem exists_driving : ExistsCellSystem := by
  obtain ⟨μ, hμ⟩ := exists_process
  exact cellSystem_of_process hμ

end PlanarMapsGrowthFragmentations.Xi
