/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.TwigLimitArrayLaw

/-!
# Transport of finite-family convergence in law
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

/-- Finite restrictions of the age careers are almost surely càdlàg on the map space. -/
theorem aePath_mapAgeTwig (A : PeelingAlgorithm) (hA : A.IsLayers) (p : ℕ) (F : Finset Ulam) :
    AEPath (mapWithClocksLaw p) (fun z t (u : F) => mapAgeTwig A p z u t) := by
  by_cases hp : 1 ≤ p
  · let _ := boltzmannProbability p hp
    let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    let zfun (u : Ulam) (z : Triangulation × (Ulam × ℕ → ℝ)) :=
      (mapCareers A z.1 u, fun k => z.2 (u, k))
    have he (z : Triangulation × (Ulam × ℕ → ℝ)) (u : Ulam) :
        mapAgeTwig A p z u = poissonCareer p (zfun u z) := by
      funext t
      simp only [mapAgeTwig, poissonCareer, holdingPath, holdingIndex, twigRate_eq hp,
        PeelingAlgorithm.sizeAtAge, mapCareers, zfun, twigArrival]
    have hfst : MeasurePreserving Prod.fst (mapWithClocksLaw p) (boltzmann p) :=
      measurePreserving_fst
    have hg (u : Ulam) : Measurable (fun z : Triangulation × (Ulam × ℕ → ℝ) =>
        fun k => z.2 (u, k)) := Measurable.of_eval fun k =>
      (measurable_pi_apply (u, k)).comp measurable_snd
    have hm (u : Ulam) : AEMeasurable (zfun u) (mapWithClocksLaw p) :=
      (((measurable_pi_apply u).comp_aemeasurable
        (aemeasurable_mapCareers A hA p)).comp_quasiMeasurePreserving
          hfst.quasiMeasurePreserving).prodMk (hg u).aemeasurable
    constructor
    · intro t
      apply aemeasurable_pi_iff.mpr
      intro u
      exact ((measurable_poissonCareer p).comp_aemeasurable ((hm u).prodMk
        aemeasurable_const)).congr (ae_of_all _ fun z => congrFun (he z u).symm t)
    · have hgood (u : Ulam) : ∀ᵐ z ∂mapWithClocksLaw p, IsCadlag (mapAgeTwig A p z u) := by
        have hgap : MeasurePreserving (fun z : Triangulation × (Ulam × ℕ → ℝ) =>
            fun k => z.2 (u, k)) (mapWithClocksLaw p) twigGapLaw :=
          ⟨hg u, twig_gaps_map p hp u⟩
        filter_upwards [hgap.quasiMeasurePreserving.ae twigGapLaw_ae_good] with z hz
        rw [he z u]
        exact isCadlag_poissonCareer_of_good _ hz.1 hz.2
      filter_upwards [ae_all_iff.2 hgood] with z hz
      exact isCadlag_pi_paths fun u => hz u
  · have h : p = 0 := by omega
    subst p
    have he : (fun z t (u : F) => mapAgeTwig A 0 z u t) = fun _ _ _ => (0 : ℝ) := by
      funext z t u
      simp [mapAgeTwig]
    rw [he]
    exact ⟨fun _ => aemeasurable_const, ae_of_all _ fun _ => IsCadlag.const⟩

/-- The age career at one label has measurable evaluations and càdlàg paths. -/
theorem aePath_mapAgeTwig_coord (A : PeelingAlgorithm) (hA : A.IsLayers) (p : ℕ) (u : Ulam) :
    AEPath (mapWithClocksLaw p) (fun z => mapAgeTwig A p z u) := by
  let F : Finset Ulam := {u}
  let j : F := ⟨u, Finset.mem_singleton_self u⟩
  have h := aePath_mapAgeTwig A hA p F
  exact ⟨fun t => (measurable_pi_apply j).comp_aemeasurable (h.1 t),
    h.2.mono fun _ hw => hw.continuous_comp (continuous_apply j)⟩

/-- Convergence of a coupled finite family transfers via equality of the raw path laws,
provided both sides are almost surely càdlàg with measurable evaluations. -/
theorem tendstoInLawJoint_transfer_path_laws {Ω Ω' Ω₁ Ω₂ E M : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] [TopologicalSpace M] [MeasurableSpace M]
    {μ : ℕ → Measure Ω} {ν : Measure Ω'} {P : Measure Ω₁} {Q : Measure Ω₂}
    {Y : ℕ → Ω → ℝ≥0 → E} {Z : Ω' → ℝ≥0 → E}
    {U : ℕ → Ω₁ → ℝ≥0 → E} {V : Ω₂ → ℝ≥0 → E} (s : M)
    (h : TendstoInLawJoint atTop (fun _ => P) U (fun _ _ => s) Q V (fun _ => s))
    (hY : ∀ n, AEPath (μ n) (Y n)) (hZ : AEPath ν Z)
    (he : ∀ᶠ n in atTop, (μ n).map (Y n) = P.map (U n)) (hz : ν.map Z = Q.map V) :
    TendstoInLawJoint atTop μ Y (fun _ _ => s) ν Z (fun _ => s) := by
  refine ⟨fun n => ⟨(hY n).1, aemeasurable_const⟩, ⟨hZ.1, aemeasurable_const⟩,
    fun n => (hY n).2, hZ.2, ?_⟩
  intro Φ hm hb hc
  let f (z : ℝ≥0 → E) := Φ (z, s)
  have hf : Measurable f := hm.comp (measurable_id.prodMk measurable_const)
  have hl := h.2.2.2.2 Φ hm hb hc
  have hh : (∫ ω, f (V ω) ∂Q) = ∫ ω, f (Z ω) ∂ν := by
    rw [← integral_map h.aePath_limit.aemeasurable hf.aestronglyMeasurable,
      ← integral_map hZ.aemeasurable hf.aestronglyMeasurable, hz]
  change Tendsto (fun n => ∫ ω, f (Y n ω) ∂μ n) atTop (𝓝 (∫ ω, f (Z ω) ∂ν))
  rw [← hh]
  apply hl.congr'
  filter_upwards [he] with n hn
  change (∫ ω, f (U n ω) ∂P) = ∫ ω, f (Y n ω) ∂μ n
  rw [← integral_map (h.aePath n).aemeasurable hf.aestronglyMeasurable,
    ← integral_map (hY n).aemeasurable hf.aestronglyMeasurable, hn]

end Lemma17Node
end PlanarMapsGrowthFragmentations
