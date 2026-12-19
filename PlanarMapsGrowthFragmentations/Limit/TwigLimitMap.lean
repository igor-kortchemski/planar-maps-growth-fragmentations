/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.TwigLimitExcursion
public import PlanarMapsGrowthFragmentations.Twigs.CellSystemIndependence

/-!
# The age-parametrized root twig of the map
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

/-- The Boltzmann map with the independent array of holding times of Lemma 17. -/
noncomputable def mapWithClocksLaw (p : ℕ) :
    Measure (Triangulation × (Ulam × ℕ → ℝ)) :=
  (boltzmann p).prod (Measure.infinitePi fun _ : Ulam × ℕ => expMeasure 1)

/-- The scaled age career on the probability space appearing in Lemma 17. -/
noncomputable def mapAgeTwig (A : PeelingAlgorithm) (p : ℕ)
    (z : Triangulation × (Ulam × ℕ → ℝ)) (u : Ulam) (t : ℝ≥0) : ℝ :=
  (A.sizeAtAge z.1 u (fun k => z.2 (u, k)) ((p : ℝ) ^ (3 / 2 : ℝ) * t) : ℝ) / p

/-- The entire marked career law transfers to a driving system, jointly with the
independent exponential gaps. -/
theorem mapWithClocks_driven_law (A : PeelingAlgorithm) (hA : A.IsLayers)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Ω → MarkedSeedSpace) (hD : IsMarkedDriving D μ) (p : ℕ) (hp : 1 ≤ p) :
    (mapWithClocksLaw p).map (fun z => (mapCareers A z.1, z.2)) =
      (μ.prod (Measure.infinitePi fun _ : Ulam × ℕ => expMeasure 1)).map
        (fun z => (markedCell p (D z.1), z.2)) := by
  let _ := boltzmannProbability p hp
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let Q := Measure.infinitePi fun _ : Ulam × ℕ => expMeasure 1
  let f := mapCareers A
  let g (ω : Ω) := markedCell p (D ω)
  have hf : AEMeasurable f (boltzmann p) := aemeasurable_mapCareers A hA p
  have hD' : Measurable D :=
    Measurable.of_eval fun u => Measurable.of_eval fun m => Measurable.of_eval (hD.measurable u m)
  have hg : Measurable g :=
    Measurable.of_eval fun u => (measurable_markedCell p u).comp hD'
  have heq : (boltzmann p).map f = μ.map g := by
    ext B hB
    rw [Measure.map_apply_of_aemeasurable hf hB, Measure.map_apply hg hB]
    exact marked_twig_event_law A hA μ D hD p hp B
  let W := hf.mk f
  have hW : (boltzmann p).map W = μ.map g :=
    (Measure.map_congr hf.ae_eq_mk.symm).trans heq
  have hfst : MeasurePreserving Prod.fst ((boltzmann p).prod Q) (boltzmann p) :=
    measurePreserving_fst
  change ((boltzmann p).prod Q).map (Prod.map f id) = (μ.prod Q).map (Prod.map g id)
  have hchange : ((boltzmann p).prod Q).map (Prod.map f id) =
      ((boltzmann p).prod Q).map (Prod.map W id) := by
    apply Measure.map_congr
    filter_upwards [hfst.quasiMeasurePreserving.ae hf.ae_eq_mk] with z hz
    exact Prod.ext hz rfl
  rw [hchange, ← Measure.map_prod_map _ _ hf.measurable_mk measurable_id,
    ← Measure.map_prod_map _ _ hg measurable_id, hW]

/-- The full family of rescaled age careers has the law of the driven family with
independent exponential holding times. -/
theorem mapAgeTwig_driven_law (A : PeelingAlgorithm) (hA : A.IsLayers)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Ω → MarkedSeedSpace) (hD : IsMarkedDriving D μ) (p : ℕ) (hp : 1 ≤ p) :
    (mapWithClocksLaw p).map (fun z => mapAgeTwig A p z) =
      (μ.prod (Measure.infinitePi fun _ : Ulam × ℕ => expMeasure 1)).map
        (fun z u => poissonCareer p (markedCell p (D z.1) u, fun k => z.2 (u, k))) := by
  let _ := boltzmannProbability p hp
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let Q := Measure.infinitePi fun _ : Ulam × ℕ => expMeasure 1
  let f (z : (Ulam → ℕ → ℕ × ℕ) × (Ulam × ℕ → ℝ)) (u : Ulam) (t : ℝ≥0) :=
    poissonCareer p (z.1 u, fun k => z.2 (u, k)) t
  have hf : Measurable f := by
    refine Measurable.of_eval fun u => Measurable.of_eval fun t => ?_
    have hw : Measurable (fun z : (Ulam → ℕ → ℕ × ℕ) × (Ulam × ℕ → ℝ) => z.1 u) :=
      (measurable_pi_apply u).comp measurable_fst
    have hg : Measurable (fun z : (Ulam → ℕ → ℕ × ℕ) × (Ulam × ℕ → ℝ) =>
        fun k => z.2 (u, k)) :=
      Measurable.of_eval fun k => (measurable_pi_apply (u, k)).comp measurable_snd
    exact (measurable_poissonCareer p).comp ((hw.prodMk hg).prodMk measurable_const)
  let M (z : Triangulation × (Ulam × ℕ → ℝ)) := (mapCareers A z.1, z.2)
  let C (z : Ω × (Ulam × ℕ → ℝ)) := (markedCell p (D z.1), z.2)
  have heq : mapAgeTwig A p = f ∘ M := by
    funext z u t
    simp only [f, M, Function.comp_apply, mapAgeTwig, poissonCareer, holdingPath, holdingIndex,
      twigRate_eq hp, PeelingAlgorithm.sizeAtAge, mapCareers, twigArrival]
  have hfst : MeasurePreserving Prod.fst (mapWithClocksLaw p) (boltzmann p) :=
    measurePreserving_fst
  have hM : AEMeasurable M (mapWithClocksLaw p) :=
    ((aemeasurable_mapCareers A hA p).comp_quasiMeasurePreserving
      hfst.quasiMeasurePreserving).prodMk measurable_snd.aemeasurable
  have hD' : Measurable D :=
    Measurable.of_eval fun u => Measurable.of_eval fun m => Measurable.of_eval (hD.measurable u m)
  have hC : Measurable C := (Measurable.of_eval fun u =>
    (measurable_markedCell p u).comp (hD'.comp measurable_fst)).prodMk measurable_snd
  change (mapWithClocksLaw p).map (mapAgeTwig A p) = (μ.prod Q).map (f ∘ C)
  rw [heq, ← AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hM,
    ← Measure.map_map hf hC, mapWithClocks_driven_law A hA μ D hD p hp]

private theorem root_career_representation (A : PeelingAlgorithm) (hA : A.IsLayers)
    (p : ℕ) (hp : 1 ≤ p) :
    ∃ H : (Triangulation × (Ulam × ℕ → ℝ)) → ((ℕ → ℕ × ℕ) × (ℕ → ℝ)),
      MeasurePreserving H (mapWithClocksLaw p) (poissonCareerLaw A p) ∧
        ∀ᵐ z ∂mapWithClocksLaw p, mapAgeTwig A p z [] = poissonCareer p (H z) := by
  let _ := boltzmannProbability p hp
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let Q := Measure.infinitePi fun _ : Ulam × ℕ => expMeasure 1
  let f (T : Triangulation) := mapCareers A T []
  have hf : AEMeasurable f (boltzmann p) :=
    (measurable_pi_apply ([] : Ulam)).comp_aemeasurable (aemeasurable_mapCareers A hA p)
  let W := hf.mk f
  let G (z : Ulam × ℕ → ℝ) (i : ℕ) := z ([], i)
  have hg : Measurable G := Measurable.of_eval fun i => measurable_pi_apply ([], i)
  let H (z : Triangulation × (Ulam × ℕ → ℝ)) := (W z.1, G z.2)
  have hW : (boltzmann p).map W = markedCareerLaw A p := by
    rw [markedCareerLaw, ite_eq_right (by omega : p ≠ 0)]
    exact Measure.map_congr hf.ae_eq_mk.symm
  have hG : Q.map G = twigGapLaw :=
    Measure.map_infinitePi_infinitePi_of_inj (f := fun i : ℕ => (([] : Ulam), i))
      (fun _ _ h => congrArg Prod.snd h)
  refine ⟨H, ⟨(hf.measurable_mk.comp measurable_fst).prodMk (hg.comp measurable_snd), ?_⟩, ?_⟩
  · change ((boltzmann p).prod Q).map (Prod.map W G) = _
    rw [← Measure.map_prod_map _ _ hf.measurable_mk hg, hW, hG]
    rfl
  · have hfst : MeasurePreserving Prod.fst (mapWithClocksLaw p) (boltzmann p) :=
      measurePreserving_fst
    filter_upwards [hfst.quasiMeasurePreserving.ae hf.ae_eq_mk] with z hz
    funext t
    change mapAgeTwig A p z [] t = poissonCareer p (W z.1, G z.2) t
    have hWz : W z.1 = f z.1 := hz.symm
    rw [hWz]
    simp only [poissonCareer, holdingPath, mapAgeTwig, PeelingAlgorithm.sizeAtAge, holdingIndex,
      twigRate_eq hp, G, f, mapCareers, twigArrival]

/-- Proposition 9 transferred to the Poissonized root twig of the Boltzmann map. -/
theorem tendstoInLaw_mapAgeTwig_root (A : PeelingAlgorithm) (hA : A.IsLayers)
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ ν) :
    TendstoInLaw atTop mapWithClocksLaw (fun p z => mapAgeTwig A p z []) ν
      (fun ω t => cellXTilde (ξ ω) (2 * tTri * t)) := by
  have hc := tendstoInLaw_poissonCareer A hA hξ
  have hAE (p : ℕ) : AEPath (mapWithClocksLaw p) (fun z => mapAgeTwig A p z []) := by
    by_cases h : 1 ≤ p
    · obtain ⟨H, hH, he⟩ := root_career_representation A hA p h
      have hp := hc.aePath p
      refine AEPath.congr ⟨fun t => (hp.1 t).comp_quasiMeasurePreserving
        hH.quasiMeasurePreserving, hH.quasiMeasurePreserving.ae hp.2⟩ ?_
      exact he.mono fun _ hz => hz.symm
    · have hp : p = 0 := by omega
      subst p
      have he : (fun z => mapAgeTwig A 0 z []) = fun _ _ => (0 : ℝ) := by
        funext z t
        simp [mapAgeTwig]
      rw [he]
      exact ⟨fun _ => aemeasurable_const, ae_of_all _ fun _ => IsCadlag.const⟩
  refine ⟨fun p => ⟨(hAE p).1, aemeasurable_const⟩, hc.2.1, fun p => (hAE p).2,
    hc.2.2.2.1, ?_⟩
  intro Φ hm hb hΦ
  apply (hc.2.2.2.2 Φ hm hb hΦ).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with p hp
  obtain ⟨H, hH, he⟩ := root_career_representation A hA p hp
  let f (z : (ℕ → ℕ × ℕ) × (ℕ → ℝ)) := Φ (poissonCareer p z, ())
  have hf : AEStronglyMeasurable f (poissonCareerLaw A p) :=
    (hm.comp_aemeasurable ((hc.aePath p).aemeasurable.prodMk
      aemeasurable_const)).aestronglyMeasurable
  calc
    _ = ∫ z, f (H z) ∂mapWithClocksLaw p := by
      rw [← hH.map_eq, integral_map hH.measurable.aemeasurable]
      simpa only [hH.map_eq]
    _ = _ := integral_congr_ae (he.mono fun z hz => by simp [f, hz])

end Lemma17Node
end PlanarMapsGrowthFragmentations
