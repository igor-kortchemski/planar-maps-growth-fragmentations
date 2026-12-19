/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Statements.StageB
public import PlanarMapsGrowthFragmentations.Proofs.Proposition3FiniteTransport
public import PlanarMapsGrowthFragmentations.Peeling.FillingBasic

/-!
# Coupling a triangulation with a selected filling

The probability law of a selected filling on a successful exploration event determines the
second marginal of the coupling. The filling is unique up to rooted isomorphism.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

/-- A measurable successful event with a selected enclosing cycle admits the required Boltzmann
coupling whenever the filling events have the Boltzmann probabilities on that event. -/
theorem coupling_of_selected_filling
    {E : Set Triangulation} (hE : MeasurableSet E) (hpos : 0 < boltzmann 1 E)
    {p : ℕ} (cycle : (T : Triangulation) → List T.Dart)
    (hcycle : ∀ T ∈ E, (cycle T).length = p ∧ PeelingD2.Encloses T.toRootedMap (cycle T) ∧
      ∃ U, T.IsFilling (cycle T) U)
    (hMeas : ∀ B : Set Triangulation, MeasurableSet B →
      MeasurableSet {T ∈ E | ∃ U ∈ B, T.IsFilling (cycle T) U})
    (hlaw : ∀ B : Set Triangulation, MeasurableSet B →
      boltzmann 1 {T ∈ E | ∃ U ∈ B, T.IsFilling (cycle T) U} =
        boltzmann 1 E * boltzmann p B) :
    ∃ γ : Measure (Triangulation × Triangulation), IsProbabilityMeasure γ ∧
      γ.fst = ProbabilityTheory.cond (boltzmann 1) E ∧ γ.snd = boltzmann p ∧
      ∀ᵐ pair ∂γ, ∃ q : List pair.1.Dart,
        q.length = p ∧ PeelingD2.Encloses pair.1.toRootedMap q ∧ pair.1.IsFilling q pair.2 := by
  classical
  let μ := ProbabilityTheory.cond (boltzmann 1) E
  let := boltzmannProbability 1 le_rfl
  let fill (T : Triangulation) : Triangulation :=
    if h : T ∈ E then (hcycle T h).2.2.choose else T
  have hfill {T : Triangulation} (h : T ∈ E) : T.IsFilling (cycle T) (fill T) := by
    simpa [fill, h] using (hcycle T h).2.2.choose_spec
  have hmem {T : Triangulation} (hT : T ∈ E) {B : Set Triangulation} (hB : MeasurableSet B) :
      fill T ∈ B ↔ ∃ U ∈ B, T.IsFilling (cycle T) U := by
    refine ⟨fun h => ⟨_, h, hfill hT⟩, ?_⟩
    rintro ⟨U, hU, hUF⟩
    exact (BoltzmannProbability.mem_iff_of_measurableSet hB
      (PeelingD2.isFilling_unique (hfill hT) hUF)).mpr hU
  have hm : Measurable fill := by
    intro B hB
    have he : fill ⁻¹' B = {T ∈ E | ∃ U ∈ B, T.IsFilling (cycle T) U} ∪ (Eᶜ ∩ B) := by
      ext T
      by_cases hT : T ∈ E
      · simpa only [mem_preimage, mem_union, mem_ofPred_eq, mem_inter_iff, mem_compl_iff,
          hT, true_and, not_true_eq_false, false_and, or_false] using hmem hT hB
      · simp [fill, hT]
    rw [he]
    exact (hMeas B hB).union (hE.compl.inter hB)
  have hmap : μ.map fill = boltzmann p := by
    ext B hB
    rw [Measure.map_apply hm hB]
    change ProbabilityTheory.cond (boltzmann 1) E (fill ⁻¹' B) = _
    rw [ProbabilityTheory.cond_apply hE]
    have he : E ∩ fill ⁻¹' B = {T ∈ E | ∃ U ∈ B, T.IsFilling (cycle T) U} := by
      ext T
      exact and_congr_right (fun h => hmem h hB)
    rw [he, hlaw B hB, ← mul_assoc, ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top _ _), one_mul]
  let F : Triangulation → Triangulation × Triangulation := fun T => (T, fill T)
  have hF : Measurable F := measurable_id.prodMk hm
  let γ := μ.map F
  let : IsProbabilityMeasure μ := ProbabilityTheory.cond_isProbabilityMeasure hpos.ne'
  refine ⟨γ, inferInstance, ?_, ?_, ?_⟩
  · change (μ.map (fun T => (id T, fill T))).fst = μ
    rw [Measure.fst_map_prodMk measurable_id hm, Measure.map_id]
  · change (μ.map (fun T => (id T, fill T))).snd = _
    rw [Measure.snd_map_prodMk measurable_id hm, hmap]
  let G (i : RootStep.Census p) : Set (Triangulation × Triangulation) :=
    (E ∩ fill ⁻¹' BoltzmannProbability.isoClass i.rep) ×ˢ BoltzmannProbability.isoClass i.rep
  have hG (i : RootStep.Census p) : MeasurableSet (G i) := by
    have h := BoltzmannProbability.measurableSet_isoClass i.rep i.spec.1
    exact (hE.inter (hm h)).prod h
  have hAE : ∀ᵐ pair ∂γ, pair ∈ ⋃ i, G i := by
    apply (ae_map_iff hF.aemeasurable (MeasurableSet.iUnion hG)).mpr
    have hfinite : ∀ᵐ T ∂μ, Finite (fill T).Dart ∧ (fill T).perimeter = p := by
      apply ae_of_ae_map (p := fun U => Finite U.Dart ∧ U.perimeter = p) hm.aemeasurable
      rw [hmap]
      exact BoltzmannProbability.ae_finite_perimeter p
    filter_upwards [ProbabilityTheory.ae_cond_mem hE, hfinite] with T hT hfin
    obtain ⟨i, hi⟩ := RootStep.Census.exists_rep (fill T) hfin.1 hfin.2
    exact Set.mem_iUnion.mpr ⟨i, ⟨hT, hi⟩, hi⟩
  filter_upwards [hAE] with pair hpair
  obtain ⟨i, ⟨hmemE, hfirst⟩, hsecond⟩ := Set.mem_iUnion.mp hpair
  have h := hcycle pair.1 hmemE
  exact ⟨cycle pair.1, h.1, h.2.1, PeelingD2.isFilling_of_iso (hfill hmemE)
    (Triangulation.isoSetoid.iseqv.trans (Triangulation.isoSetoid.iseqv.symm hfirst) hsecond)⟩

end Lemma25Node
end PlanarMapsGrowthFragmentations
