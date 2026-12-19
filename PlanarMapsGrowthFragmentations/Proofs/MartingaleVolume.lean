/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.MartingaleDrift
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Conditional volume of the filled triangulation
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace PlanarMapsGrowthFragmentations
namespace MartingaleNode

open PeelingD2 Proposition3Finite Counting

private theorem aemeasurable_innerVertices (p : ℕ) :
    AEMeasurable (fun T : Triangulation => T.innerVertices) (boltzmann p) := by
  apply aemeasurable_to_countable'
  intro k
  apply nullMeasurableSet_of_iso
  intro T U h hT
  obtain ⟨e⟩ := iso_mapIso h
  exact e.innerVertices.symm.trans hT

private noncomputable def holeVolume (A : PeelingAlgorithm) (n i : ℕ) (T : Triangulation) : ℕ :=
  ((A.explore T n).holes[i]?).elim 0 T.volumeInside

private theorem holeVolume_law (A : PeelingAlgorithm) (n : ℕ) (T : Triangulation)
    (i : Fin (A.explore T n).holes.length) :
    let S := {U | (A.explore T n).Same (A.explore U n)}
    let m := (A.explore T n).holes[i].length
    AEMeasurable (holeVolume A n i) ((boltzmann T.perimeter).restrict S) ∧
      Measure.map (holeVolume A n i) ((boltzmann T.perimeter).restrict S) =
        boltzmann T.perimeter S • Measure.map (fun U : Triangulation => U.innerVertices)
          (boltzmann m) := by
  classical
  let S := {U | (A.explore T n).Same (A.explore U n)}
  let μ := boltzmann T.perimeter
  let m := (A.explore T n).holes[i].length
  let B (k j : ℕ) : Set Triangulation := if j = i.val then
    {U | Finite U.Dart ∧ U.perimeter = m ∧ U.innerVertices = k} else Set.univ
  let E (k : ℕ) := fillingEvent A n (A.explore T n) (B k)
  have hB (k j : ℕ) : MeasurableSet (B k j) := by
    by_cases hj : j = i.val
    · simp only [B, hj, ite_true]
      exact measurable_finite_event m {U | U.innerVertices = k} (by
        intro T U h hT
        obtain ⟨e⟩ := iso_mapIso h
        exact e.innerVertices.symm.trans hT)
    · simp [B, hj]
  have hmass (k : ℕ) : μ (E k) = μ S * boltzmann m {U | U.innerVertices = k} := by
    change boltzmann T.perimeter (fillingEvent A n (A.explore T n) (B k)) = _
    rw [(proposition3_finite reachableRegions A T n).2 (B k) (hB k)]
    congr 1
    rw [Finset.prod_eq_single i]
    · apply measure_congr
      filter_upwards [BoltzmannProbability.ae_finite_perimeter m] with U hU
      simp [B, hU.1, hU.2]
    · intro j _ hj
      have hji : j.val ≠ i.val := fun e => hj (Fin.ext e)
      have hp := List.length_pos_iff.mpr ((valid_of_reachable
        (explore_reachable A T n)).nonempty _ (List.getElem_mem j.isLt))
      let := boltzmannProbability _ hp
      simp only [B, ite_eq_right hji, measure_univ]
    · simp
  have he (k : ℕ) :
      {U | holeVolume A n i U = k} ∩ S =ᵐ[μ] E k := by
    filter_upwards [BoltzmannProbability.ae_finite_perimeter T.perimeter] with U hU
    apply propext
    have hu := explore_reachable A U n
    constructor
    · rintro ⟨hvol, hs⟩
      refine ⟨hs, fun j c hc => ?_⟩
      obtain ⟨t, ht, htper, htv, htfin, _⟩ :=
        exists_filling_unique reachableRegions hu (List.mem_iff_getElem?.mpr ⟨j, hc⟩)
      refine ⟨t, ?_, ht⟩
      by_cases hj : j = i.val
      · subst j
        have hlength : c.length = m := by
          have hp := congrArg (fun l : List ℕ => l[i.val]?) (same_perimeters hs)
          simp only [List.getElem?_map, List.getElem?_eq_getElem i.isLt, hc, Option.map_some,
            Option.some.injEq] at hp
          exact hp.symm
        change holeVolume A n i U = k at hvol
        simp only [holeVolume, hc, Option.elim_some] at hvol
        change t ∈ B k i.val
        simp only [B, ite_eq_left rfl, Set.mem_ofPred_eq]
        exact ⟨htfin hU.1, htper.trans hlength, htv.symm.trans hvol⟩
      · simp [B, hj]
    · rintro ⟨hs, hfill⟩
      have hi : i.val < (A.explore U n).holes.length := by
        rw [← same_hole_count hs]
        exact i.isLt
      let c := (A.explore U n).holes[i.val]
      have hc : (A.explore U n).holes[i.val]? = some c := List.getElem?_eq_getElem hi
      obtain ⟨t, ht, hct⟩ := hfill i.val c hc
      change t ∈ B k i.val at ht
      simp only [B, ite_eq_left rfl, Set.mem_ofPred_eq] at ht
      have hv := ht.2.2
      obtain ⟨R, hR⟩ := reachableRegions U _ hu
      have henc := hR.encloses (valid_of_reachable hu).external (List.getElem_mem hi)
      refine ⟨?_, hs⟩
      change holeVolume A n i U = k
      simp only [holeVolume, hc, Option.elim_some]
      exact (volumeInside_eq henc hct).trans hv
  have hm := nullMeasurableSet_history T.perimeter A T n
  have hmVol : AEMeasurable (holeVolume A n i) (μ.restrict S) := by
    apply aemeasurable_to_countable'
    intro k
    apply ((nullMeasurableSet_fillingEvent T.perimeter A T n (B k)).mono
      Measure.restrict_le_self).congr
    apply (ae_restrict_iff'₀ hm).mpr
    filter_upwards [he k] with U hu hUS
    change (U ∈ E k) = (holeVolume A n i U = k)
    apply propext
    change (U ∈ {U | holeVolume A n i U = k} ∩ S) = (U ∈ E k) at hu
    exact (Iff.of_eq hu.symm).trans ⟨fun h => h.1, fun h => ⟨h, hUS⟩⟩
  refine ⟨hmVol, Measure.ext_of_singleton fun k => ?_⟩
  rw [Measure.map_apply_of_aemeasurable hmVol (measurableSet_singleton k),
    Measure.restrict_apply₀' hm, Measure.smul_apply,
    Measure.map_apply_of_aemeasurable (aemeasurable_innerVertices m) (measurableSet_singleton k)]
  exact (measure_congr (he k)).trans (hmass k)

/-- On each history class the conditional volume is the revealed inner volume plus the means
of the ordered Boltzmann fillings. -/
private theorem lintegral_volume_history (h5 : Proposition5)
    (hw : ∀ m, 1 ≤ m → 0 < volumeWeight m) (A : PeelingAlgorithm)
    (n : ℕ) (T : Triangulation) :
    let S := {U | (A.explore T n).Same (A.explore U n)}
    (∫⁻ U in S, ENNReal.ofReal (A.V n U) ∂boltzmann T.perimeter) =
      ∫⁻ U in S, (U.innerVertices : ℝ≥0∞) ∂boltzmann T.perimeter := by
  let H := A.explore T n
  let S := {U | H.Same (A.explore U n)}
  let μ := boltzmann T.perimeter
  let I := Fin H.holes.length
  let m (i : I) := H.holes[i].length
  let f (i : I) (U : Triangulation) := (holeVolume A n i U : ℝ≥0∞)
  have hm := nullMeasurableSet_history T.perimeter A T n
  have hpos (i : I) : 1 ≤ m i :=
    List.length_pos_iff.mpr ((valid_of_reachable (explore_reachable A T n)).nonempty _
      (List.getElem_mem i.isLt))
  have hfi (i : I) : AEMeasurable (f i) (μ.restrict S) :=
    measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞)) |>.comp_aemeasurable
      (holeVolume_law A n T i).1
  have hfmean (i : I) :
      (∫⁻ U in S, f i U ∂μ) = μ S * ENNReal.ofReal (volumeWeight (m i)) := by
    have hcast : Measurable (fun k : ℕ => (k : ℝ≥0∞)) := measurable_of_countable _
    change (∫⁻ U, (fun k : ℕ => (k : ℝ≥0∞)) (holeVolume A n i U) ∂μ.restrict S) = _
    rw [← lintegral_map' hcast.aemeasurable (holeVolume_law A n T i).1,
      (holeVolume_law A n T i).2, lintegral_smul_measure,
      lintegral_map' hcast.aemeasurable (aemeasurable_innerVertices (m i)), h5 _ (hpos i)]
    rfl
  have he : (fun U : Triangulation => (U.innerVertices : ℝ≥0∞)) =ᵐ[μ.restrict S]
      fun U => (H.innerVertices : ℝ≥0∞) + ∑ i : I, f i U := by
    apply (ae_restrict_iff'₀ hm).mpr
    filter_upwards [BoltzmannProbability.ae_finite_perimeter T.perimeter] with U hU hS
    let := hU.1
    have hu := explore_reachable A U n
    obtain ⟨R, hR⟩ := reachableRegions U _ hu
    have hv := innerVertices_eq_add_sum hR (valid_of_reachable hu)
    have hN := same_innerVertices reachableRegions (explore_reachable A T n) hu hS
    have hlen : (A.explore U n).holes.length = H.holes.length := (same_hole_count hS).symm
    rw [hv, Nat.cast_add, ← hN]
    congr 1
    let L := (A.explore U n).holes
    change (((L.map U.volumeInside).sum : ℕ) : ℝ≥0∞) = _
    have hsum : (L.map U.volumeInside).sum = ∑ j : Fin L.length, U.volumeInside L[j] := by
      conv_lhs => rw [← List.ofFn_getElem (xs := L), List.map_ofFn, List.sum_ofFn]
      rfl
    rw [hsum, Nat.cast_sum]
    rw [← Fin.sum_congr' (fun j : Fin L.length => (U.volumeInside L[j] : ℝ≥0∞)) hlen.symm]
    apply Finset.sum_congr rfl
    intro i _
    have hi : i.val < L.length := hlen.symm ▸ i.isLt
    simp only [f, holeVolume, show (A.explore U n).holes[i.val]? = some L[i.val] from
      List.getElem?_eq_getElem hi, Option.elim_some]
    rfl
  have hV : (fun U => ENNReal.ofReal (A.V n U)) =ᵐ[μ.restrict S]
      fun _ => ENNReal.ofReal (A.V n T) :=
    (ae_restrict_iff'₀ hm).mpr (Filter.Eventually.of_forall fun U hU =>
      congrArg ENNReal.ofReal (V_eq A hU).symm)
  change (∫⁻ U in S, _ ∂μ) = ∫⁻ U in S, _ ∂μ
  rw [lintegral_congr_ae he, lintegral_add_left measurable_const,
    lintegral_finsetSum' _ (fun i _ => hfi i), lintegral_congr_ae hV, lintegral_const,
    lintegral_const, Measure.restrict_apply_univ]
  simp only [hfmean, ← Finset.mul_sum]
  have hg (i : I) : 0 ≤ volumeWeight (m i) := (hw _ (hpos i)).le
  have hsum : ((H.holes.map fun c => volumeWeight c.length).sum) =
      ∑ i : I, volumeWeight (m i) := by
    conv_lhs => rw [← List.ofFn_getElem (xs := H.holes), List.map_ofFn, List.sum_ofFn]
    rfl
  change ENNReal.ofReal ((H.innerVertices : ℝ) + _) * μ S = _
  rw [hsum, ENNReal.ofReal_add (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ => hg i),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => hg i), ENNReal.ofReal_natCast, add_mul, mul_comm (μ S)]

/-- The total inner volume is integrable under the mean formula of Proposition 5. -/
theorem integrable_innerVertices (h5 : Proposition5) (p : ℕ) (hp : 1 ≤ p) :
    Integrable (fun T : Triangulation => (T.innerVertices : ℝ)) (boltzmann p) := by
  have hmeas := (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp_aemeasurable
    (aemeasurable_innerVertices p)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  simpa only [← ofReal_norm, Real.norm_of_nonneg (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    h5 p hp] using ENNReal.ofReal_lt_top (r := volumeWeight p)

/-- Under the Boltzmann law, the volume process is the conditional expectation of total volume. -/
theorem volume_ae_condExp (h5 : Proposition5)
    (hw : ∀ m, 1 ≤ m → 0 < volumeWeight m) (A : PeelingAlgorithm) (p : ℕ) (hp : 1 ≤ p)
    (hV : Martingale A.V A.filtration (boltzmann p)) (n : ℕ) :
    A.V n =ᵐ[boltzmann p] (boltzmann p)[(fun T => (T.innerVertices : ℝ)) | A.filtration n] := by
  let := boltzmannProbability p hp
  have hi := integrable_innerVertices h5 p hp
  refine ae_eq_condExp_of_forall_setIntegral_eq (A.filtration.le n) hi
    (fun _ _ _ => (hV.integrable n).integrableOn) (fun S hS _ => ?_)
    (hV.stronglyAdapted n).aestronglyMeasurable
  have h := setLIntegral_eq_of_history A n p (fun U => ENNReal.ofReal (A.V n U))
    (fun U => (U.innerVertices : ℝ≥0∞)) (fun T _ hT => by
      simpa only [hT] using lintegral_volume_history h5 hw A n T) hS
  have hg (U : Triangulation) : 0 ≤ A.V n U := by
    simpa [observable, PeelingAlgorithm.V] using observable_nonneg zero_le_one hw A n U
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg)
      ((hV.integrable n).aestronglyMeasurable.mono_measure Measure.restrict_le_self),
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => Nat.cast_nonneg _)
      (hi.aestronglyMeasurable.mono_measure Measure.restrict_le_self)]
  simpa only [ENNReal.ofReal_natCast] using congrArg ENNReal.toReal h

end MartingaleNode
end PlanarMapsGrowthFragmentations
