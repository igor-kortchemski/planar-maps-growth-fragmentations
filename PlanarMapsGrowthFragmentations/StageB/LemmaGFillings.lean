/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaGCaseThree
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# A local exact-volume bound from one distinguished independent filling
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace PlanarMapsGrowthFragmentations
namespace StageB.LemmaG

open PeelingD2 WithHoles Proposition3Finite

private noncomputable def fillingSizes (p : ℕ) : Measure ℕ :=
  Measure.sum fun k : ℕ => boltzmann p (Lemma24.exactVolume k p) • Measure.dirac k

private theorem fillingSizes_singleton (p k : ℕ) :
    fillingSizes p {k} = boltzmann p (Lemma24.exactVolume k p) := by
  classical
  rw [fillingSizes, Measure.sum_apply _ (measurableSet_singleton k)]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton k),
    Set.indicator_apply, Pi.one_apply]
  rw [tsum_eq_single k]
  · simp
  · intro j hj
    simp [hj]

private theorem fillingSizes_probability (p : ℕ) (hp : 1 ≤ p) :
    IsProbabilityMeasure (fillingSizes p) := by
  let := boltzmannProbability p hp
  classical
  refine ⟨?_⟩
  rw [fillingSizes, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  have hd : Pairwise fun i j : ℕ => Disjoint (Lemma24.exactVolume i p) (Lemma24.exactVolume j p) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ hi hj => h (hi.2.2.symm.trans hj.2.2)
  rw [← measure_iUnion hd (fun k => measurableSet_finite_perimeter_innerVertices k p)]
  rw [← measure_univ (μ := boltzmann p)]
  apply (ae_mem_iff_measure_eq (MeasurableSet.iUnion (fun k =>
    measurableSet_finite_perimeter_innerVertices k p)).nullMeasurableSet).mp
  exact (BoltzmannProbability.ae_finite_perimeter p).mono fun T h =>
    mem_iUnion.mpr ⟨T.innerVertices, h.1, h.2, rfl⟩

private theorem sum_volumes {T U : Triangulation} [Finite U.Dart]
    {H : WithHoles T.toRootedMap} {J : WithHoles U.toRootedMap}
    (hH : H.Reachable) (hJ : J.Reachable)
    (hs : H.Same J) : U.innerVertices = H.innerVertices +
      ∑ i : Fin H.holes.length, (J.holes[i.val]?).elim 0 U.volumeInside := by
  let L := J.holes
  have hlen : L.length = H.holes.length := (same_hole_count hs).symm
  obtain ⟨R, hr⟩ := reachableRegions U J hJ
  rw [innerVertices_eq_add_sum hr (valid_of_reachable hJ),
    ← same_innerVertices reachableRegions hH hJ hs]
  congr 1
  change (L.map U.volumeInside).sum = _
  have hsum : (L.map U.volumeInside).sum = ∑ j : Fin L.length, U.volumeInside L[j] := by
    conv_lhs => rw [← List.ofFn_getElem (xs := L), List.map_ofFn, List.sum_ofFn]
    rfl
  rw [hsum, ← Fin.sum_congr' (fun j : Fin L.length => U.volumeInside L[j]) hlen.symm]
  apply Finset.sum_congr rfl
  intro i _
  have hi : i.val < L.length := hlen.symm ▸ i.isLt
  simp only [show J.holes[i.val]? = some L[i.val] from List.getElem?_eq_getElem hi,
    Option.elim_some]
  rfl

/-- If one distinguished filling has a uniform local mass bound on its exact-volume slices,
then the mass of completing the whole history to a specified volume is bounded by the same
constant times the history mass. The other holes are integrated out. -/
theorem exact_volume_with_designated_filling_le {T₀ : Triangulation}
    {H : WithHoles T₀.toRootedMap} (hH : H.Reachable) (μ : Measure Triangulation)
    (S : Set Triangulation) (J : (T : Triangulation) → WithHoles T.toRootedMap)
    (hJ : ∀ T ∈ S, (J T).Reachable ∧ H.Same (J T))
    (hprod : ∀ B : ℕ → Set Triangulation, (∀ j, MeasurableSet (B j)) →
      μ {T ∈ S | ∀ j c, (J T).holes[j]? = some c → ∃ U ∈ B j, T.IsFilling c U} =
        μ S * ∏ j : Fin H.holes.length, boltzmann H.holes[j].length (B j))
    (i : Fin H.holes.length) (B : Set Triangulation) (hB : MeasurableSet B)
    (k : ℕ) (K : ℝ≥0∞)
    (hK : ∀ a, boltzmann H.holes[i].length (Lemma24.exactVolume a H.holes[i].length ∩ B) ≤ K) :
    μ {T ∈ S | Finite T.Dart ∧ T.innerVertices = k ∧
          ∃ c U, (J T).holes[i.val]? = some c ∧ U ∈ B ∧ T.IsFilling c U} ≤ μ S * K := by
  classical
  let I := Fin H.holes.length
  let p (j : I) := H.holes[j].length
  let Y := {y : I → ℕ // ∑ j, y j = k - H.innerVertices}
  let write (y : Y) (j : ℕ) : Set Triangulation := if hj : j < H.holes.length then
    Lemma24.exactVolume (y.val ⟨j, hj⟩) (p ⟨j, hj⟩) ∩ (if j = i.val then B else univ)
    else univ
  let E (y : Y) : Set Triangulation := {T ∈ S | ∀ j c, (J T).holes[j]? = some c →
    ∃ U ∈ write y j, T.IsFilling c U}
  have hcover : {T ∈ S | Finite T.Dart ∧ T.innerVertices = k ∧
      ∃ c U, (J T).holes[i.val]? = some c ∧ U ∈ B ∧ T.IsFilling c U} ⊆ ⋃ y : Y, E y := by
    rintro T ⟨hTS, hfin, hn, c, U, hc, hUB, hfill⟩
    let : Finite T.Dart := hfin
    obtain ⟨hreach, hsame⟩ := hJ T hTS
    let y (j : I) : ℕ := ((J T).holes[j.val]?).elim 0 T.volumeInside
    have hy : ∑ j, y j = k - H.innerVertices := by
      have h := sum_volumes hH hreach hsame
      change T.innerVertices = H.innerVertices + ∑ j, y j at h
      omega
    refine mem_iUnion.mpr ⟨⟨y, hy⟩, hTS, ?_⟩
    intro j q hq
    have hj' := (List.getElem?_eq_some_iff.mp hq).choose
    have hj : j < H.holes.length := (same_hole_count hsame).symm ▸ hj'
    let a : I := ⟨j, hj⟩
    have hp : q.length = p a := by
      have h := congrArg (fun l : List ℕ => l[j]?) (same_perimeters hsame)
      simp only [List.getElem?_map, List.getElem?_eq_getElem hj, hq, Option.map_some,
        Option.some.injEq] at h
      exact h.symm
    obtain ⟨F, hF, hFp, hFv, hFfinite, hFiso⟩ :=
      exists_filling_unique reachableRegions hreach (List.mem_iff_getElem?.mpr ⟨j, hq⟩)
    refine ⟨F, ?_, hF⟩
    have hv : F.innerVertices = y a := by simpa only [y, a, hq, Option.elim_some] using hFv.symm
    simp only [write, dite_eq_left hj, mem_inter_iff]
    refine ⟨⟨hFfinite hfin, hFp.trans hp, hv⟩, ?_⟩
    split_ifs with hji
    · subst j
      have he : c = q := Option.some.inj (hc.symm.trans hq)
      exact (BoltzmannProbability.mem_iff_of_measurableSet hB ((hFiso U).mp (he ▸ hfill))).mpr hUB
    · exact mem_univ _
  have hw (y : Y) (j : ℕ) : MeasurableSet (write y j) := by
    unfold write
    split
    · apply (measurableSet_finite_perimeter_innerVertices _ _).inter
      split_ifs <;> first | exact hB | exact MeasurableSet.univ
    · exact MeasurableSet.univ
  let O := {j : I // j ≠ i}
  let ν := Measure.pi (fun j : O => fillingSizes (p j.val))
  have hp (j : I) : 1 ≤ p j := List.length_pos_iff.mpr
    ((valid_of_reachable hH).nonempty _ (List.getElem_mem j.isLt))
  let : ∀ j : O, IsProbabilityMeasure (fillingSizes (p j.val)) := fun j =>
    fillingSizes_probability _ (hp j.val)
  let project (y : Y) (j : O) := y.val j.val
  have hinj : Function.Injective project := by
    intro y y' hyy
    have hagree (j : I) (hj : j ≠ i) : y.val j = y'.val j := congrFun hyy ⟨j, hj⟩
    have hsum : ∑ j ∈ Finset.univ.erase i, y.val j = ∑ j ∈ Finset.univ.erase i, y'.val j :=
      Finset.sum_congr rfl (fun j hj => hagree j (Finset.ne_of_mem_erase hj))
    have hl := Finset.sum_erase_add Finset.univ y.val (Finset.mem_univ i)
    have hr := Finset.sum_erase_add Finset.univ y'.val (Finset.mem_univ i)
    rw [y.property, hsum] at hl
    rw [y'.property] at hr
    have hi := Nat.add_left_cancel (hl.trans hr.symm)
    apply Subtype.ext
    funext j
    by_cases hj : j = i
    · simpa only [hj] using hi
    · exact hagree j hj
  have hmass (y : Y) : μ (E y) ≤ (μ S * K) * ν {project y} := by
    rw [hprod (write y) (hw y), Measure.pi_singleton]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have hi : boltzmann (p i) (write y i.val) ≤ K := by
      simp only [write, dite_eq_left i.isLt]
      exact hK (y.val i)
    have ho : ∏ j ∈ Finset.univ.erase i, boltzmann (p j) (write y j.val) =
        ∏ j : O, fillingSizes (p j.val) {project y j} := by
      calc
        _ = ∏ j : O, boltzmann (p j.val) (write y j.val.val) :=
          Finset.prod_subtype (Finset.univ.erase i) (fun j => by simp)
            (fun j => boltzmann (p j) (write y j.val))
        _ = _ := by
          apply Finset.prod_congr rfl
          intro j _
          have hj : j.val.val ≠ i.val := fun h => j.property (Fin.ext h)
          simp only [write, dite_eq_left j.val.isLt, ite_eq_right hj, inter_univ,
            fillingSizes_singleton, project]
          rfl
    rw [ho]
    calc
      _ = (μ S * boltzmann (p i) (write y i.val)) *
          (∏ j : O, fillingSizes (p j.val) {project y j}) := by ac_rfl
      _ ≤ _ := by gcongr
  have hν : ∑' x : O → ℕ, ν {x} = 1 := by
    rw [← measure_iUnion (fun x y h => disjoint_singleton.mpr h)
      (fun x => measurableSet_singleton x)]
    rw [show (⋃ x : O → ℕ, {x}) = (univ : Set (O → ℕ)) by ext x; simp, measure_univ]
  calc
    _ ≤ μ (⋃ y : Y, E y) := measure_mono hcover
    _ ≤ ∑' y : Y, μ (E y) := measure_iUnion_le E
    _ ≤ ∑' y : Y, (μ S * K) * ν {project y} := ENNReal.tsum_le_tsum hmass
    _ ≤ (μ S * K) * ∑' x : O → ℕ, ν {x} := by
      rw [ENNReal.tsum_mul_left]
      gcongr
      exact ENNReal.tsum_comp_le_tsum_of_injective hinj (fun x => ν {x})
    _ = _ := by rw [hν, mul_one]

end StageB.LemmaG
end PlanarMapsGrowthFragmentations
