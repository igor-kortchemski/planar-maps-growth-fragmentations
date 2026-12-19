/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import PlanarMapsGrowthFragmentations.StageB.LemmaE1Fillings
public import PlanarMapsGrowthFragmentations.Results.FillingsAtStoppingTime

/-!
# Exact volume on peeling histories

On a history of a finite peeling, the remaining volume is the sum of the ordered independent
inner volumes. The identity also applies to a finite representative of a stopped class.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace StageB
namespace LemmaE1
open PeelingD2 Proposition3Finite

/-- The finite triangulations of a fixed perimeter and exact inner volume. -/
def exactVolume (p k : ℕ) : Set Triangulation :=
  {T | Finite T.Dart ∧ T.perimeter = p ∧ T.innerVertices = k}

theorem measurableSet_exactVolume (p k : ℕ) : MeasurableSet (exactVolume p k) :=
  measurableSet_finite_perimeter_innerVertices k p

private noncomputable def volumeVector (A : PeelingAlgorithm) (n : ℕ) (T : Triangulation)
    (j : ℕ) : ℕ := ((A.explore T n).holes[j]?).elim 0 T.volumeInside

private lemma sum_volumeVector (A : PeelingAlgorithm) (n : ℕ) (T U : Triangulation)
    [Finite U.Dart] (hS : (A.explore T n).Same (A.explore U n)) :
    U.innerVertices = (A.explore T n).innerVertices +
      ∑ j : Fin (A.explore T n).holes.length, volumeVector A n U j := by
  let L := (A.explore U n).holes
  have hlen : L.length = (A.explore T n).holes.length := (same_hole_count hS).symm
  have hu := explore_reachable A U n
  obtain ⟨R, hR⟩ := reachableRegions U _ hu
  rw [innerVertices_eq_add_sum hR (valid_of_reachable hu),
    ← same_innerVertices reachableRegions (explore_reachable A T n) hu hS]
  congr 1
  change (L.map U.volumeInside).sum = _
  have hsum : (L.map U.volumeInside).sum = ∑ j : Fin L.length, U.volumeInside L[j] := by
    conv_lhs => rw [← List.ofFn_getElem (xs := L), List.map_ofFn, List.sum_ofFn]
    rfl
  rw [hsum, ← Fin.sum_congr' (fun j : Fin L.length => U.volumeInside L[j]) hlen.symm]
  apply Finset.sum_congr rfl
  intro i _
  have hi : i.val < L.length := hlen.symm ▸ i.isLt
  simp only [volumeVector, show (A.explore U n).holes[i.val]? = some L[i.val] from
    List.getElem?_eq_getElem hi, Option.elim_some]
  rfl

/-- On a deterministic-time history class the exact-volume mass is the history mass times the
product-law probability of the corresponding sum. -/
theorem boltzmann_history_exactVolume (A : PeelingAlgorithm) (n : ℕ) (T : Triangulation)
    (k : ℕ) (hk : (A.explore T n).innerVertices ≤ k) :
    let H := A.explore T n
    let S := {U | H.Same (A.explore U n)}
    let p (i : Fin H.holes.length) := H.holes[i].length
    boltzmann T.perimeter (S ∩ exactVolume T.perimeter k) =
      boltzmann T.perimeter S * (Measure.pi (fun i => innerVolumeLaw (p i)))
        {y | ∑ i, y i = k - H.innerVertices} := by
  classical
  let H := A.explore T n
  let S := {U | H.Same (A.explore U n)}
  let I := Fin H.holes.length
  let p (i : I) := H.holes[i].length
  let μ := boltzmann T.perimeter
  let ν := Measure.pi (fun i => innerVolumeLaw (p i))
  have hpos (i : I) : 1 ≤ p i :=
    List.length_pos_iff.mpr ((valid_of_reachable (explore_reachable A T n)).nonempty _
      (List.getElem_mem i.isLt))
  let : ∀ i, Fact (1 ≤ p i) := fun i => ⟨hpos i⟩
  let B (y : I → ℕ) (j : ℕ) : Set Triangulation :=
    if h : j < H.holes.length then exactVolume (p ⟨j, h⟩) (y ⟨j, h⟩) else univ
  let E (y : I → ℕ) := fillingEvent A n H (B y)
  have hB (y : I → ℕ) (j : ℕ) : MeasurableSet (B y j) := by
    unfold B
    split
    · exact measurableSet_exactVolume _ _
    · exact MeasurableSet.univ
  have hmass (y : I → ℕ) : μ (E y) = μ S * ν {y} := by
    change boltzmann T.perimeter (fillingEvent A n H (B y)) = _
    rw [(proposition3_finite reachableRegions A T n).2 (B y) (hB y), Measure.pi_singleton]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    let j : I := i
    change boltzmann (p j) (B y j.val) = innerVolumeLaw (p j) {y j}
    dsimp only [B]
    rw [dite_eq_left j.isLt, innerVolumeLaw_apply_singleton _ _ (hpos j)]
    exact boltzmann_volume_eq (y j) (p j) (hpos j)
  have he (y : I → ℕ) :
      E y =ᵐ[μ] {U ∈ S | ∀ i : I, volumeVector A n U i = y i} := by
    filter_upwards [BoltzmannProbability.ae_finite_perimeter T.perimeter] with U hU
    let : Finite U.Dart := hU.1
    apply propext
    change (H.Same (A.explore U n) ∧ _) ↔ (H.Same (A.explore U n) ∧ _)
    apply and_congr_right
    intro hS
    have hu := explore_reachable A U n
    have hl := same_hole_count hS
    have hlength (i : I) (c : List U.Dart) (hc : (A.explore U n).holes[i.val]? = some c) :
        c.length = p i := by
      have hh := congrArg (fun l : List ℕ => l[i.val]?) (same_perimeters hS)
      simp only [List.getElem?_map, List.getElem?_eq_getElem i.isLt, hc, Option.map_some,
        Option.some.injEq] at hh
      exact hh.symm
    constructor
    · intro hfill i
      have hi : i.val < (A.explore U n).holes.length := hl ▸ i.isLt
      let c := (A.explore U n).holes[i.val]
      have hc : (A.explore U n).holes[i.val]? = some c := List.getElem?_eq_getElem hi
      obtain ⟨t, ht, hct⟩ := hfill i.val c hc
      have ht' : t ∈ exactVolume (p i) (y i) := by simpa only [B, dite_eq_left i.isLt] using ht
      obtain ⟨R, hR⟩ := reachableRegions U _ hu
      have henc := hR.encloses (valid_of_reachable hu).external (List.getElem_mem hi)
      simp only [volumeVector, hc, Option.elim_some]
      exact (volumeInside_eq henc hct).trans ht'.2.2
    · intro hvol j c hc
      have hj' : j < (A.explore U n).holes.length :=
        List.getElem?_eq_some_iff.mp hc |>.choose
      have hj : j < H.holes.length := hl.symm ▸ hj'
      let i : I := ⟨j, hj⟩
      obtain ⟨t, ht, htper, htv, htfin, _⟩ :=
        exists_filling_unique reachableRegions hu (List.mem_iff_getElem?.mpr ⟨j, hc⟩)
      have hv := hvol i
      change ((A.explore U n).holes[j]?).elim 0 U.volumeInside = y i at hv
      simp only [hc, Option.elim_some] at hv
      refine ⟨t, ?_, ht⟩
      simpa only [B, dite_eq_left hj] using
        (show t ∈ exactVolume (p i) (y i) from
          ⟨htfin hU.1, htper.trans (hlength i c hc), htv.symm.trans hv⟩)
  let Y := {y : I → ℕ // ∑ i, y i = k - H.innerVertices}
  have hE (y : Y) : NullMeasurableSet {U ∈ S | ∀ i : I, volumeVector A n U i = y.val i} μ :=
    (nullMeasurableSet_fillingEvent T.perimeter A T n (B y.val)).congr (he y.val)
  have hd : Pairwise (fun y z : Y => Disjoint
      {U ∈ S | ∀ i : I, volumeVector A n U i = y.val i}
      {U ∈ S | ∀ i : I, volumeVector A n U i = z.val i}) := by
    intro y z hyz
    apply Set.disjoint_left.mpr
    intro U hy hz
    exact hyz (Subtype.ext (funext fun i => (hy.2 i).symm.trans (hz.2 i)))
  have hsplit : S ∩ exactVolume T.perimeter k =ᵐ[μ]
      ⋃ y : Y, {U ∈ S | ∀ i : I, volumeVector A n U i = y.val i} := by
    filter_upwards [BoltzmannProbability.ae_finite_perimeter T.perimeter] with U hU
    let : Finite U.Dart := hU.1
    apply propext
    constructor
    · rintro ⟨hS, _, _, hV⟩
      have hsum := sum_volumeVector A n T U hS
      rw [hV] at hsum
      have heq : (∑ i : I, volumeVector A n U i) = k - H.innerVertices := by
        rw [hsum, Nat.add_sub_cancel_left]
      let y : Y := ⟨fun i => volumeVector A n U i, heq⟩
      exact mem_iUnion.mpr ⟨y, hS, fun _ => rfl⟩
    · intro h
      obtain ⟨y, hS, hvol⟩ := mem_iUnion.mp h
      refine ⟨hS, hU.1, hU.2, ?_⟩
      rw [sum_volumeVector A n T U hS, Finset.sum_congr rfl (fun i _ => hvol i), y.property]
      exact Nat.add_sub_of_le hk
  have hset : {y : I → ℕ | ∑ i, y i = k - H.innerVertices} = ⋃ y : Y, {y.val} := by
    ext y
    constructor
    · intro hy
      exact mem_iUnion.mpr ⟨⟨y, hy⟩, rfl⟩
    · intro hy
      obtain ⟨z, hz⟩ := mem_iUnion.mp hy
      rw [mem_singleton_iff.mp hz]
      exact z.property
  have hdisj : Pairwise (fun y z : Y => Disjoint ({y.val} : Set (I → ℕ)) {z.val}) := by
    intro y z hyz
    exact disjoint_singleton.mpr (fun h => hyz (Subtype.ext h))
  change μ (S ∩ exactVolume T.perimeter k) =
    μ S * ν {y | ∑ i, y i = k - H.innerVertices}
  rw [measure_congr hsplit, measure_iUnion₀ (fun _ _ h => (hd h).aedisjoint) hE, hset,
    measure_iUnion hdisj (fun _ => measurableSet_singleton _), ← ENNReal.tsum_mul_left]
  exact tsum_congr fun y => (measure_congr (he y.val).symm).trans (hmass y.val)

end LemmaE1
end StageB
end PlanarMapsGrowthFragmentations
