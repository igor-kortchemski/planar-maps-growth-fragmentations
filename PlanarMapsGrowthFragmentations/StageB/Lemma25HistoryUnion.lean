/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.Lemma25StatefulFilling

/-!
# Joining successful stopped-history classes

A countable disjoint union of successful histories preserves the selected filling
law, because every history contributes the same second marginal.
-/

@[expose] public section

open MeasureTheory Set
open scoped Classical ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

open PeelingD2

/-- A measurable piece on which the selected hole is fresh and the exploration has
already met the volume threshold. -/
structure SuccessPiece (p : ℕ) where
  event : Set Triangulation
  cycle : (T : Triangulation) → List T.Dart
  measurable_event : MeasurableSet event
  threshold : event ⊆ monogonThreshold (p ^ 2)
  encloses : ∀ T ∈ event, (cycle T).length = p ∧ Encloses T.toRootedMap (cycle T) ∧
    ∃ U, T.IsFilling (cycle T) U
  law : ∀ B : Set Triangulation, MeasurableSet B →
    MeasurableSet {T ∈ event | ∃ U ∈ B, T.IsFilling (cycle T) U} ∧
      boltzmann 1 {T ∈ event | ∃ U ∈ B, T.IsFilling (cycle T) U} =
        boltzmann 1 event * boltzmann p B

namespace SuccessPiece

/-- Assemble the selected filling on a countable union of disjoint success pieces. -/
noncomputable def iUnion {ι : Type*} [Countable ι] {p : ℕ} (H : ι → SuccessPiece p)
    (hd : Pairwise fun i j => Disjoint (H i).event (H j).event) : SuccessPiece p := by
  let E := ⋃ i, (H i).event
  let g (T : Triangulation) : List T.Dart :=
    if h : T ∈ E then (H (Set.mem_iUnion.mp h).choose).cycle T else []
  have hcycle {T : Triangulation} {i : ι} (hT : T ∈ (H i).event) :
      g T = (H i).cycle T := by
    have h : T ∈ E := Set.mem_iUnion.mpr ⟨i, hT⟩
    have hw := (Set.mem_iUnion.mp h).choose_spec
    have he : (Set.mem_iUnion.mp h).choose = i := by
      by_contra hn
      exact Set.disjoint_left.mp (hd hn) hw hT
    dsimp [g]
    rw [dite_eq_left h, he]
  refine ⟨E, g, MeasurableSet.iUnion (fun i => (H i).measurable_event), ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hT
    exact (H i).threshold hi
  · intro T hT
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hT
    rw [hcycle hi]
    exact (H i).encloses T hi
  · intro B hB
    let F (i : ι) := {T ∈ (H i).event | ∃ U ∈ B, T.IsFilling ((H i).cycle T) U}
    have he : {T ∈ E | ∃ U ∈ B, T.IsFilling (g T) U} = ⋃ i, F i := by
      ext T
      constructor
      · rintro ⟨ht, hf⟩
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht
        rw [hcycle hi] at hf
        exact Set.mem_iUnion.mpr ⟨i, hi, hf⟩
      · intro ht
        obtain ⟨i, hi, hf⟩ := Set.mem_iUnion.mp ht
        rw [← hcycle hi] at hf
        exact ⟨Set.mem_iUnion.mpr ⟨i, hi⟩, hf⟩
    have hF (i : ι) : MeasurableSet (F i) := ((H i).law B hB).1
    have hdF : Pairwise fun i j => Disjoint (F i) (F j) :=
      fun _ _ h => (hd h).mono (by exact fun _ ht => ht.1) (by exact fun _ ht => ht.1)
    rw [he]
    refine ⟨MeasurableSet.iUnion hF, ?_⟩
    rw [measure_iUnion hdF hF]
    change _ = boltzmann 1 (⋃ i, (H i).event) * boltzmann p B
    rw [measure_iUnion hd (fun i => (H i).measurable_event), ← ENNReal.tsum_mul_right]
    exact tsum_congr fun i => ((H i).law B hB).2

end SuccessPiece

/-- A stateful history becomes a success piece when its revealed volume and
selected perimeter pass the two terminal tests. -/
noncomputable def successPiece_of_stateful_history {σ : Type*} (P : StatefulPeeling.Policy σ)
    (T₀ : Triangulation) [Finite T₀.Dart] (hp : T₀.perimeter = 1) (n : ℕ)
    (hsteps : ∀ j < n, (P.selected (P.run T₀ j).1 (P.run T₀ j).2).isSome)
    (i : Fin (P.run T₀ n).1.holes.length) (p : ℕ) (hi : (P.run T₀ n).1.holes[i].length = p)
    (hv : p ^ 2 ≤ (P.run T₀ n).1.innerVertices) : SuccessPiece p := by
  obtain ⟨hm, ht, hc, hl⟩ := stateful_history_success_piece P T₀ hp n hsteps i p hi hv
  exact ⟨finiteMonogonHistory P T₀ n, historyCycle P n i, hm, ht, hc, hl⟩

end Lemma25Node
end PlanarMapsGrowthFragmentations
