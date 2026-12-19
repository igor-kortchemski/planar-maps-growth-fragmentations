/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition3FiniteHistories
public import PlanarMapsGrowthFragmentations.Peeling.ReachableRegions

/-!
# History classes and adapted observables
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace MartingaleNode

open PeelingD2 WithHoles

/-- An event of the exploration filtration is determined by the current state. -/
theorem mem_of_history (A : PeelingAlgorithm) {n : ℕ} {S : Set Triangulation}
    (hS : MeasurableSet[A.filtration n] S) {T U : Triangulation}
    (h : (A.explore T n).Same (A.explore U n)) : T ∈ S ↔ U ∈ S :=
  hS.2 _ _ (explore_same_of_le reachableRegions A h)

/-- The current history determines the original perimeter. -/
theorem perimeter_eq_of_history (A : PeelingAlgorithm) {n : ℕ} {T U : Triangulation}
    (h : (A.explore T n).Same (A.explore U n)) : T.perimeter = U.perimeter :=
  (Proposition3Finite.start_same_iff T U).mp
    (explore_same_of_le reachableRegions A h 0 (Nat.zero_le _))

/-- Every realized history has a finite representative of the same perimeter. -/
theorem exists_finite_history (A : PeelingAlgorithm) (n : ℕ) (T : Triangulation) :
    ∃ U : Proposition3Finite.FinitePolygon T.perimeter,
      (A.explore T n).Same (A.explore U.val n) := by
  let S := {U : Triangulation | (A.explore T n).Same (A.explore U n)}
  have hm : 0 < boltzmann T.perimeter S := by
    rw [(Proposition3Finite.proposition3_finite reachableRegions A T n).1]
    apply ENNReal.ofReal_pos.mpr
    unfold boltzmannWeight
    have hw : 0 < criticalWeight := by unfold criticalWeight; positivity
    apply mul_pos (div_pos (pow_pos hw _) (Proposition3Finite.Z_pos T.perimeter_pos))
    apply List.prod_pos
    intro w hw
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
    exact Proposition3Finite.Z_pos
      (List.length_pos_iff.mpr ((valid_of_reachable (explore_reachable A T n)).nonempty c hc))
  by_contra! h
  have he : ∀ᵐ U ∂boltzmann T.perimeter, U ∉ S :=
    (BoltzmannProbability.ae_finite_perimeter T.perimeter).mono fun U hU hS =>
      h ⟨U, hU⟩ hS
  exact hm.ne' (by simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp he)

private abbrev History (A : PeelingAlgorithm) (n : ℕ) :=
  Σ p : ℕ, Proposition3Finite.FiniteHistory A n p

private noncomputable def representative {A : PeelingAlgorithm} {n : ℕ}
    (x : History A n) : Triangulation := (Quotient.out x.2).val

private theorem exists_representative (A : PeelingAlgorithm) (n : ℕ) (T : Triangulation) :
    ∃ x : History A n, (A.explore (representative x) n).Same (A.explore T n) := by
  obtain ⟨U, hU⟩ := exists_finite_history A n T
  let x : History A n := ⟨T.perimeter, Quotient.mk _ U⟩
  have hx : (A.explore (representative x) n).Same (A.explore U.val n) :=
    Quotient.exact (Quotient.out_eq x.2)
  exact ⟨x, same_trans (valid_of_reachable (explore_reachable A _ _)) hx
    (same_symm (valid_of_reachable (explore_reachable A _ _))
      (valid_of_reachable (explore_reachable A _ _)) hU)⟩

/-- Every set saturated by time-n history is a countable union of history classes. -/
theorem eq_iUnion_history (A : PeelingAlgorithm) (n : ℕ) (S : Set Triangulation)
    (hS : ∀ T U, (A.explore T n).Same (A.explore U n) → (T ∈ S ↔ U ∈ S)) :
    ∃ (I : Type 1) (_ : Countable I) (R : I → Triangulation),
      S = ⋃ i, {U : Triangulation | (A.explore (R i) n).Same (A.explore U n)} := by
  let I := {x : History A n // representative x ∈ S}
  refine ⟨I, inferInstance, fun i => representative i.val, ?_⟩
  ext T
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · intro hT
    obtain ⟨x, hx⟩ := exists_representative A n T
    exact ⟨⟨x, (hS _ _ hx).mpr hT⟩, hx⟩
  · rintro ⟨i, hi⟩
    exact (hS _ _ hi).mp i.property

/-- Each event in the exploration filtration is a countable union of current history classes. -/
theorem filtration_eq_iUnion_history (A : PeelingAlgorithm) (n : ℕ) {S : Set Triangulation}
    (hS : MeasurableSet[A.filtration n] S) :
    ∃ (I : Type 1) (_ : Countable I) (R : I → Triangulation),
      S = ⋃ i, {U : Triangulation | (A.explore (R i) n).Same (A.explore U n)} :=
  eq_iUnion_history A n S fun _ _ h => mem_of_history A hS h

/-- A measurable history class is an event of the exploration filtration. -/
theorem measurableSet_filtration_history
    (hmeas : ∀ (A : PeelingAlgorithm) (T₀ : Triangulation) (n : ℕ),
      MeasurableSet {T : Triangulation | (A.explore T₀ n).Same (A.explore T n)})
    (A : PeelingAlgorithm) (n : ℕ) (T₀ : Triangulation) :
    MeasurableSet[A.filtration n] {T : Triangulation | (A.explore T₀ n).Same (A.explore T n)} := by
  refine ⟨hmeas A T₀ n, fun T U h => ?_⟩
  have hTU := h n le_rfl
  have hv := valid_of_reachable (explore_reachable A T₀ n)
  exact ⟨fun hT => same_trans hv hT hTU,
    fun hU => same_trans hv hU (same_symm
      (valid_of_reachable (explore_reachable A T n))
      (valid_of_reachable (explore_reachable A U n)) hTU)⟩

/-- Every function of the current history is strongly measurable in the current filtration. -/
theorem stronglyMeasurable_history
    (hmeas : ∀ (A : PeelingAlgorithm) (T₀ : Triangulation) (n : ℕ),
      MeasurableSet {T : Triangulation | (A.explore T₀ n).Same (A.explore T n)})
    (A : PeelingAlgorithm) (n : ℕ) {E : Type*} [TopologicalSpace E] {F : Triangulation → E}
    (hF : ∀ T U, (A.explore T n).Same (A.explore U n) → F T = F U) :
    StronglyMeasurable[A.filtration n] F := by
  let R := Set.range F
  have hR : R.Countable := by
    apply (Set.countable_range (fun x : History A n => F (representative x))).mono
    rintro _ ⟨T, rfl⟩
    obtain ⟨x, hx⟩ := exists_representative A n T
    exact ⟨x, hF _ _ hx⟩
  let : Countable R := hR.to_subtype
  let : MeasurableSpace R := ⊤
  let : MeasurableSingletonClass R := ⟨fun _ => trivial⟩
  let : MeasurableSpace Triangulation := A.filtration n
  let g (T : Triangulation) : R := ⟨F T, Set.mem_range_self T⟩
  have hg : Measurable g := by
    intro s _
    obtain ⟨I, hI, U, he⟩ := eq_iUnion_history A n (g ⁻¹' s)
      (fun T U h => by
        have hgEq : g T = g U := Subtype.ext (hF T U h)
        simp only [Set.mem_preimage, hgEq])
    rw [he]
    exact MeasurableSet.iUnion fun i => measurableSet_filtration_history hmeas A n (U i)
  exact (StronglyMeasurable.of_discrete (f := (Subtype.val : R → E))).comp_measurable hg

/-- Isomorphic time-n histories have equal cycle weights. -/
theorem M_eq (A : PeelingAlgorithm) {n : ℕ} {T U : Triangulation}
    (h : (A.explore T n).Same (A.explore U n)) : A.M n T = A.M n U := by
  simpa only [PeelingAlgorithm.M, List.map_map, Function.comp_def] using
    congrArg (fun l : List ℕ => (l.map cycleWeight).sum) (same_perimeters h)

/-- Isomorphic time-n histories have equal volume weights. -/
theorem V_eq (A : PeelingAlgorithm) {n : ℕ} {T U : Triangulation}
    (h : (A.explore T n).Same (A.explore U n)) : A.V n T = A.V n U := by
  unfold PeelingAlgorithm.V
  rw [same_innerVertices reachableRegions (explore_reachable A T n) (explore_reachable A U n) h]
  congr 1
  simpa only [List.map_map, Function.comp_def] using
    congrArg (fun l : List ℕ => (l.map volumeWeight).sum) (same_perimeters h)

/-- The cycle process is strongly adapted. -/
theorem stronglyAdapted_M
    (hmeas : ∀ (A : PeelingAlgorithm) (T₀ : Triangulation) (n : ℕ),
      MeasurableSet {T : Triangulation | (A.explore T₀ n).Same (A.explore T n)})
    (A : PeelingAlgorithm) : StronglyAdapted A.filtration A.M :=
  fun n => stronglyMeasurable_history hmeas A n fun _ _ => M_eq A

/-- The volume process is strongly adapted. -/
theorem stronglyAdapted_V
    (hmeas : ∀ (A : PeelingAlgorithm) (T₀ : Triangulation) (n : ℕ),
      MeasurableSet {T : Triangulation | (A.explore T₀ n).Same (A.explore T n)})
    (A : PeelingAlgorithm) : StronglyAdapted A.filtration A.V :=
  fun n => stronglyMeasurable_history hmeas A n fun _ _ => V_eq A

end MartingaleNode
end PlanarMapsGrowthFragmentations
