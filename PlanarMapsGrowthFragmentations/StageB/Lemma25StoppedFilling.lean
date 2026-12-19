/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.FillingsAtStoppingTime

/-!
# The marginal law of one hole at a stopped history

On a stopped history, the index is deterministic and the other holes may be left unrestricted.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

open PeelingD2 WithHoles

/-- On a positive-mass stopped history the filling of a prescribed hole has the
Boltzmann law of that hole's perimeter. -/
theorem boltzmann_stoppedHole_marginal (A : PeelingAlgorithm) {p : ℕ} (hp : 1 ≤ p)
    {τ : Triangulation → WithTop ℕ} (hτ : IsStoppingTime A.filtration τ)
    (T₀ : Triangulation) (n : ℕ) (i : Fin (A.explore T₀ n).holes.length)
    (B : Set Triangulation) (hB : MeasurableSet B) :
    let S := {T | τ T ≠ ⊤ ∧ (A.explore T₀ n).Same (A.exploreAt T (τ T))}
    0 < boltzmann p S →
      boltzmann p {T ∈ S | ∀ c, (A.exploreAt T (τ T)).holes[i.val]? = some c →
        ∃ U ∈ B, T.IsFilling c U} =
        boltzmann p S * boltzmann (A.explore T₀ n).holes[i].length B := by
  classical
  intro S hS
  let C (j : ℕ) := if j = i.val then B else Set.univ
  have hC (j : ℕ) : MeasurableSet (C j) := by
    by_cases h : j = i.val <;> simp [C, h, hB]
  have h := MartingaleNode.fillingsAtStoppingTime_proof A p hp τ hτ T₀ n hS C hC
  change boltzmann p {T ∈ S | ∀ j c,
      (A.exploreAt T (τ T)).holes[j]? = some c → ∃ U ∈ C j, T.IsFilling c U} =
      boltzmann p S * ∏ j : Fin (A.explore T₀ n).holes.length,
        boltzmann (A.explore T₀ n).holes[j].length (C j) at h
  have hset : {T ∈ S | ∀ j c,
      (A.exploreAt T (τ T)).holes[j]? = some c → ∃ U ∈ C j, T.IsFilling c U} =
      {T ∈ S | ∀ c, (A.exploreAt T (τ T)).holes[i.val]? = some c →
        ∃ U ∈ B, T.IsFilling c U} := by
    ext T
    apply and_congr_right
    intro _
    refine ⟨fun hAll c hc => by simpa [C] using hAll i.val c hc, fun hOne j c hc => ?_⟩
    by_cases hj : j = i.val
    · subst j
      simpa [C] using hOne c hc
    · have hreach : (A.exploreAt T (τ T)).Reachable :=
        explore_reachable A T ((τ T).untopD 0)
      have hd : c ∈ (A.exploreAt T (τ T)).holes :=
        List.mem_iff_getElem?.mpr ⟨j, hc⟩
      obtain ⟨U, hU, _⟩ := exists_filling_unique reachableRegions hreach hd
      exact ⟨U, by simp [C, hj], hU⟩
  have hprod : (∏ j : Fin (A.explore T₀ n).holes.length,
      boltzmann (A.explore T₀ n).holes[j].length (C j)) =
      boltzmann (A.explore T₀ n).holes[i].length B := by
    rw [Finset.prod_eq_single i]
    · simp [C]
    · intro j _ hj
      have hji : j.val ≠ i.val := fun hEq => hj (Fin.ext hEq)
      have hpj : 1 ≤ (A.explore T₀ n).holes[j].length :=
        List.length_pos_iff.mpr ((valid_of_reachable (explore_reachable A T₀ n)).nonempty _
          (List.getElem_mem j.isLt))
      let := boltzmannProbability _ hpj
      simp [C, hji]
    · simp
  rwa [hset, hprod] at h

end Lemma25Node
end PlanarMapsGrowthFragmentations
