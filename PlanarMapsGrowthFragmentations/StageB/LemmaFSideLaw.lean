/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFFilling
public import PlanarMapsGrowthFragmentations.StageB.LemmaFInvariant

/-!
# The conditional law of a selected side filling
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open StatefulPeeling PeelingD2

/-- At a stateful reference history, the filling at one specified index is Boltzmann.
The fillings at the other indices, including the continuing hole, are unrestricted. -/
theorem boltzmann_side_on_history {σ : Type*} (P : Policy σ)
    (T : Triangulation) [Finite T.Dart] (n : ℕ)
    (hsteps : ∀ k < n, (P.selected (P.run T k).1 (P.run T k).2).isSome)
    (j : Fin (P.run T n).1.holes.length) {B : Set Triangulation} (hB : MeasurableSet B) :
    let S := {U : Triangulation | P.SameHistory T U n}
    boltzmann T.perimeter {U ∈ S | ∃ c t, (P.run U n).1.holes[j.val]? = some c ∧
        t ∈ B ∧ U.IsFilling c t} =
      boltzmann T.perimeter S * boltzmann (P.run T n).1.holes[j].length B := by
  classical
  dsimp only
  let restriction (i : ℕ) := if i = j.val then B else Set.univ
  have hm (i : ℕ) : MeasurableSet (restriction i) := by
    unfold restriction
    split
    · exact hB
    · exact MeasurableSet.univ
  have h := P.boltzmann_fillings_on_history T n hsteps restriction hm
  dsimp only at h
  have he : {U : Triangulation | P.SameHistory T U n ∧
        ∀ i c, (P.run U n).1.holes[i]? = some c → ∃ t ∈ restriction i, U.IsFilling c t} =
      {U : Triangulation | P.SameHistory T U n ∧
        ∃ c t, (P.run U n).1.holes[j.val]? = some c ∧ t ∈ B ∧ U.IsFilling c t} := by
    ext U
    refine and_congr_right (fun hs => ⟨?_, ?_⟩)
    · intro hall
      have hlen := same_hole_count (hs n le_rfl)
      have hj : j.val < (P.run U n).1.holes.length := hlen ▸ j.isLt
      have hh := List.getElem?_eq_getElem hj
      obtain ⟨t, hmem, hf⟩ := hall j.val _ hh
      exact ⟨_, t, hh, by simpa [restriction] using hmem, hf⟩
    · rintro ⟨d, t, hd, ht, hf⟩ i c hc
      by_cases hi : i = j.val
      · subst i
        have hdc : d = c := Option.some.inj (hd.symm.trans hc)
        exact ⟨t, by simpa [restriction] using ht, hdc ▸ hf⟩
      · obtain ⟨t', ht', _⟩ := exists_filling_unique reachableRegions (P.run_reachable U n)
          (List.mem_iff_getElem?.mpr ⟨_, hc⟩)
        exact ⟨t', by simp [restriction, hi], ht'⟩
  have hprod :
      (∏ i : Fin (P.run T n).1.holes.length,
        boltzmann (P.run T n).1.holes[i].length (restriction i.val)) =
        boltzmann (P.run T n).1.holes[j].length B := by
    rw [Finset.prod_eq_single j]
    · simp [restriction]
    · intro i _ hij
      have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hp := List.length_pos_iff.mpr ((valid_of_reachable (P.run_reachable T n)).nonempty
        _ (List.getElem_mem i.isLt))
      let _ := boltzmannProbability _ hp
      have he : restriction i.val = Set.univ := by simp [restriction, hv]
      rw [he, measure_univ]
    · simp
  simpa only [Set.mem_ofPred_eq, he, hprod] using h

/-- Once a side polygon in the target perimeter range is selected, the conditional
probability of a good filling is uniformly positive. -/
theorem boltzmann_good_side_on_history :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧
      ∀ {σ : Type*} (P : Policy σ) (T : Triangulation) [Finite T.Dart] (n : ℕ),
      (∀ k < n, (P.selected (P.run T k).1 (P.run T k).2).isSome) →
      ∀ (j : Fin (P.run T n).1.holes.length) {s : ℕ}, 1 ≤ s →
      s ^ 2 ≤ (P.run T n).1.holes[j].length →
      (P.run T n).1.holes[j].length ≤ 3 * s ^ 2 →
      let S := {U : Triangulation | P.SameHistory T U n}
      boltzmann T.perimeter S * ENNReal.ofReal c ≤
        boltzmann T.perimeter {U ∈ S | ∃ d t, (P.run U n).1.holes[j.val]? = some d ∧
          t ∈ goodFilling (P.run T n).1.holes[j].length s A ∧ U.IsFilling d t} := by
  obtain ⟨A, c, hA, hc, h⟩ := boltzmann_goodFilling
  refine ⟨A, c, hA, hc, fun {σ} P T _ n hsteps j {s} hs hlo hhi => ?_⟩
  dsimp only
  rw [boltzmann_side_on_history P T n hsteps j
    (measurableSet_goodFilling (P.run T n).1.holes[j].length s A)]
  gcongr
  exact h hs hlo hhi

end LemmaF
end PlanarMapsGrowthFragmentations
