/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.Cost
public import PlanarMapsGrowthFragmentations.StageB.LemmaH2History

/-!
# Realizing an ordered successor of a marked peeling history
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace LemmaH2

open PeelingD2 Proposition3Finite Proposition3Infinite WithHoles

/-- Changing the representative of a history preserves its marked cylinders. -/
theorem marked_filling_congr (A : PeelingAlgorithm) {T V : Triangulation} {n : ℕ}
    (h : (A.explore T n).Same (A.explore V n))
    {i : Fin (A.explore T n).holes.length} {j : Fin (A.explore V n).holes.length}
    (hij : i.val = j.val) (B : ℕ → Set Triangulation) :
    markedFillingEvent A T n i B = markedFillingEvent A V n j B := by
  ext W
  have ht := valid_of_reachable (explore_reachable A T n)
  have hv := valid_of_reachable (explore_reachable A V n)
  have hh : (A.explore T n).Same (A.explore W n) ↔ (A.explore V n).Same (A.explore W n) :=
    ⟨fun hW => same_trans hv (same_symm ht hv h) hW, fun hW => same_trans ht h hW⟩
  simp only [markedFillingEvent, fillingEvent, mem_ofPred_eq, hh, hij]

/-- Every positive peel outcome with a specified marked child is realized by a marked
successor cylinder with the exact ordered transition probability. -/
theorem exists_marked_successor (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ)
    (i : Fin (A.explore T n).holes.length)
    {k : ℕ} (hk : k < (A.explore T n).holes[i].length)
    (hn : A.next T (A.explore T n) = some ((A.explore T n).holes[i][k]))
    (e : Event) (he : 0 < boltzmann (A.explore T n).holes[i].length
      (outcomeEvent (A.explore T n).holes[i].length k e))
    (l : Fin (replacementPerimeters (A.explore T n).holes[i].length e).length)
    (U : ℕ → Measure Triangulation) (hU : ∀ p, 1 ≤ p → IsUIPT p (U p)) :
    let q := (A.explore T n).holes[i].length
    let y := (replacementPerimeters q e)[l]
    let S := markedFillingEvent A T n i (fun _ => univ)
    ∃ V : Triangulation, Finite V.Dart ∧ V.perimeter = T.perimeter ∧
      (A.explore T n).Same (A.explore V n) ∧
      A.costPairs V (n + 1) = stepPairs i.val e (A.costPairs T n) ∧
      ∃ j : Fin (A.explore V (n + 1)).holes.length,
        j.val = i.val + l.val ∧ (A.explore V (n + 1)).holes[j].length = y ∧
        ∀ B : ℕ → Set Triangulation, markedFillingEvent A V (n + 1) j B ⊆ S ∧
          U T.perimeter (markedFillingEvent A V (n + 1) j (fun _ => univ)) =
            U T.perimeter S * ENNReal.ofReal
              (eventWeight q e * (cycleWeight y / cycleWeight q)) := by
  intro q y S
  obtain ⟨V, hfin, hp, hpre, c, hc, hk', hn', he'⟩ :=
    exists_algorithm_outcome A T n i hk hn e he
  let i' : Fin (A.explore V n).holes.length := Fin.cast (same_hole_count hpre) i
  have hc' : (A.explore V n).holes[i'] = c := by
    have hi : i.val < (A.explore V n).holes.length := i'.isLt
    rw [List.getElem?_eq_getElem hi] at hc
    exact Option.some.inj hc
  have hq : c.length = q := by
    obtain ⟨f, hf⟩ := hpre
    have hm := congrArg (fun z : List (List V.Dart) => z[i.val]?) hf.holes
    rw [hc, List.getElem?_map, List.getElem?_eq_getElem i.isLt, Option.map_some,
      Option.some.injEq] at hm
    rw [hm, List.length_map]
    rfl
  let L := (A.explore V n).holes.take i.val
  let R := (A.explore V n).holes.drop (i.val + 1)
  have hi : i.val < (A.explore V n).holes.length := i'.isLt
  have hL : L.length = i.val := by simp [L, Nat.min_eq_left hi.le]
  have hh : (A.explore V n).holes = L ++ c :: R := by
    have h := List.take_append_drop i.val (A.explore V n).holes
    have hic : (A.explore V n).holes[i.val]'hi = c := hc'
    rw [List.drop_eq_getElem_cons hi, hic] at h
    exact h.symm
  let children := peelHole c[k] (after c[k] c)
  have hchildren : children.map List.length = replacementPerimeters q e := by
    exact (replacement_perimeters V.toRootedMap (List.getElem_mem hk') e he').trans
      (by rw [hq])
  have hl : l.val < children.length := by
    have heq : children.length = (replacementPerimeters q e).length :=
      (List.length_map _).symm.trans (congrArg List.length hchildren)
    rw [heq]
    exact l.isLt
  have hholes : (A.explore V (n + 1)).holes = L ++ children ++ R := by
    obtain ⟨_, hR⟩ := reachableRegions V _ (explore_reachable A V n)
    exact (congrArg (fun H : WithHoles V.toRootedMap => H.holes)
      (explore_succ_of_next A V n hn')).trans (peel_holes_append hR hh (List.getElem_mem hk'))
  have hj : L.length + l.val < (A.explore V (n + 1)).holes.length := by
    rw [hholes]
    simp only [List.length_append]
    omega
  let j : Fin (A.explore V (n + 1)).holes.length := ⟨L.length + l.val, hj⟩
  have hy : (A.explore V (n + 1)).holes[j].length = y := by
    have hh' : (A.explore V (n + 1)).holes[j.val]? = children[l.val]? := by
      change (A.explore V (n + 1)).holes[L.length + l.val]? = _
      rw [hholes, List.append_assoc, List.getElem?_append_right (by omega)]
      rw [show L.length + l.val - L.length = l.val by omega, List.getElem?_append_left hl]
    rw [List.getElem?_eq_getElem j.isLt, List.getElem?_eq_getElem hl] at hh'
    have hlen := congrArg (fun z : List ℕ => z[l.val]?) hchildren
    rw [List.getElem?_map, List.getElem?_eq_getElem hl, List.getElem?_eq_getElem l.isLt,
      Option.map_some, Option.some.injEq] at hlen
    exact (congrArg List.length (Option.some.inj hh')).trans hlen
  have hS : markedFillingEvent A V n i' (fun _ => univ) = S :=
    (marked_filling_congr A hpre (i := i) (j := i') rfl _).symm
  have hn'' : A.next V (A.explore V n) = some c[k] := hn'
  have hstep : A.costPairs V (n + 1) = stepPairs i.val e (A.costPairs T n) := by
    obtain ⟨_, hR⟩ := reachableRegions V _ (explore_reachable A V n)
    have hmem : c ∈ (A.explore V n).holes := List.mem_of_getElem? hc
    rw [costs_succ reachableRegions hn'', peeledIndex_eq hR hh (List.getElem_mem hk'),
      hL, peeledEvent_eq hR hmem (List.getElem_mem hk'), he',
      ← costPairs_eq_of_same reachableRegions hpre]
  refine ⟨V, hfin, hp, hpre, hstep, j, by dsimp [j]; rw [hL], hy, fun B => ⟨?_, ?_⟩⟩
  · rw [← hS]
    apply marked_filling_succ_subset A V n i' j (d := c[k])
    · rw [hc']
      exact List.getElem_mem hk'
    · exact hn''
    · simpa only [hc'] using hh
    · dsimp [j]
      omega
    · rw [hc']
      change L.length + l.val < L.length + children.length
      omega
  · have h := marked_filling_succ A V n i' j (d := c[k])
        (by rw [hc']; exact List.getElem_mem hk') hn'' U hU
    simpa only [hp, hS, hc', he', hq, hy] using h

end LemmaH2
end PlanarMapsGrowthFragmentations
