/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.Lemma25Descent
public import PlanarMapsGrowthFragmentations.StageB.Lemma25PeelFilling

/-!
# Completing the selected daughter
-/

@[expose] public section

open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

open PeelingD2 WithHoles StatefulPeeling Proposition3Finite

private def firstHole : Policy Unit where
  initial _ := ()
  choose _ _ := some (0, 0)
  update _ _ _ _ := ()

private theorem firstHole_choice {t : Triangulation} {k : ℕ}
    (h : (firstHole.run t k).1.holes ≠ []) :
    ∃ (q : List t.Dart) (R : List (List t.Dart)) (d : t.Dart),
      (firstHole.run t k).1.holes = q :: R ∧ q[0]? = some d ∧
        firstHole.selected (firstHole.run t k).1 (firstHole.run t k).2 = some (q, d) := by
  have hp := List.length_pos_iff.mpr h
  obtain ⟨d, hd, hs⟩ := selected_of_choice firstHole (firstHole.run_reachable t k) hp rfl
  refine ⟨_, (firstHole.run t k).1.holes.drop 1, d, ?_, hd, hs⟩
  generalize he : (firstHole.run t k).1.holes = Q at hp ⊢
  cases Q with
  | nil => simp at hp
  | cons q R => rfl

private theorem next_hole_count {t : Triangulation} {H : WithHoles t.toRootedMap}
    (hH : H.Reachable) {q : List t.Dart} {R : List (List t.Dart)} (hq : H.holes = q :: R)
    {d : t.Dart} (hd : d ∈ q) :
    (H.peel d).holes.length = H.holes.length - 1 + replacementCount (event d (after d q)) := by
  obtain ⟨E, hE⟩ := reachableRegions t H hH
  have hf := peel_holes_append hE (p := []) hq hd
  have hh := congrArg List.length (replacement_perimeters t.toRootedMap hd _ rfl)
  simp only [List.length_map] at hh
  rw [hf, hq]
  simp only [List.nil_append, List.length_append, List.length_cons, hh]
  cases event d (after d q) <;> simp [replacementPerimeters, replacementCount, Nat.add_comm]

/-- Replaying the head peels of the selected daughter reveals its entire volume
and gives control back to the continuing hole. -/
theorem reveal_daughter_reaches_descent {p n j : ℕ} {T t : Triangulation}
    [Finite t.Dart]
    (hs : ActualHistory p T n) {L R : List (List T.Dart)} {c : List T.Dart}
    (hshape : (phaseRun p T n).1.holes = L ++ c :: R)
    (hmem : (phaseRun p T n).2 = .revealDaughter L.length 1 j)
    (hjne : j ≠ L.length)
    {z : ℕ} (hj : (phasePerimeters p T n)[j]? = some z) (hz : p < z)
    (hvol : p ^ 2 ≤ t.innerVertices)
    {G : t.Dart → T.Dart} (hG : FillingMap c t G) (hc : Encloses T.toRootedMap c) :
    ∃ k ≥ n, ActualHistory p T k ∧ DescentAt p T k := by
  let P := largeHolePolicy p
  let H k := (firstHole.run t k).1
  let J k := (phaseRun p T (n + k)).1
  let idx k := if j < L.length then j else j - 1 + (H k).holes.length
  have hstop : ∃ k, (H k).holes = [] := by
    obtain ⟨k, _, hk⟩ := stateful_exists_stop_after firstHole t 0
    refine ⟨k, ?_⟩
    by_contra he
    obtain ⟨q, R', d, _, _, hsel⟩ := firstHole_choice he
    rw [hk] at hsel
    contradiction
  let K := Nat.find hstop
  have hK : (H K).holes = [] := Nat.find_spec hstop
  have hinit : H 0 = start t.toRootedMap := rfl
  have hstart : (J 0).holes = L ++ c :: R := by simpa only [J, Nat.add_zero] using hshape
  have htrace (k : ℕ) (hk : k ≤ K) :
      (J k).holes = L ++ (H k).holes.map (List.map G) ++ R ∧
      (phaseRun p T (n + k)).2 = .revealDaughter L.length (H k).holes.length (idx k) ∧
      (J k).innerVertices = (J 0).innerVertices + (H k).innerVertices ∧
      ActualHistory p T (n + k) := by
    induction k with
    | zero =>
      have hlen : (H 0).holes.length = 1 := rfl
      have hi : idx 0 = j := by
        dsimp only [idx]
        rw [hlen]
        split <;> omega
      refine ⟨?_, ?_, ?_, by simpa only [Nat.add_zero] using hs⟩
      · rw [hstart, hinit]
        simp only [start, List.map_singleton, hG.boundary]
        rw [List.append_assoc]
        rfl
      · simpa only [Nat.add_zero, hlen, hi] using hmem
      · rw [hinit, innerVertices_start, add_zero]
    | succ k ih =>
      have hkK : k < K := by omega
      obtain ⟨hblock, hstate, hv, hactual⟩ := ih hkK.le
      have hnon : (H k).holes ≠ [] := Nat.find_min hstop hkK
      obtain ⟨q, R', d, hq, hd, hsel⟩ := firstHole_choice hnon
      have hloc : H (k + 1) = (H k).peel d := firstHole.run_succ_of_selected hsel
      have hqt : q ∈ (H k).holes := by rw [hq]; exact List.mem_cons_self
      have hdt : d ∈ q := List.mem_iff_getElem?.mpr ⟨0, hd⟩
      have hlen : 0 < (H k).holes.length := List.length_pos_iff.mpr hnon
      have hresolve : resolveLargeHoleStage p (phasePerimeters p T (n + k))
          (phaseRun p T (n + k)).2 = .revealDaughter L.length (H k).holes.length (idx k) := by
        rw [hstate]
        obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero hlen.ne'
        rw [ha]
        rfl
      have hch : P.choose (phaseRun p T (n + k)).2 (phasePerimeters p T (n + k)) =
          some (L.length, 0) := by
        change largeHoleChoice p (phaseRun p T (n + k)).2 (phasePerimeters p T (n + k)) = _
        rw [largeHoleChoice, hresolve]
      have hqJ : (J k).holes[L.length]? = some (q.map G) := by
        rw [hblock, hq, List.map_cons]
        exact splice_get_first _ _ _ _
      have hpos : atPosition (J k) (L.length, 0) = some (q.map G, G d) := by
        simp only [atPosition, hqJ, Option.bind_some, List.getElem?_map, hd, Option.map_some]
      have hsa : P.selected (J k) (phaseRun p T (n + k)).2 = some (q.map G, G d) := by
        change (P.choose _ (phasePerimeters p T (n + k))).bind _ = _
        rw [hch, Option.bind_some]
        exact hpos
      have hamb : J (k + 1) = (J k).peel (G d) := by
        change (P.run T (n + (k + 1))).1 = _
        rw [← Nat.add_assoc]
        exact P.run_succ_of_selected hsa
      have he := (peelHole_inside_filling hG hc (firstHole.run_reachable t k) hqt hdt).1
      obtain ⟨hholes, hverts⟩ := peel_inside_filling_block hG hc
        (firstHole.run_reachable t k) (P.run_reachable T (n + k)) hblock hqt hdt
      have hn : (H (k + 1)).holes.length =
          (H k).holes.length - 1 + replacementCount (event d (after d q)) := by
        rw [hloc]
        exact next_hole_count (firstHole.run_reachable t k) hq hdt
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hamb, hloc]
        exact hholes
      · change (P.run T (n + (k + 1))).2 = _
        rw [← Nat.add_assoc, Policy.run]
        change (match P.choose _ (phasePerimeters p T (n + k)) with
          | none => phaseRun p T (n + k)
          | some pos => match atPosition (J k) pos with
            | none => phaseRun p T (n + k)
            | some (c, a) => ((J k).peel a, P.update (phaseRun p T (n + k)).2
                (phasePerimeters p T (n + k)) pos (event a (after a c)))).2 = _
        change P.choose (P.run T (n + k)).2 (phasePerimeters p T (n + k)) = _ at hch
        simp only [hch, hpos]
        change largeHoleUpdate p (phaseRun p T (n + k)).2 (phasePerimeters p T (n + k))
          (L.length, 0) _ = _
        simp only [largeHoleUpdate, hresolve, he, ← hn]
        congr 1
        dsimp only [idx]
        by_cases hlt : j < L.length
        · simp only [hlt, ite_true, Nat.not_lt_of_ge hlt.le, ite_false]
        · simp only [hlt, ite_false]
          have hb : L.length < j - 1 + (H k).holes.length := by omega
          rw [ite_eq_left hb, hn]
          omega
      · rw [hamb, hloc]
        change ((J k).peel (G d)).innerVertices + (H k).innerVertices =
          (J k).innerVertices + ((H k).peel d).innerVertices at hverts
        omega
      · intro k' hk'
        by_cases hb : k' < n + k
        · exact hactual _ hb
        · have hb' : k' = n + k := by omega
          subst k'
          exact congrArg Option.isSome hsa
  obtain ⟨hholes, hmemory, hvertices, hactual⟩ := htrace K le_rfl
  refine ⟨n + K, by omega, hactual, ?_⟩
  have hv : (H K).innerVertices = t.innerVertices :=
    innerVertices_of_no_holes (firstHole.run_reachable t K) hK
  rw [hK, List.map_nil, List.append_nil] at hholes
  refine ⟨by change _ ≤ (J K).innerVertices; rw [hvertices, hv]; omega,
    idx K, z, hz, ?_, Or.inr ⟨L.length, ?_⟩⟩
  · have hin : phasePerimeters p T n = L.map List.length ++ c.length :: R.map List.length := by
      unfold phasePerimeters
      rw [hshape, List.map_append, List.map_cons]
    have hout : phasePerimeters p T (n + K) = L.map List.length ++ R.map List.length := by
      change (J K).holes.map List.length = _
      rw [hholes, List.map_append]
    rw [hin] at hj
    rw [hout]
    dsimp only [idx]
    rw [hK, List.length_nil, add_zero]
    by_cases hlt : j < L.length
    · have hlt' : j < (L.map List.length).length := by simpa only [List.length_map] using hlt
      rw [ite_eq_left hlt, List.getElem?_append_left hlt']
      rwa [List.getElem?_append_left hlt'] at hj
    · rw [ite_eq_right hlt, List.getElem?_append_right (by simp only [List.length_map]; omega)]
      rw [List.getElem?_append_right (by simp only [List.length_map]; omega)] at hj
      simp only [List.length_map] at hj ⊢
      have hz' : j - L.length = (j - 1 - L.length) + 1 := by omega
      rwa [hz', List.getElem?_cons_succ] at hj
  · simpa only [hK, List.length_nil] using hmemory

end Lemma25Node
end PlanarMapsGrowthFragmentations
