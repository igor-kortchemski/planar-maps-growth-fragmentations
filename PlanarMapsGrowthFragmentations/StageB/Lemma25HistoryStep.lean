/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.Lemma25StatefulStep

/-!
# Successor classes of a stateful peeling history
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

open PeelingD2 WithHoles StatefulPeeling Proposition3Finite

variable {σ : Type*} (P : Policy σ)

/-- Stateful histories are equivalent if all their exposed maps agree. -/
theorem history_symm {T U : Triangulation} {n : ℕ} (h : P.SameHistory T U n) :
    P.SameHistory U T n := fun i hi => same_symm
  (valid_of_reachable (P.run_reachable T i)) (valid_of_reachable (P.run_reachable U i)) (h i hi)

theorem history_trans {T U V : Triangulation} {n : ℕ} (h : P.SameHistory T U n)
    (h' : P.SameHistory U V n) : P.SameHistory T V n := fun i hi =>
  same_trans (valid_of_reachable (P.run_reachable T i)) (h i hi) (h' i hi)

theorem history_of_le {T U : Triangulation} {n m : ℕ} (h : P.SameHistory T U n)
    (hm : m ≤ n) : P.SameHistory T U m := fun i hi => h i (hi.trans hm)

theorem history_same_class {T U : Triangulation} {n : ℕ} (h : P.SameHistory T U n) :
    finiteMonogonHistory P T n = finiteMonogonHistory P U n := by
  ext V
  exact and_congr_right (fun _ => and_congr_right fun _ =>
    ⟨history_trans P (history_symm P h), history_trans P h⟩)

theorem history_steps {T U : Triangulation} [Finite T.Dart] {n : ℕ}
    (hsteps : ∀ i < n, (P.selected (P.run T i).1 (P.run T i).2).isSome)
    (h : P.SameHistory T U n) :
    ∀ i < n, (P.selected (P.run U i).1 (P.run U i).2).isSome := by
  intro i hi
  obtain ⟨f, hf⟩ := h i hi.le
  have hm := P.memory_eq_of_sameHistory
    (fun j hj => hsteps j (hj.trans hi)) (history_of_le P h hi.le)
  rw [← hm, P.selected_iso hf, Option.isSome_map]
  exact hsteps i hi

/-- A specified valid position gives a selected dart in the indexed hole. -/
theorem selected_of_choice {T : Triangulation} {H : WithHoles T.toRootedMap}
    (hH : H.Reachable) {s : σ} {i : ℕ}
    (hi : i < H.holes.length)
    (hchoose : P.choose s (H.holes.map List.length) = some (i, 0)) :
    ∃ (d : T.Dart), H.holes[i][0]? = some d ∧ P.selected H s = some (H.holes[i], d) := by
  have hn := (valid_of_reachable hH).nonempty H.holes[i] (List.getElem_mem hi)
  have ht := List.length_pos_iff.mpr hn
  refine ⟨H.holes[i][0], List.getElem?_eq_getElem ht, ?_⟩
  simp only [Policy.selected, hchoose, Option.bind_some, atPosition, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem ht, Option.map_some]

/-- At the next step the ordered replacement perimeters and policy memory depend
only on the oriented event. -/
theorem stateful_next_summary {T : Triangulation} {n i k : ℕ}
    {l r : List (List T.Dart)} {c : List T.Dart} (hk : k < c.length)
    (hh : (P.run T n).1.holes = l ++ c :: r) (_hi : i = l.length)
    (hchoose : P.choose (P.run T n).2 ((P.run T n).1.holes.map List.length) = some (i, k))
    (hsel : P.selected (P.run T n).1 (P.run T n).2 = some (c, c[k])) :
    let e := event c[k] (after c[k] c)
    ((P.run T (n + 1)).1.holes.map List.length =
      l.map List.length ++ replacementPerimeters c.length e ++ r.map List.length) ∧
    (P.run T (n + 1)).2 = P.update (P.run T n).2
      ((P.run T n).1.holes.map List.length) (i, k) e := by
  intro e
  constructor
  · obtain ⟨R, hR⟩ := reachableRegions T _ (P.run_reachable T n)
    rw [P.run_succ_of_selected hsel, peel_holes_append hR hh (List.getElem_mem hk),
      List.map_append, List.map_append, replacement_perimeters _ (List.getElem_mem hk) e rfl]
  · have hpos : atPosition (P.run T n).1 (i, k) = some (c, c[k]) := by
      simpa only [Policy.selected, hchoose, Option.bind_some] using hsel
    rw [Policy.run]
    simp only [hchoose, hpos, e]

/-- One oriented extension of a history is itself a history class, whenever it is
realized by a finite monogon. -/
theorem monogon_successor_class {T U : Triangulation} [Finite T.Dart] [Finite U.Dart]
    {n k : ℕ} {l r : List (List T.Dart)} {c : List T.Dart} (hk : k < c.length)
    (hh : (P.run T n).1.holes = l ++ c :: r)
    (hn : P.selected (P.run T n).1 (P.run T n).2 = some (c, c[k]))
    (hsteps : ∀ j < n, (P.selected (P.run T j).1 (P.run T j).2).isSome)
    {e : Event}
    (hU : U ∈ finiteMonogonHistory P T n)
    (hper : (P.run U (n + 1)).1.holes.map List.length =
      l.map List.length ++ replacementPerimeters c.length e ++ r.map List.length) :
    {V ∈ finiteMonogonHistory P T n | (P.run V (n + 1)).1.holes.map List.length =
      l.map List.length ++ replacementPerimeters c.length e ++ r.map List.length} =
      finiteMonogonHistory P U (n + 1) := by
  have hevent {V : Triangulation} (hV : P.SameHistory T V n) :
      ∃ (f : T.Dart → V.Dart) (hf : IsIso f (P.run T n).1 (P.run V n).1),
        let a := across f
        let c' := c.map a
        let d' := a c[k]
        P.selected (P.run V n).1 (P.run V n).2 = some (c', d') ∧
        ∀ e', (P.run V (n + 1)).1.holes.map List.length =
          l.map List.length ++ replacementPerimeters c.length e' ++ r.map List.length ↔
          event d' (after d' c') = e' := by
    obtain ⟨f, hf⟩ := hV n le_rfl
    let a := across f
    let c' := c.map a
    let d' := a c[k]
    have hm := P.memory_eq_of_sameHistory hsteps hV
    have hs : P.selected (P.run V n).1 (P.run V n).2 = some (c', d') := by
      rw [← hm, P.selected_iso hf, hn]
      rfl
    have hh' : (P.run V n).1.holes = l.map (List.map a) ++ c' :: r.map (List.map a) := by
      rw [hf.holes, hh, List.map_append, List.map_cons]
    obtain ⟨hr, hR⟩ := reachableRegions V _ (P.run_reachable V n)
    have hmem : d' ∈ c' := List.mem_map_of_mem (List.getElem_mem hk)
    have hlen : c'.length = c.length := List.length_map _
    refine ⟨f, hf, hs, fun e' => ?_⟩
    rw [P.run_succ_of_selected hs, peel_holes_append hR hh' hmem, List.map_append, List.map_append,
      replacement_perimeters _ hmem _ rfl, hlen]
    simp only [List.map_map, Function.comp_def, List.length_map, List.append_cancel_left_eq,
      List.append_cancel_right_eq]
    constructor
    · intro he'
      cases h₁ : event d' (after d' c') <;> cases e' <;>
        simp_all [replacementPerimeters]
    · intro he'
      rw [he']
  ext V
  constructor
  · rintro ⟨hV, hq⟩
    obtain ⟨f, hf, hUsel, hUev⟩ := hevent hU.2.2
    obtain ⟨g, hg, hVsel, hVev⟩ := hevent hV.2.2
    have hev := ((hUev e).mp hper).trans ((hVev e).mp hq).symm
    obtain ⟨a, ha⟩ := same_trans (valid_of_reachable (P.run_reachable U n))
      (history_symm P hU.2.2 n le_rfl) (hV.2.2 n le_rfl)
    have hm := P.memory_eq_of_sameHistory (history_steps P hsteps hU.2.2)
      (history_trans P (history_symm P hU.2.2) hV.2.2)
    have hUsel' := P.selected_iso ha (P.run U n).2
    have hVsel' : P.selected (P.run V n).1 (P.run U n).2 =
        some (c.map (across g), across g c[k]) := by rw [hm, hVsel]
    rw [hUsel, hVsel', Option.map_some, Option.some.injEq, Prod.mk.injEq] at hUsel'
    have hqU : c.map (across f) ∈ (P.run U n).1.holes :=
      (P.selected_mem hUsel).1
    have hdU : across f c[k] ∈ c.map (across f) := List.mem_map_of_mem (List.getElem_mem hk)
    have hnext := (same_peel_iff_event reachableRegions (P.run_reachable U n)
      (P.run_reachable V n) ha hqU hdU).mpr (by
        rw [← hUsel'.1, ← hUsel'.2]
        exact hev)
    rw [← hUsel'.2, ← P.run_succ_of_selected hUsel, ← P.run_succ_of_selected hVsel] at hnext
    refine ⟨hV.1, hV.2.1, fun j hj => ?_⟩
    by_cases hj' : j ≤ n
    · exact history_trans P (history_symm P hU.2.2) hV.2.2 j hj'
    · obtain rfl : j = n + 1 := by omega
      exact hnext
  · intro hV
    have h := hV.2.2 (n + 1) le_rfl
    exact ⟨⟨hV.1, hV.2.1, history_trans P hU.2.2 (history_of_le P hV.2.2 (by omega))⟩,
      (same_perimeters h).symm.trans hper⟩

end Lemma25Node
end PlanarMapsGrowthFragmentations
