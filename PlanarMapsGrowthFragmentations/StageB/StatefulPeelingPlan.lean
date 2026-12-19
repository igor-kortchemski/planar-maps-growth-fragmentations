/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.StatefulPeelingHistoryWeights

/-!
# Realizing finite stateful peeling plans
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace StatefulPeeling

open PeelingD2 Proposition3Finite WithHoles

namespace Policy

variable {σ : Type*} (P : Policy σ)

/-- The new ordered perimeters after a peel of hole j with the given event. -/
def replaceAt (q : List ℕ) (j p : ℕ) (e : Event) : List ℕ :=
  q.take j ++ replacementPerimeters p e ++ q.drop (j + 1)

/-- A finite plan specifies legal, positive-weight events, updating the policy memory
from their ordered perimeters. It makes no reference to a realizing map. -/
inductive Plan : σ → List ℕ → List Event → ℝ≥0∞ → Prop
  | nil (s : σ) (q : List ℕ) : Plan s q [] 1
  | cons {s : σ} {q : List ℕ} {pos : Position} {p : ℕ} {e : Event}
      {es : List Event} {w : ℝ≥0∞}
      (hchoose : P.choose s q = some pos) (hper : q[pos.1]? = some p)
      (hoff : pos.2 < p) (hE : Admissible p e) (hw : 0 < eventWeight p e)
      (hrest : Plan (P.update s q pos e) (replaceAt q pos.1 p e) es w) :
      Plan s q (e :: es) (ENNReal.ofReal (eventWeight p e) * w)

/-- The events read in order starting at a specified time. -/
def observes (T : Triangulation) : ℕ → List Event → Prop
  | _, [] => True
  | n, e :: es => P.observedEvent T n = some e ∧ observes T (n + 1) es

/-- Two maps in the same history class at time n have the same memories, choices and
ordered perimeters at that time. -/
theorem sameHistory_config {T U : Triangulation} [Finite T.Dart] {n : ℕ}
    (hsteps : ∀ k < n, (P.selected (P.run T k).1 (P.run T k).2).isSome)
    (h : P.SameHistory T U n) :
    (P.run T n).2 = (P.run U n).2 ∧
      (P.run T n).1.holes.map List.length = (P.run U n).1.holes.map List.length :=
  ⟨P.memory_eq_of_sameHistory hsteps h, same_perimeters (h n le_rfl)⟩

/-- The selected flags up to the end of a performed history transfer to every
map with that history. -/
theorem sameHistory_selected {T U : Triangulation} [Finite T.Dart] {n : ℕ}
    (hsteps : ∀ k < n, (P.selected (P.run T k).1 (P.run T k).2).isSome)
    (h : P.SameHistory T U n) :
    ∀ j ≤ n, (P.selected (P.run U j).1 (P.run U j).2).isSome =
      (P.selected (P.run T j).1 (P.run T j).2).isSome := by
  intro j hj
  obtain ⟨f, hf⟩ := h j hj
  have hm := P.memory_eq_of_sameHistory (fun k hk => hsteps k (hk.trans_le hj))
    (fun k hk => h k (hk.trans hj))
  rw [← hm, P.selected_iso hf, Option.isSome_map]

/-- At each step the memory and the ordered perimeters update as in a finite plan. -/
theorem run_config_succ {T : Triangulation} {n : ℕ} {pos : Position} {p : ℕ}
    {e : Event}
    (hchoose : P.choose (P.run T n).2 ((P.run T n).1.holes.map List.length) = some pos)
    (hper : ((P.run T n).1.holes.map List.length)[pos.1]? = some p)
    (hidx : pos.2 < p) (he : P.observedEvent T n = some e) :
    (P.run T (n + 1)).2 =
        P.update (P.run T n).2 ((P.run T n).1.holes.map List.length) pos e ∧
      (P.run T (n + 1)).1.holes.map List.length =
        replaceAt ((P.run T n).1.holes.map List.length) pos.1 p e := by
  let H := (P.run T n).1
  rw [List.getElem?_map] at hper
  obtain ⟨c, hc, hp⟩ := Option.map_eq_some_iff.mp hper
  change H.holes[pos.1]? = some c at hc
  obtain ⟨hi, hci⟩ := List.getElem?_eq_some_iff.mp hc
  have hj : pos.2 < c.length := by simpa only [hp] using hidx
  let d := c[pos.2]
  have hpos : atPosition H pos = some (c, d) := by
    simp [atPosition, hc, d, List.getElem?_eq_getElem hj]
  have hselected : P.selected H (P.run T n).2 = some (c, d) := by
    simp [selected, hchoose, hpos, H]
  have he' : event d (after d c) = e := by
    change (P.selected H (P.run T n).2).map _ = some e at he
    simpa only [hselected, Option.map_some, Option.some_inj] using he
  have hconfig : P.run T (n + 1) =
      (H.peel d, P.update (P.run T n).2 (H.holes.map List.length) pos e) := by
    rw [Policy.run]
    dsimp only [H] at hpos ⊢
    cases hr : P.run T n with
    | mk S s =>
      rw [hr] at hchoose hpos
      simp only [hchoose, hpos, he']
  have hh : H.holes = H.holes.take pos.1 ++ c :: H.holes.drop (pos.1 + 1) := by
    have hh := List.take_append_drop pos.1 H.holes
    rw [List.drop_eq_getElem_cons hi, hci] at hh
    exact hh.symm
  obtain ⟨_, hR⟩ := reachableRegions T H (P.run_reachable T n)
  have hc' : d ∈ c := List.getElem_mem hj
  refine ⟨congrArg Prod.snd hconfig, ?_⟩
  rw [hconfig]
  change (H.peel d).holes.map List.length = replaceAt (H.holes.map List.length) pos.1 p e
  rw [peel_holes_append hR hh hc', List.map_append, List.map_append,
    replacement_perimeters _ hc' _ he', hp]
  simp only [replaceAt, List.map_take, List.map_drop]

/-- The Boltzmann mass of the cylinder prescribed by a finite positive plan is
the mass of its reference history multiplied by the product of its event weights. -/
theorem boltzmann_plan {s : σ} {q : List ℕ} {es : List Event} {w : ℝ≥0∞}
    (plan : P.Plan s q es w) {T : Triangulation} [Finite T.Dart] {n : ℕ}
    (hs : (P.run T n).2 = s) (hq : (P.run T n).1.holes.map List.length = q)
    (hsteps : ∀ k < n, (P.selected (P.run T k).1 (P.run T k).2).isSome)
    (hS : boltzmann T.perimeter {U | P.SameHistory T U n} ≠ 0) :
    boltzmann T.perimeter {U | P.SameHistory T U n ∧ P.observes U n es} =
      boltzmann T.perimeter {U | P.SameHistory T U n} * w := by
  induction plan generalizing T n with
  | nil => simp [observes]
  | @cons s q pos p e es w hchoose hper hoff hE hw hrest ih =>
    have hchooseT := hs ▸ hq ▸ hchoose
    have hperT := hq ▸ hper
    obtain ⟨c, d, hp, hd⟩ := P.run_selected_position hchooseT hperT hoff
    have hE' : Admissible c.length e := hp.symm ▸ hE
    have hw' : 0 < eventWeight c.length e := hp.symm ▸ hw
    obtain ⟨U, hF, hUper, hUhis, hUobs⟩ :=
      P.exists_history_extension T hsteps hd hE' hw' hS
    let := hF
    have hmem := P.sameHistory_config hsteps hUhis
    have hchooseU : P.choose (P.run U n).2 ((P.run U n).1.holes.map List.length) = some pos := by
      rwa [← hmem.1, ← hmem.2]
    have hperU : ((P.run U n).1.holes.map List.length)[pos.1]? = some p := by
      rwa [← hmem.2]
    have hnext := P.run_config_succ hchooseU hperU hoff hUobs
    rw [← hmem.1, ← hmem.2, hs, hq] at hnext
    have huSteps (j : ℕ) (hj : j < n + 1) :
        (P.selected (P.run U j).1 (P.run U j).2).isSome := by
      rw [P.sameHistory_selected hsteps hUhis j (Nat.le_of_lt_succ hj)]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
      · exact hsteps j hj'
      · simp [hd]
    obtain ⟨c', d', hd'⟩ : ∃ c' d',
        P.selected (P.run U n).1 (P.run U n).2 = some (c', d') := by
      obtain ⟨⟨a, b⟩, h⟩ := Option.isSome_iff_exists.mp (huSteps n (Nat.lt_succ_self n))
      exact ⟨a, b, h⟩
    have heq : event d' (after d' c') = e := by
      simpa only [observedEvent, hd', Option.map_some, Option.some_inj] using hUobs
    have hext (V : Triangulation) : P.SameHistory U V (n + 1) ↔
        P.SameHistory T V n ∧ P.observedEvent V n = some e := by
      rw [P.sameHistory_succ_iff_observed (fun j hj => huSteps j (by omega)) hd', heq]
      refine and_congr_left fun _ => ?_
      constructor <;> intro hh j hj
      · exact same_trans (valid_of_reachable (P.run_reachable T j))
          (hUhis j hj) (hh j hj)
      · exact same_trans (valid_of_reachable (P.run_reachable U j))
          (same_symm (valid_of_reachable (P.run_reachable T j))
            (valid_of_reachable (P.run_reachable U j)) (hUhis j hj)) (hh j hj)
    have hmass : boltzmann U.perimeter {V | P.SameHistory U V (n + 1)} =
        boltzmann T.perimeter {V | P.SameHistory T V n} *
          ENNReal.ofReal (eventWeight p e) := by
      obtain ⟨L, R, j, hj, hh, rfl⟩ := P.selected_split hd
      rw [hUper, show {V | P.SameHistory U V (n + 1)} =
        {V | P.SameHistory T V n ∧ P.observedEvent V n = some e} from Set.ext hext,
        ← hp]
      exact P.boltzmann_event_on_history T hsteps hh hj hd hE'
    have hUpos : boltzmann U.perimeter {V | P.SameHistory U V (n + 1)} ≠ 0 := by
      rw [hmass]
      exact mul_ne_zero hS (ne_of_gt (ENNReal.ofReal_pos.mpr hw))
    have hset : {V | P.SameHistory T V n ∧ P.observes V n (e :: es)} =
        {V | P.SameHistory U V (n + 1) ∧ P.observes V (n + 1) es} := by
      ext V
      exact and_assoc.symm.trans (and_congr (hext V).symm Iff.rfl)
    rw [hset, ← hUper, ih hnext.1 hnext.2 huSteps hUpos, hmass, hUper, mul_assoc]

end Policy
end StatefulPeeling
end PlanarMapsGrowthFragmentations
