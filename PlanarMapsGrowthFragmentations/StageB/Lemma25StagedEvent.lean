/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.Lemma25HistoryUnion
public import PlanarMapsGrowthFragmentations.StageB.Lemma25Policy

/-!
# The measurable event of success of the large-hole policy

A successful run ends at a selected perimeter-p hole after revealing the volume
threshold. Its finite histories give a countable disjoint union of success pieces.
-/

@[expose] public section

open MeasureTheory Set
open scoped Classical ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

open PeelingD2 WithHoles StatefulPeeling

/-- The selected winner in the state of the exploration at time n. -/
noncomputable def winnerAt (p : ℕ) (T : Triangulation) (n : ℕ) : Option ℕ :=
  largeHoleWinner p ((largeHolePolicy p).run T n).2
    (((largeHolePolicy p).run T n).1.holes.map List.length)

/-- A run has succeeded after exactly n peels when it has a winner and has already
revealed the required internal volume. -/
def AcceptedAt (p : ℕ) (T : Triangulation) (n : ℕ) : Prop :=
  (∀ k < n, ((largeHolePolicy p).selected ((largeHolePolicy p).run T k).1
    ((largeHolePolicy p).run T k).2).isSome) ∧
  (winnerAt p T n).isSome ∧ p ^ 2 ≤ ((largeHolePolicy p).run T n).1.innerVertices

private theorem acceptedAt_stop {p : ℕ} {T : Triangulation} {n : ℕ} (h : AcceptedAt p T n) :
    let P := largeHolePolicy p
    P.selected (P.run T n).1 (P.run T n).2 = none := by
  intro P
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp h.2.1
  have he := largeHoleWinner_stops hi
  change P.choose (P.run T n).2 ((P.run T n).1.holes.map List.length) = none at he
  simp [Policy.selected, he]

private theorem acceptedAt_unique {p : ℕ} {T : Triangulation} {n m : ℕ}
    (hn : AcceptedAt p T n) (hm : AcceptedAt p T m) : n = m := by
  rcases lt_trichotomy n m with h | h | h
  · have he := hm.1 n h
    rw [acceptedAt_stop hn] at he
    cases he
  · exact h
  · have he := hn.1 m h
    rw [acceptedAt_stop hm] at he
    cases he

private theorem acceptedAt_of_history {p : ℕ} {T U : Triangulation} [Finite T.Dart] {n : ℕ}
    (hT : AcceptedAt p T n) (h : (largeHolePolicy p).SameHistory T U n) : AcceptedAt p U n := by
  let P := largeHolePolicy p
  have he (k : ℕ) (hk : k ≤ n) : (P.run T k).2 = (P.run U k).2 :=
    P.memory_eq_of_sameHistory (fun j hj => hT.1 j (by omega))
      (fun j hj => h j (by omega))
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    change (P.selected (P.run U k).1 (P.run U k).2).isSome = true
    obtain ⟨f, hf⟩ := h k hk.le
    rw [← he k hk.le, P.selected_iso hf, Option.isSome_map]
    exact hT.1 k hk
  · unfold winnerAt
    rw [← he n le_rfl, ← same_perimeters (h n le_rfl)]
    exact hT.2.1
  · exact hT.2.2.trans_eq (same_innerVertices reachableRegions
      (P.run_reachable T n) (P.run_reachable U n) (h n le_rfl))

/-- Successful histories indexed by their stopping time and census representative. -/
def Certificate (p : ℕ) :=
  {a : ℕ × RootStep.Census 1 // AcceptedAt p a.2.rep a.1}

instance (p : ℕ) : Countable (Certificate p) := by
  unfold Certificate
  infer_instance

/-- The history represented by a census certificate. -/
def certifiedHistory {p : ℕ} (a : Certificate p) : Set Triangulation :=
  finiteMonogonHistory (largeHolePolicy p) a.val.2.rep a.val.1

/-- The distinct sets of triangulations belonging to successful histories. -/
def HistoryClass (p : ℕ) := Set.range (@certifiedHistory p)

instance (p : ℕ) : Countable (HistoryClass p) :=
  (Set.countable_range (@certifiedHistory p)).to_subtype

private theorem certifiedHistory_disjoint (p : ℕ) :
    Pairwise fun i j : HistoryClass p => Disjoint i.val j.val := by
  intro i j hne
  apply Set.disjoint_left.mpr
  intro T hi hj
  obtain ⟨a, ha⟩ := i.property
  obtain ⟨b, hb⟩ := j.property
  rw [← ha] at hi
  rw [← hb] at hj
  let : Finite a.val.2.rep.Dart := a.val.2.spec.1
  let : Finite b.val.2.rep.Dart := b.val.2.spec.1
  have htA := acceptedAt_of_history a.property hi.2.2
  have htB := acceptedAt_of_history b.property hj.2.2
  have hab := acceptedAt_unique htA htB
  apply hne
  apply Subtype.ext
  rw [← ha, ← hb]
  let P := largeHolePolicy p
  have htrans (V U W : Triangulation) (n : ℕ)
      (hVU : P.SameHistory V U n) (hUW : P.SameHistory U W n) : P.SameHistory V W n :=
    fun k hk => same_trans (valid_of_reachable (P.run_reachable V k)) (hVU k hk) (hUW k hk)
  have hsymm (V U : Triangulation) (n : ℕ) (hVU : P.SameHistory V U n) :
      P.SameHistory U V n := fun k hk => same_symm
    (valid_of_reachable (P.run_reachable V k)) (valid_of_reachable (P.run_reachable U k)) (hVU k hk)
  have hr : P.SameHistory a.val.2.rep b.val.2.rep a.val.1 :=
    htrans _ T _ _ hi.2.2 (hsymm _ _ _ (hab ▸ hj.2.2))
  ext U
  change (_ ∧ _ ∧ P.SameHistory a.val.2.rep U a.val.1) ↔
    (_ ∧ _ ∧ P.SameHistory b.val.2.rep U b.val.1)
  rw [← hab]
  refine and_congr_right (fun _ => and_congr_right (fun _ => ⟨?_, ?_⟩))
  · exact htrans _ _ _ _ (hsymm _ _ _ hr)
  · exact htrans _ _ _ _ hr

/-- The selected index of a census certificate and its target perimeter. -/
theorem certificate_has_index {p : ℕ} (a : Certificate p) :
    ∃ i : Fin ((largeHolePolicy p).run a.val.2.rep a.val.1).1.holes.length,
      ((largeHolePolicy p).run a.val.2.rep a.val.1).1.holes[i].length = p := by
  let P := largeHolePolicy p
  let T := a.val.2.rep
  let n := a.val.1
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp a.property.2.1
  have hq := largeHoleWinner_perimeter hi
  change ((P.run T n).1.holes.map List.length)[i]? = some p at hq
  rw [List.getElem?_map, Option.map_eq_some_iff] at hq
  obtain ⟨q, hq, hlen⟩ := hq
  have hlt : i < (P.run T n).1.holes.length := (List.getElem?_eq_some_iff.mp hq).choose
  rw [List.getElem?_eq_getElem hlt] at hq
  exact ⟨⟨i, hlt⟩, (congrArg List.length (Option.some.inj hq)).trans hlen⟩

/-- The success piece belonging to one census certificate. -/
noncomputable def certificatePiece {p : ℕ} (a : Certificate p) : SuccessPiece p :=
  let : Finite a.val.2.rep.Dart := a.val.2.spec.1
  successPiece_of_stateful_history (largeHolePolicy p) a.val.2.rep a.val.2.spec.2.1
    a.val.1 a.property.1 (certificate_has_index a).choose p
    (certificate_has_index a).choose_spec a.property.2.2

private theorem certificatePiece_event {p : ℕ} (a : Certificate p) :
    (certificatePiece a).event = certifiedHistory a := by
  unfold certificatePiece successPiece_of_stateful_history certifiedHistory
  rfl

/-- A success piece for each distinct certified history. -/
noncomputable def classPiece {p : ℕ} (a : HistoryClass p) : SuccessPiece p :=
  certificatePiece a.property.choose

private theorem classPiece_event {p : ℕ} (a : HistoryClass p) :
    (classPiece a).event = a.val :=
  (certificatePiece_event a.property.choose).trans a.property.choose_spec

/-- The staged event is measurable, meets the monogon volume threshold, and has
a selected enclosing hole whose filling is Boltzmann of the target perimeter. -/
noncomputable def stagedSuccessPiece (p : ℕ) : SuccessPiece p :=
  SuccessPiece.iUnion classPiece (fun i j h => by
    change Disjoint (classPiece i).event (classPiece j).event
    rw [classPiece_event i, classPiece_event j]
    exact certifiedHistory_disjoint p h)

/-- The piece consists exactly of finite monogons whose run passes the terminal tests. -/
theorem mem_stagedSuccessPiece {p : ℕ} {T : Triangulation} :
    T ∈ (stagedSuccessPiece p).event ↔
      Finite T.Dart ∧ T.perimeter = 1 ∧ ∃ n, AcceptedAt p T n := by
  let P := largeHolePolicy p
  change (T ∈ ⋃ i : HistoryClass p, (classPiece i).event) ↔ _
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    rw [classPiece_event] at hi
    obtain ⟨a, ha⟩ := i.property
    rw [← ha] at hi
    let : Finite a.val.2.rep.Dart := a.val.2.spec.1
    exact ⟨hi.1, hi.2.1, a.val.1, acceptedAt_of_history a.property hi.2.2⟩
  · rintro ⟨hf, hp, n, hT⟩
    let : Finite T.Dart := hf
    obtain ⟨c, hc⟩ := RootStep.Census.exists_rep T hf hp
    obtain ⟨e⟩ := Counting.iso_mapIso (Triangulation.isoSetoid.iseqv.symm hc)
    have hIso : P.SameHistory T c.rep n :=
      fun j _ => ⟨_, (stateful_run_iso P e j).1⟩
    let a : Certificate p := ⟨(n, c), acceptedAt_of_history hT hIso⟩
    let i : HistoryClass p := ⟨certifiedHistory a, Set.mem_range_self a⟩
    apply Set.mem_iUnion.mpr
    refine ⟨i, ?_⟩
    rw [classPiece_event]
    refine ⟨hf, hp, fun j _ => ?_⟩
    exact same_symm (valid_of_reachable (P.run_reachable T j))
      (valid_of_reachable (P.run_reachable c.rep j)) (hIso j (by assumption))

end Lemma25Node
end PlanarMapsGrowthFragmentations
