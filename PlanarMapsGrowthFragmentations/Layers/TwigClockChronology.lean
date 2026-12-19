/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Twigs.CellSystemMapTrace
public import PlanarMapsGrowthFragmentations.Proofs.MartingaleInputs
public import PlanarMapsGrowthFragmentations.Proofs.MartingaleAdapted
public import Mathlib.Probability.Process.Stopping

/-!
# Chronological labels for peeling careers

The label of a daughter counts only the previous daughters above the birth perimeter cutoff.
The count, the current label, and the number of earlier peels of the twig are known from the
explored history.
-/

@[expose] public section

open Set MeasureTheory
open scoped Classical

namespace PlanarMapsGrowthFragmentations.Corollary18Node

open WithHoles PeelingD2 Twigs LocallyLargestChainNode Lemma17Node Proposition3Finite
open MartingaleNode

/-- The selected hole position uses the current state and the next dart. -/
noncomputable def selectedHoleIndex (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ) :
    Option ℕ :=
  (A.next T (A.explore T n)).map fun d =>
    (A.explore T n).holes.findIdx fun c => decide (d ∈ c)

/-- The selected hole index is its position in any decomposition around the peeled dart. -/
theorem selectedHoleIndex_eq {A : PeelingAlgorithm} {T : Triangulation} {n : ℕ}
    {L R : List (List T.Dart)} {c : List T.Dart} {d : T.Dart}
    (hh : (A.explore T n).holes = L ++ c :: R) (hd : d ∈ c)
    (hn : A.next T (A.explore T n) = some d) :
    selectedHoleIndex A T n = some L.length := by
  have hp := congrArg (Option.map Prod.fst) (peelObservation_eq hh hd hn)
  simpa only [selectedHoleIndex, peelObservation, hn, Option.map_some] using hp

/-- The selected hole position is preserved by an isomorphism of current histories. -/
theorem selectedHoleIndex_iso (A : PeelingAlgorithm) {T U : Triangulation} {n : ℕ}
    {f : T.Dart → U.Dart} (h : IsIso f (A.explore T n) (A.explore U n)) :
    selectedHoleIndex A T n = selectedHoleIndex A U n := by
  have hn := A.next_eq T U _ _ _ (explore_reachable A T n) (explore_reachable A U n) h
  cases hd : A.next T (A.explore T n) with
  | none => simp [selectedHoleIndex, hn, hd]
  | some d =>
    obtain ⟨c, hc, hdc⟩ := A.mem_hole T _ _ hd
    obtain ⟨L, R, hh⟩ := List.append_of_mem hc
    have hh' : (A.explore U n).holes =
        L.map (List.map (across f)) ++ c.map (across f) :: R.map (List.map (across f)) := by
      rw [h.holes, hh, List.map_append, List.map_cons]
    rw [selectedHoleIndex_eq hh hdc hd,
      selectedHoleIndex_eq hh' (List.mem_map_of_mem hdc) (by simp [hn, hd]), List.length_map]

/-- The chronological word, the number of previous peels, and the number of previous
daughters meeting the birth cutoff. -/
structure ChronologicalTag where
  word : Ulam
  age : ℕ
  daughters : ℕ
  deriving DecidableEq

def advanceTag (t : ChronologicalTag) : ChronologicalTag :=
  {t with age := t.age + 1}

/-- The tags on the two children, listed with the continuing child first. -/
noncomputable def splitChronologicalTag (cutoff : ℝ) (t : ChronologicalTag) (small : ℕ) :
    Option ChronologicalTag × Option ChronologicalTag :=
  if cutoff ≤ (small : ℝ) then
    (some {advanceTag t with daughters := t.daughters + 1},
      some ⟨t.daughters :: t.word, 0, 0⟩)
  else (some (advanceTag t), none)

/-- The tags attached to the ordered replacements. The first child continues at a tie. -/
noncomputable def chronologicalReplacement (cutoff : ℝ) (t : Option ChronologicalTag) :
    List ℕ → List (Option ChronologicalTag)
  | [] => []
  | [_] => [t.map advanceTag]
  | a :: b :: _ =>
    let pair := (t.map fun tag => splitChronologicalTag cutoff tag (min a b)).getD (none, none)
    if b ≤ a then [pair.1, pair.2] else [pair.2, pair.1]

/-- The tags of the currently open holes, recorded in the exploration order. -/
noncomputable def chronologicalTags (A : PeelingAlgorithm) (cutoff : ℝ) (T : Triangulation) :
    ℕ → List (Option ChronologicalTag)
  | 0 => [some ⟨[], 0, 0⟩]
  | n + 1 =>
    let P := chronologicalTags A cutoff T n
    match peelObservation A T n with
    | none => P
    | some (i, qs) =>
      P.take i ++ chronologicalReplacement cutoff (P[i]?.getD none) qs ++ P.drop (i + 1)

/-- The chronological labels are determined by the revealed history. -/
theorem chronologicalTags_iso (A : PeelingAlgorithm) (cutoff : ℝ)
    {T U : Triangulation} {n : ℕ} {f : T.Dart → U.Dart}
    (h : IsIso f (A.explore T n) (A.explore U n)) :
    chronologicalTags A cutoff T n = chronologicalTags A cutoff U n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chronologicalTags, chronologicalTags,
      ih (explore_isIso_of_le reachableRegions A (Nat.le_succ n) h), peelObservation_iso A h]

/-- At each step the earlier tag list is modified at the selected hole, in place. -/
theorem chronologicalTags_step {A : PeelingAlgorithm} {cutoff : ℝ} {T : Triangulation} {n : ℕ}
    {L R : List (List T.Dart)} {c : List T.Dart} {d : T.Dart}
    (hh : (A.explore T n).holes = L ++ c :: R) (hd : d ∈ c)
    (hn : A.next T (A.explore T n) = some d)
    {P Q : List (Option ChronologicalTag)} {z : Option ChronologicalTag}
    (ht : chronologicalTags A cutoff T n = P ++ z :: Q) (hP : P.length = L.length) :
    chronologicalTags A cutoff T (n + 1) =
      P ++ chronologicalReplacement cutoff z ((peelHole d (after d c)).map List.length) ++ Q := by
  obtain ⟨S, hS⟩ := reachableRegions T _ (explore_reachable A T n)
  rw [chronologicalTags, peelObservation_eq hh hd hn, ht, explore_succ_some hn,
    peel_holes_append hS hh hd]
  simp only [List.map_append]
  have hb := replacementBlock_append (L.map List.length)
    ((peelHole d (after d c)).map List.length) (R.map List.length)
  simp only [List.length_map] at hb
  rw [hb, ← hP]
  simp

/-- The chronological tag of the hole selected for the next peel. -/
noncomputable def selectedChronologicalTag (A : PeelingAlgorithm) (cutoff : ℝ)
    (T : Triangulation) (n : ℕ) : Option ChronologicalTag :=
  (selectedHoleIndex A T n).bind fun i => (chronologicalTags A cutoff T n)[i]?.getD none

/-- Birth is detected as soon as the tag is present on a hole. -/
def chronologicalBirthEvent (A : PeelingAlgorithm) (cutoff : ℝ) (u : Ulam) (n : ℕ) :
    Set Triangulation :=
  {T | ∃ t, some t ∈ chronologicalTags A cutoff T n ∧ t.word = u}

/-- The age of the selected chronological twig is known before revealing its face. -/
def chronologicalPeelEvent (A : PeelingAlgorithm) (cutoff : ℝ) (u : Ulam) (i n : ℕ) :
    Set Triangulation :=
  {T | ∃ t, selectedChronologicalTag A cutoff T n = some t ∧ t.word = u ∧ t.age = i}

theorem measurableSet_of_history_invariant (A : PeelingAlgorithm) (n : ℕ) (S : Set Triangulation)
    (h : ∀ {T U : Triangulation} {f : T.Dart → U.Dart},
      IsIso f (A.explore T n) (A.explore U n) → (T ∈ S ↔ U ∈ S)) :
    MeasurableSet[A.filtration n] S := by
  have hm : StronglyMeasurable[A.filtration n] (fun T => if T ∈ S then (1 : ℝ) else 0) := by
    apply stronglyMeasurable_history measurableSet_history A n
    rintro T U ⟨f, hf⟩
    simp only [h hf]
  convert measurableSet_eq_fun hm.measurable (measurable_const (a := (1 : ℝ))) using 1
  ext T
  simp

/-- Birth of a chronological label is an observable event of the current exploration. -/
theorem measurableSet_chronologicalBirthEvent (A : PeelingAlgorithm) (cutoff : ℝ)
    (u : Ulam) (n : ℕ) : MeasurableSet[A.filtration n] (chronologicalBirthEvent A cutoff u n) := by
  apply measurableSet_of_history_invariant
  intro T U f hf
  simp only [chronologicalBirthEvent, mem_ofPred_eq, chronologicalTags_iso A cutoff hf]

/-- Selection of a chronological label at a given age is measurable by the current step. -/
theorem measurableSet_chronologicalPeelEvent (A : PeelingAlgorithm) (cutoff : ℝ)
    (u : Ulam) (i n : ℕ) :
    MeasurableSet[A.filtration n] (chronologicalPeelEvent A cutoff u i n) := by
  apply measurableSet_of_history_invariant
  intro T U f hf
  simp only [chronologicalPeelEvent, mem_ofPred_eq, selectedChronologicalTag,
    chronologicalTags_iso A cutoff hf, selectedHoleIndex_iso A hf]

/-- The first exploration time at which a sequence of adapted events is detected is a
stopping time. -/
theorem isStoppingTime_firstHistoryEvent {A : PeelingAlgorithm} (S : ℕ → Set Triangulation)
    (hS : ∀ n, MeasurableSet[A.filtration n] (S n)) :
    IsStoppingTime A.filtration (fun T => firstTime fun n => T ∈ S n) := by
  intro n
  have h : {T | firstTime (fun k => T ∈ S k) ≤ (n : WithTop ℕ)} =
      ⋃ k : ℕ, ⋃ _ : k ≤ n, S k := by
    ext T
    simp only [mem_ofPred_eq, mem_iUnion]
    unfold firstTime
    split
    · rename_i hT
      constructor
      · intro hn
        exact ⟨_, WithTop.coe_le_coe.mp hn, Nat.find_spec hT⟩
      · rintro ⟨k, hk, hs⟩
        exact WithTop.coe_le_coe.mpr ((Nat.find_min' hT hs).trans hk)
    · rename_i hT
      simp only [not_exists] at hT
      simp [hT]
  change MeasurableSet[A.filtration n] {T | firstTime (fun k => T ∈ S k) ≤ (n : WithTop ℕ)}
  rw [h]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk =>
    A.filtration.mono hk _ (hS k)

/-- A large daughter identified in chronological order is born at a stopping time. -/
theorem isStoppingTime_chronologicalBirth (A : PeelingAlgorithm) (cutoff : ℝ) (u : Ulam) :
    IsStoppingTime A.filtration
      (fun T => firstTime fun n => T ∈ chronologicalBirthEvent A cutoff u n) :=
  isStoppingTime_firstHistoryEvent _ (measurableSet_chronologicalBirthEvent A cutoff u)

/-- The first selection of a chronological label at each given career age is a stopping time. -/
theorem isStoppingTime_chronologicalPeel (A : PeelingAlgorithm) (cutoff : ℝ) (u : Ulam) (i : ℕ) :
    IsStoppingTime A.filtration
      (fun T => firstTime fun n => T ∈ chronologicalPeelEvent A cutoff u i n) :=
  isStoppingTime_firstHistoryEvent _ (measurableSet_chronologicalPeelEvent A cutoff u i)

end PlanarMapsGrowthFragmentations.Corollary18Node
