/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.StatefulPeeling
public import PlanarMapsGrowthFragmentations.StageB.Lemma25LargestBounds

/-!
# The staged large-hole exploration

Freeze large holes, follow the largest child of a selected large hole, reveal the
descendants of the selected daughter, and continue until the target is hit.
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

open StatefulPeeling PeelingD2 WithHoles

/-- State carried between peeling decisions. The daughter descendants occupy a
consecutive block of the ordered holes. -/
inductive LargeHoleStage where
  | freeze
  | seekDaughter (current : ℕ)
  | revealDaughter (first count continuing : ℕ)
  | descend (current : ℕ)
  | ascend (current : ℕ)
  | success (current : ℕ)
  | failure

/-- Local decision at a prescribed continuing hole. -/
def followDecision (p : ℕ) (q : List ℕ) (i : ℕ) (down : Bool) : LargeHoleStage :=
  match q[i]? with
  | none => .failure
  | some z =>
    if z = p then .success i
    else if down then
      if z < p then .ascend i else .descend i
    else if p / 4 < z ∧ z < p then .ascend i else .failure

/-- Resolve phases which can end without a peel, using only the ordered perimeters. -/
def resolveLargeHoleStage (p : ℕ) (q : List ℕ) : LargeHoleStage → LargeHoleStage
  | .freeze =>
    match q.findIdx? (fun z => decide (z < 32 * p)) with
    | some _ => .freeze
    | none =>
      match q.findIdx? (fun z => decide (z = 32 * p)) with
      | some i => .seekDaughter i
      | none => .failure
  | .seekDaughter i =>
    match q[i]? with
    | some z => if 18 * p < z ∧ z < 46 * p then .seekDaughter i else .failure
    | none => .failure
  | .revealDaughter i (n + 1) j => .revealDaughter i (n + 1) j
  | .revealDaughter _ 0 j => followDecision p q j true
  | .descend i => followDecision p q i true
  | .ascend i => followDecision p q i false
  | .success i => .success i
  | .failure => .failure

/-- The continuing child index, resolving a tie in favor of the first child. -/
def largestChildIndex (i z k : ℕ) : ℕ := if z - k ≤ k + 1 then i else i + 1

/-- Number of holes replacing the peeled hole. -/
def replacementCount : Event → ℕ
  | .close => 0
  | .grow => 1
  | .split _ => 2

/-- All peels use a boundary dart selected by its index within its hole. -/
def largeHoleChoice (p : ℕ) (s : LargeHoleStage) (q : List ℕ) : Option Position :=
  match resolveLargeHoleStage p q s with
  | .freeze => (q.findIdx? (fun z => decide (z < 32 * p))).map fun i => (i, 0)
  | .seekDaughter i | .descend i | .ascend i => some (i, 0)
  | .revealDaughter i _ _ => some (i, 0)
  | .success _ | .failure => none

/-- Update the current hole and the block of descendants of the selected daughter. -/
def largeHoleUpdate (p : ℕ) (s : LargeHoleStage) (q : List ℕ)
    (position : Position) (e : Event) : LargeHoleStage :=
  let i := position.1
  let z := q[i]?.getD 0
  match resolveLargeHoleStage p q s with
  | .freeze => .freeze
  | .seekDaughter _ =>
    match e with
    | .close => .failure
    | .grow => .seekDaughter i
    | .split k =>
      let j := largestChildIndex i z k
      let d := min (k + 1) (z - k)
      if p + 1 ≤ d ∧ d ≤ 2 * p + 1 then
        .revealDaughter (if j = i then i + 1 else i) 1 j
      else if d ≤ p then .seekDaughter j else .failure
  | .revealDaughter first count j =>
    let r := replacementCount e
    .revealDaughter first (count - 1 + r) (if first < j then j - 1 + r else j)
  | .descend _ =>
    match e with
    | .close => .failure
    | .grow => .descend i
    | .split k => .descend (largestChildIndex i z k)
  | .ascend _ =>
    match e with
    | .close => .failure
    | .grow => .ascend i
    | .split k =>
      if min (k + 1) (z - k) ≤ z / 2 then .ascend (largestChildIndex i z k) else .failure
  | .success i => .success i
  | .failure => .failure

/-- The stateful peeling policy implementing the large-hole exploration. -/
def largeHolePolicy (p : ℕ) : Policy LargeHoleStage where
  initial _ := .freeze
  choose := largeHoleChoice p
  update := largeHoleUpdate p

/-- Which hole the policy selects when it terminates successfully. -/
def largeHoleWinner (p : ℕ) (s : LargeHoleStage) (q : List ℕ) : Option ℕ :=
  match resolveLargeHoleStage p q s with
  | .success i => if q[i]? = some p then some i else none
  | _ => none

/-- Success is terminal: the policy takes no further peels once it has selected a winner. -/
theorem largeHoleWinner_stops {p : ℕ} {s : LargeHoleStage} {q : List ℕ} {i : ℕ}
    (h : largeHoleWinner p s q = some i) : largeHoleChoice p s q = none := by
  cases hs : resolveLargeHoleStage p q s <;>
    simp [largeHoleWinner, largeHoleChoice, hs] at h ⊢

/-- A winning index belongs to a hole of exactly the prescribed perimeter. -/
theorem largeHoleWinner_perimeter {p : ℕ} {s : LargeHoleStage} {q : List ℕ} {i : ℕ}
    (h : largeHoleWinner p s q = some i) : q[i]? = some p := by
  cases hs : resolveLargeHoleStage p q s <;> simp [largeHoleWinner, hs] at h
  rename_i j
  by_cases hj : q[j]? = some p
  · have he : j = i := by simpa [hj] using h
    simpa [he] using hj
  · simp [hj] at h

end Lemma25Node
end PlanarMapsGrowthFragmentations
