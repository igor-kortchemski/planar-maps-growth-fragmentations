/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Twigs.ChainKernel

/-!
# Probabilities for replaying a prescribed tree of marked peels
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

open LocallyLargestChainNode PeelingD2 Proposition3Finite

/-- A finite tree of peels. At a split the first branch is the continuing twig. -/
inductive PeelTree where
  | close (size : ℕ)
  | grow (size : ℕ) (next : PeelTree)
  | split (size : ℕ) (next daughter : PeelTree)
  deriving DecidableEq

/-- Perimeter of the hole at the root of a prescribed tree. -/
def PeelTree.size : PeelTree → ℕ
  | .close p | .grow p _ | .split p _ _ => p

/-- Mark prescribed at the root of a tree. -/
def PeelTree.rootMark : PeelTree → ℕ × ℕ
  | .close _ => (0, 0)
  | .grow _ next => (next.size, 0)
  | .split _ next daughter => (next.size, daughter.size)

/-- Product of transition probabilities over all vertices of the prescribed tree. -/
noncomputable def PeelTree.weight : PeelTree → ℝ≥0∞
  | .close p => ENNReal.ofReal (markedKernel p (0, 0))
  | .grow p next => ENNReal.ofReal (markedKernel p (next.size, 0)) * next.weight
  | .split p next daughter =>
    ENNReal.ofReal (markedKernel p (next.size, daughter.size)) *
      (next.weight * daughter.weight)

/-- Match a prescribed peel against the replacement perimeters in their original order.
A tie assigns the first replacement to the continuing twig. -/
def PeelTree.replacement (s : PeelTree) (qs : List ℕ) : Option (List PeelTree) :=
  match s, qs with
  | .close _, [] => some []
  | .grow _ next, [q] => if q = next.size then some [next] else none
  | .split _ next daughter, [q, r] =>
    if (max q r, min q r) = (next.size, daughter.size) then
      if r ≤ q then some [next, daughter] else some [daughter, next]
    else none
  | _, _ => none

/-- The probability product for the work remaining after this peel, with weight zero on a
mismatched mark. -/
noncomputable def PeelTree.replacementWeight (s : PeelTree) (qs : List ℕ) : ℝ≥0∞ :=
  ((s.replacement qs).map fun ts => (ts.map PeelTree.weight).prod).getD 0

/-- The child trees of a prescribed peel all start from positive perimeters. -/
def PeelTree.positiveChildren : PeelTree → Prop
  | .close _ => True
  | .grow _ next => 0 < next.size
  | .split _ next daughter => 0 < next.size ∧ 0 < daughter.size

/-- The product of the weights beyond the first peel. -/
noncomputable def PeelTree.childWeight : PeelTree → ℝ≥0∞
  | .close _ => 1
  | .grow _ next => next.weight
  | .split _ next daughter => next.weight * daughter.weight

private theorem PeelTree.replacementWeight_eq (s : PeelTree) (hs : s.positiveChildren)
    (qs : List ℕ) (hlen : qs.length ≤ 2) (hpos : ∀ q ∈ qs, 0 < q) :
    s.replacementWeight qs =
      s.childWeight * (if mark qs = s.rootMark then 1 else 0) := by
  rcases qs with _ | ⟨q, _ | ⟨r, _ | ⟨z, zs⟩⟩⟩
  · cases s with
    | close p => simp [PeelTree.replacementWeight, PeelTree.replacement, mark,
        PeelTree.childWeight, PeelTree.rootMark]
    | grow p t =>
      simp [PeelTree.positiveChildren] at hs
      simp [PeelTree.replacementWeight, PeelTree.replacement, mark, PeelTree.rootMark,
        PeelTree.childWeight, hs.ne]
    | split p t d =>
      simp [PeelTree.positiveChildren] at hs
      simp [PeelTree.replacementWeight, PeelTree.replacement, mark, PeelTree.rootMark,
        PeelTree.childWeight, hs.1.ne]
  · have hq := hpos q (by simp)
    cases s with
    | close p => simp [PeelTree.replacementWeight, PeelTree.replacement, mark,
        PeelTree.childWeight, PeelTree.rootMark, hq.ne']
    | grow p t =>
      by_cases h : q = t.size <;>
        simp [PeelTree.replacementWeight, PeelTree.replacement, mark, PeelTree.rootMark,
          PeelTree.childWeight, h]
    | split p t d =>
      simp [PeelTree.positiveChildren] at hs
      simp [PeelTree.replacementWeight, PeelTree.replacement, mark, PeelTree.rootMark,
        PeelTree.childWeight, hs.2.ne]
  · have hm : 0 < min q r := lt_min (hpos q (by simp)) (hpos r (by simp))
    cases s with
    | close p => simp [PeelTree.replacementWeight, PeelTree.replacement, mark,
        PeelTree.childWeight, PeelTree.rootMark, hm.ne']
    | grow p t =>
      simp [PeelTree.replacementWeight, PeelTree.replacement, mark, PeelTree.rootMark,
        PeelTree.childWeight, hm.ne']
    | split p t d =>
      let P := (max q r, min q r) = (t.size, d.size)
      change ((if P then if r ≤ q then some [t, d] else some [d, t] else none).map
        (fun ts => (ts.map PeelTree.weight).prod)).getD 0 =
          t.weight * d.weight * (if P then 1 else 0)
      by_cases h : P
      · rw [ite_eq_left h, ite_eq_left h]
        split_ifs <;> simp [mul_comm]
      · simp only [ite_eq_right h, Option.map_none, Option.getD_none, mul_zero]
  · simp at hlen

/-- Averaging the remaining subtree weight at the selected hole gives the original tree weight.
The continuation and daughter are taken in either split order, with a tie counted once. -/
theorem PeelTree.replacement_lintegral (A : PeelingAlgorithm) {T : Triangulation} {n : ℕ}
    {L R : List (List T.Dart)} {c : List T.Dart} (hh : (A.explore T n).holes = L ++ c :: R)
    {k : ℕ} (hk : k < c.length) (hn : A.next T (A.explore T n) = some c[k])
    (s : PeelTree) (hs : s.size = c.length) (hpos : s.positiveChildren) :
    let S := {U : Triangulation | (A.explore T n).Same (A.explore U n)}
    (∫⁻ U in S, s.replacementWeight
        (replacementBlock L.length R.length ((A.explore U (n + 1)).holes.map List.length))
        ∂boltzmann T.perimeter) = boltzmann T.perimeter S * s.weight := by
  dsimp only
  rw [one_step_lintegral reachableRegions A hh hk hn
    (fun qs => s.replacementWeight (replacementBlock L.length R.length qs))]
  have he (e : {e // Admissible c.length e}) :
      s.replacementWeight (replacementPerimeters c.length e.val) =
        s.childWeight * (if mark (replacementPerimeters c.length e.val) = s.rootMark
          then 1 else 0) := by
    refine s.replacementWeight_eq hpos _ ?_ ?_
    · cases e.val <;> simp [replacementPerimeters]
    · have hq := Nat.zero_lt_of_lt hk
      obtain ⟨e, he⟩ := e
      cases e with
      | close => simp [replacementPerimeters]
      | grow => simp [replacementPerimeters]
      | split j =>
        change j < c.length at he
        simp [replacementPerimeters, Nat.sub_pos_of_lt he]
  have hw : s.weight = ENNReal.ofReal (markedKernel s.size s.rootMark) * s.childWeight := by
    cases s <;> simp [PeelTree.weight, PeelTree.size, PeelTree.rootMark, PeelTree.childWeight]
  rw [hw, hs, markedKernel_eq_tsum (Nat.zero_lt_of_lt hk), ← ENNReal.tsum_mul_right]
  congr 1
  apply tsum_congr
  intro e
  have hb := replacementBlock_append (L.map List.length)
    (replacementPerimeters c.length e.val) (R.map List.length)
  simp only [List.length_map] at hb
  rw [hb, he]
  split_ifs <;> simp [mul_comm]

end Lemma17Node
end PlanarMapsGrowthFragmentations
