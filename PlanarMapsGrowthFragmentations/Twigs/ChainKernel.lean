/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Twigs.Basic
public import PlanarMapsGrowthFragmentations.Peeling.ReachableRegions
public import PlanarMapsGrowthFragmentations.Proofs.Proposition3FiniteConditional

/-!
# The marked transition law at a peeled hole
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace LocallyLargestChainNode

open PeelingD2 Proposition3Finite WithHoles

/-- The two largest perimeters, padded with zero when a child is absent. -/
def mark : List ℕ → ℕ × ℕ
  | a :: b :: _ => (max a b, min a b)
  | [a] => (a, 0)
  | [] => (0, 0)

private def eventEquiv (q : ℕ) :
    {e // Admissible q e} ≃ ({_u : Unit // q = 2} ⊕ (Unit ⊕ Fin q)) where
  toFun
    | ⟨.close, h⟩ => .inl ⟨(), h⟩
    | ⟨.grow, _⟩ => .inr (.inl ())
    | ⟨.split k, h⟩ => .inr (.inr ⟨k, h⟩)
  invFun
    | .inl u => ⟨.close, u.property⟩
    | .inr (.inl _) => ⟨.grow, trivial⟩
    | .inr (.inr k) => ⟨.split k, k.isLt⟩
  left_inv := by rintro ⟨e, he⟩; cases e <;> rfl
  right_inv := by rintro (⟨⟨⟩, _⟩ | ⟨⟩ | ⟨_, _⟩) <;> rfl

private theorem tsum_events (q : ℕ) (F : Event → ℝ≥0∞) :
    (∑' e : {e // Admissible q e}, F e.val) =
      F .grow + (if q = 2 then F .close else 0) +
        ∑ k ∈ Finset.range q, F (.split k) := by
  classical
  rw [← (eventEquiv q).symm.tsum_eq, tsum_fintype, Fintype.sum_sum_type, Fintype.sum_sum_type]
  change (∑ _ : {_u : Unit // q = 2}, F .close) +
    ((∑ _ : Unit, F .grow) + ∑ k : Fin q, F (.split k)) = _
  simp only [Fintype.sum_unique]
  rw [Fin.sum_univ_eq_sum_range (fun k => F (.split k)) q]
  by_cases h : q = 2
  · have : Unique {_u : Unit // q = 2} :=
      ⟨⟨(), h⟩, fun u => Subtype.ext (Subsingleton.elim u.val ())⟩
    rw [Fintype.sum_unique, ite_eq_left h]
    ac_rfl
  · have : IsEmpty {_u : Unit // q = 2} := ⟨fun u => h u.property⟩
    rw [Fintype.sum_empty, ite_eq_right h, zero_add, add_zero]

/-- Summing the probabilities of the ordered peeling events with a given mark gives
the marked transition weight. -/
theorem markedKernel_eq_tsum {q : ℕ} (hq : 0 < q) (z : ℕ × ℕ) :
    ENNReal.ofReal (markedKernel q z) =
      ∑' e : {e // Admissible q e}, if mark (replacementPerimeters q e.val) = z
        then ENNReal.ofReal (eventWeight q e.val) else 0 := by
  have hg : 0 ≤ (if z = (q + 1, 0) then bNew q else 0) := by
    split_ifs
    · exact eventWeight_nonneg hq (E := .grow) trivial
    · exact le_rfl
  have hc : 0 ≤ (if q = 2 ∧ z = (0, 0) then bClose else 0) := by
    split_ifs with h
    · exact eventWeight_nonneg hq (E := .close) h.1
    · exact le_rfl
  have hs (k : ℕ) (hk : k ∈ Finset.range q) :
      0 ≤ (if z = (max (k + 1) (q - k), min (k + 1) (q - k)) then bSplit q k else 0) := by
    split_ifs
    · exact eventWeight_nonneg hq (E := .split k) (Finset.mem_range.mp hk)
    · exact le_rfl
  rw [tsum_events q (fun e => if mark (replacementPerimeters q e) = z
    then ENNReal.ofReal (eventWeight q e) else 0), markedKernel, ite_eq_right hq.ne',
    ENNReal.ofReal_add (add_nonneg hg hc) (Finset.sum_nonneg hs),
    ENNReal.ofReal_add hg hc, ENNReal.ofReal_sum_of_nonneg hs]
  simp only [mark, replacementPerimeters, eventWeight, apply_ite ENNReal.ofReal,
    ENNReal.ofReal_zero]
  rw [ite_and]
  simp only [eq_comm (a := z)]
  congr 1

/-- Extract the replacement perimeters from the ordered list after peeling. -/
def replacementBlock (left right : ℕ) (qs : List ℕ) : List ℕ :=
  (qs.drop left).take (qs.length - left - right)

theorem replacementBlock_append (L B R : List ℕ) :
    replacementBlock L.length R.length (L ++ B ++ R) = B := by
  unfold replacementBlock
  have hlen : (L ++ B ++ R).length - L.length - R.length = B.length := by
    simp only [List.length_append]
    omega
  rw [hlen, List.append_assoc, List.drop_left, List.take_left]

/-- On a history that peels any given hole, the two ordered successor perimeters of that
hole, sorted and padded by zero, have the marked transition law. -/
theorem marked_one_step (A : PeelingAlgorithm)
    {T : Triangulation} {n : ℕ} {L R : List (List T.Dart)} {c : List T.Dart}
    (hh : (A.explore T n).holes = L ++ c :: R) {k : ℕ} (hk : k < c.length)
    (hn : A.next T (A.explore T n) = some c[k]) (z : ℕ × ℕ) :
    let S := {U : Triangulation | (A.explore T n).Same (A.explore U n)}
    (∫⁻ U in S, if mark (replacementBlock L.length R.length
      ((A.explore U (n + 1)).holes.map List.length)) = z then 1 else 0
      ∂boltzmann T.perimeter) =
      boltzmann T.perimeter S * ENNReal.ofReal (markedKernel c.length z) := by
  dsimp only
  rw [one_step_lintegral reachableRegions A hh hk hn (fun qs =>
    if mark (replacementBlock L.length R.length qs) = z then 1 else 0),
    markedKernel_eq_tsum (Nat.zero_lt_of_lt hk)]
  congr 1
  apply tsum_congr
  intro e
  have hb : replacementBlock L.length R.length
      (L.map List.length ++ replacementPerimeters c.length e.val ++ R.map List.length) =
        replacementPerimeters c.length e.val := by
    simpa only [List.length_map] using replacementBlock_append (L.map List.length)
      (replacementPerimeters c.length e.val) (R.map List.length)
  rw [hb]
  split_ifs <;> simp

end LocallyLargestChainNode
end PlanarMapsGrowthFragmentations
