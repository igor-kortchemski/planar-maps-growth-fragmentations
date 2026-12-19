/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaH2Cost
public import PlanarMapsGrowthFragmentations.StageB.LemmaH2Successor
public import PlanarMapsGrowthFragmentations.StageB.LemmaH2Trial

/-!
# Ordered branches of the frozen UIPT daughter trial
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Real

namespace PlanarMapsGrowthFragmentations
namespace LemmaH2

open PeelingD2 Proposition3Finite Proposition3Infinite WithHoles Lemma25Node

/-- The oriented peel and index of the continued child for a trial branch. -/
def daughterOutcome (p q : ℕ) : DaughterBranch p → Event × ℕ
  | .inl _ => (.grow, 0)
  | .inr (.inl k) => (.split (if k.2 then q - 1 - k.1 else k.1), if k.2 then 0 else 1)
  | .inr (.inr k) => (.split (if k.2 then q - 1 - k.1 else k.1), if k.2 then 0 else 1)

/-- The reference perimeter of the continued child, including at the winning jump. -/
def daughterChild (p z : ℕ) : DaughterBranch p → ℕ
  | .inl _ => z + 1
  | .inr (.inl k) => z - k.1
  | .inr (.inr k) => z - k.1

theorem daughterOutcome_injective {p q : ℕ} (hp : 1 ≤ p) (hq : 18 * p < q) :
    Function.Injective (fun a : DaughterBranch p => (daughterOutcome p q a).1) := by
  intro a b hab
  rcases a with ⟨⟩ | (⟨a, f⟩ | ⟨a, f⟩) <;>
    rcases b with ⟨⟩ | (⟨b, g⟩ | ⟨b, g⟩)
  all_goals
    try solve | rfl | simp [daughterOutcome] at hab
  all_goals
    have ha := a.property
    have hb := b.property
    simp only [Finset.mem_range, Finset.mem_Ico] at ha hb
    cases f <;> cases g <;> simp [daughterOutcome] at hab ⊢
  all_goals
    first | omega | exact Subtype.ext (by omega)

private theorem ordered_split_data {q k : ℕ} (hk : k < q) (flip : Bool) :
    let e := Event.split (if flip then q - 1 - k else k)
    let L := replacementPerimeters q e
    ∃ hj : (if flip then 0 else 1 : ℕ) < L.length,
      L[if flip then 0 else 1]'hj = q - k ∧
        (if flip then L = [q - k, k + 1] else L = [k + 1, q - k]) ∧
        eventWeight q e * (cycleWeight (q - k) / cycleWeight q) =
          spineDown k * (spineWeight (q - k) / spineWeight q) := by
  cases flip
  · refine ⟨by simp [replacementPerimeters], rfl, rfl, ?_⟩
    simpa [eventWeight, ← mul_div_assoc] using marked_split_eq hk
  · dsimp [replacementPerimeters, eventWeight]
    have ha : q - 1 - k + 1 = q - k := by omega
    have hb : q - (q - 1 - k) = k + 1 := by omega
    have he : bSplit q (q - 1 - k) = bSplit q k := by
      unfold bSplit
      rw [ha, hb, mul_comm]
    refine ⟨by simp, ha, by rw [ha, hb], ?_⟩
    rw [he, ← mul_div_assoc]
    exact marked_split_eq hk

theorem daughterOutcome_data {p b z : ℕ} (hz : (daughterTrial p).live z)
    (a : DaughterBranch p) :
    let q := b + z
    let e := (daughterOutcome p q a).1
    let j := (daughterOutcome p q a).2
    let L := replacementPerimeters q e
    ∃ hj : j < L.length,
      L[j]'hj = b + daughterChild p z a ∧
      eventWeight q e * (cycleWeight (b + daughterChild p z a) / cycleWeight q) =
        daughterBranchWeight p b z a := by
  have hz' : 18 * p < z := hz.1
  rcases a with ⟨⟩ | (⟨k, f⟩ | ⟨k, f⟩)
  · refine ⟨by simp [daughterOutcome, replacementPerimeters], rfl, ?_⟩
    simpa only [daughterChild, daughterBranchWeight, daughterOutcome, eventWeight,
      ← Nat.add_assoc, ← mul_div_assoc] using marked_grow_eq (z := b + z) (by omega)
  all_goals
    have hk := k.property
    simp only [Finset.mem_range, Finset.mem_Ico] at hk
    have hs : k.val < z := by omega
    obtain ⟨hj, hL, _, hw⟩ := ordered_split_data (q := b + z) (k := k.val) (by omega) f
    have hh : b + z - k.val = b + (z - k.val) := by omega
    refine ⟨hj, ?_, ?_⟩
    · simpa only [daughterOutcome, daughterChild, hh] using hL
    · simpa only [daughterChild, daughterBranchWeight, daughterOutcome, hh] using hw

/-- The active hole has the translated perimeter and bounded accumulated cost.
Every other hole is frozen and has cost at most the common stopping budget. -/
def FrozenTrialState (p b z t i : ℕ) (pairs : List (ℕ × ℝ)) : Prop :=
  ∃ (L R : List (ℕ × ℝ)) (y : ℝ), L.length = i ∧
    pairs = L ++ (b + z, y) :: R ∧
    y ≤ (2 * (t : ℝ) + 32 * (p : ℝ) - z) / (16 * (p : ℝ)) ∧
    ∀ x ∈ L ++ R, x.1 < 3 * p ∧ x.2 ≤ (2 * (t : ℝ) + 16 * (p : ℝ)) / (16 * (p : ℝ)) + 1

/-- At time zero only the original boundary is active. -/
theorem frozenTrialState_start (p b : ℕ) :
    FrozenTrialState p b (32 * p) 0 0 [(b + 32 * p, 0)] := by
  refine ⟨[], [], 0, rfl, rfl, ?_, by simp⟩
  simp

/-- Any last peel from a retained history keeps all frontiers inside the cost budget,
including when that peel exits the trial band or marks the smaller child. -/
theorem FrozenTrialState.stop_cost {p b z t i : ℕ} {l : List (ℕ × ℝ)}
    (hh : FrozenTrialState p b z t i l) (hp : 1 ≤ p) (hz : 16 * p ≤ z) (e : Event) :
    ∀ x ∈ stepPairs i e l, x.2 ≤ (2 * (t : ℝ) + 16 * (p : ℝ)) / (16 * (p : ℝ)) + 1 := by
  obtain ⟨L, R, y, hi, rfl, hy, hrest⟩ := hh
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hz' : 16 * (p : ℝ) ≤ z := by exact_mod_cast hz
  have hcost : y ≤ (2 * (t : ℝ) + 16 * (p : ℝ)) / (16 * (p : ℝ)) :=
    hy.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  rw [← hi, stepPairs_append]
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · exact (hrest _ (List.mem_append_left _ hx)).2
    · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
      exact add_le_add hcost (stepCost_le_one _ _)
  · exact (hrest _ (List.mem_append_right _ hx)).2

/-- The same budget bounds the frontiers at a retained state before its next peel. -/
theorem FrozenTrialState.cost {p b z t i : ℕ} {l : List (ℕ × ℝ)}
    (hh : FrozenTrialState p b z t i l) (hp : 1 ≤ p) (hz : 16 * p ≤ z) :
    ∀ x ∈ l, x.2 ≤ (2 * (t : ℝ) + 16 * (p : ℝ)) / (16 * (p : ℝ)) + 1 := by
  obtain ⟨L, R, y, _, rfl, hy, hrest⟩ := hh
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hz' : 16 * (p : ℝ) ≤ z := by exact_mod_cast hz
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact (hrest _ (List.mem_append_left _ hx)).2
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact (hy.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))).trans
        (le_add_of_nonneg_right zero_le_one)
    · exact (hrest _ (List.mem_append_right _ hx)).2

/-- Continuing at the designated child preserves the cost invariant. The condition on
the smaller children exactly ensures they stay frozen. -/
theorem FrozenTrialState.continue {p b z z' t i : ℕ} {l : List (ℕ × ℝ)}
    (hh : FrozenTrialState p b z t i l) (hp : 1 ≤ p) (hz : 16 * p ≤ z) (hup : z' ≤ z + 1)
    (e : Event) {L' R' : List ℕ}
    (hchild : childLengths (b + z) e = L' ++ (b + z') :: R')
    (hsmall : ∀ q ∈ L' ++ R', q < 3 * p) :
    FrozenTrialState p b z' (t + 1) (i + L'.length) (stepPairs i e l) := by
  have hold := hh
  obtain ⟨L, R, y, hi, hlist, hy, hrest⟩ := hh
  let f (q : ℕ) := (q, y + stepCost (b + z) q)
  have he : stepPairs i e l = (L ++ L'.map f) ++ f (b + z') :: (R'.map f ++ R) := by
    rw [hlist, ← hi, stepPairs_append]
    change L ++ (childLengths (b + z) e).map f ++ R = _
    rw [hchild, List.map_append, List.map_cons]
    simp only [List.append_assoc, List.cons_append]
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hcard : (0 : ℝ) < 16 * p := by positivity
  have hs := stepCost_le_displacement (m := 16 * p) (z := b + z) (y := b + z')
    (by omega) (by omega) (by omega)
  push_cast at hs
  have hy' : y + stepCost (b + z) (b + z') ≤
      (2 * ((t + 1 : ℕ) : ℝ) + 32 * (p : ℝ) - z') / (16 * (p : ℝ)) := by
    have hh := add_le_add hy hs
    rw [← add_div] at hh
    push_cast
    exact hh.trans_eq (by congr 1; ring)
  refine ⟨L ++ L'.map f, R'.map f ++ R, y + stepCost (b + z) (b + z'), ?_, he, hy', ?_⟩
  · simp only [List.length_append, List.length_map, hi]
  · intro x hx
    have hbound := hold.stop_cost hp hz e x (he ▸ List.mem_append.mpr (by
      rcases List.mem_append.mp hx with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)))
    have hbudget : x.2 ≤ (2 * ((t + 1 : ℕ) : ℝ) + 16 * (p : ℝ)) / (16 * (p : ℝ)) + 1 :=
      hbound.trans (add_le_add_left (div_le_div_of_nonneg_right
        (by push_cast; linarith) hcard.le) 1)
    refine ⟨?_, hbudget⟩
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact (hrest _ (List.mem_append_left _ hx)).1
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        exact hsmall _ (List.mem_append_left _ hq)
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        exact hsmall _ (List.mem_append_right _ hq)
      · exact (hrest _ (List.mem_append_right _ hx)).1

/-- The active pair is at the designated position. Every other position is below the
freezing threshold. -/
theorem FrozenTrialState.position {p b z t i : ℕ} {l : List (ℕ × ℝ)}
    (hh : FrozenTrialState p b z t i l) :
    (∃ y, l[i]? = some (b + z, y)) ∧ ∀ k ≠ i, ∀ x, l[k]? = some x → x.1 < 3 * p := by
  obtain ⟨L, R, y, hi, rfl, _, hrest⟩ := hh
  refine ⟨⟨y, ?_⟩, ?_⟩
  · rw [← hi, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  · intro k hki x hx
    by_cases h : k < L.length
    · rw [List.getElem?_append_left h] at hx
      exact (hrest _ (List.mem_append_left _ (List.mem_of_getElem? hx))).1
    · have hL : L.length ≤ k := Nat.le_of_not_gt h
      rw [List.getElem?_append_right hL] at hx
      have hh : k - L.length = (k - L.length - 1) + 1 := by omega
      rw [hh, List.getElem?_cons_succ] at hx
      exact (hrest _ (List.mem_append_right _ (List.mem_of_getElem? hx))).1

/-- Child offsets in an ordered peel identify their exact pair in the new list. -/
theorem FrozenTrialState.child_position {p b z t i : ℕ} {l : List (ℕ × ℝ)}
    (hh : FrozenTrialState p b z t i l) (e : Event) {k : ℕ} {q : ℕ}
    (hk : (childLengths (b + z) e)[k]? = some q) :
    ∃ c, (stepPairs i e l)[i + k]? = some (q, c) := by
  obtain ⟨L, R, y, hi, rfl, _, _⟩ := hh
  refine ⟨y + stepCost (b + z) q, ?_⟩
  have hlen := (List.getElem?_eq_some_iff.mp hk).choose
  rw [← hi, stepPairs_append, List.append_assoc, List.getElem?_append_right (by omega),
    show L.length + k - L.length = k by omega, List.getElem?_append_left
      (by simpa only [childPairs, List.length_map] using hlen), childPairs, List.getElem?_map, hk]
  rfl

/-- Different ordered outcomes give different successor pair lists at a fixed active
position, even if their unordered collections of child perimeters agree. -/
theorem FrozenTrialState.step_injective {p b z t i : ℕ} {l : List (ℕ × ℝ)}
    (hh : FrozenTrialState p b z t i l) : Function.Injective (fun e => stepPairs i e l) := by
  obtain ⟨L, R, y, hi, rfl, _, _⟩ := hh
  intro e e' h
  change stepPairs i e (L ++ (b + z, y) :: R) = stepPairs i e' (L ++ (b + z, y) :: R) at h
  rw [← hi, stepPairs_append, stepPairs_append] at h
  have hmid : childPairs (b + z, y) e = childPairs (b + z, y) e' := by
    simpa only [List.append_cancel_left_eq, List.append_cancel_right_eq] using h
  have hlen := congrArg (List.map Prod.fst) hmid
  have hch (d : Event) : (childPairs (b + z, y) d).map Prod.fst = childLengths (b + z) d := by
    simp [childPairs, List.map_map, Function.comp_def]
  rw [hch, hch] at hlen
  cases e <;> cases e' <;> simp_all [childLengths]

end LemmaH2
end PlanarMapsGrowthFragmentations
