/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Data.List.Forall2
public import PlanarMapsGrowthFragmentations.Twigs.CellSystemMapProbability

/-!
# Finite peel trees and the genealogy of the cycles
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

open WithHoles PeelingD2 Proposition3Finite Twigs LocallyLargestChainNode

/-- A prescribed peel tree fits a recorded cycle if it has that perimeter and recursively
fits its ordered children. -/
def PeelTree.Fits (A : PeelingAlgorithm) (T : Triangulation) :
    PeelTree → (ℕ × List T.Dart) → Prop
  | .close p, x => p = x.2.length ∧ A.children T x = []
  | .grow p s, x => p = x.2.length ∧ ∃ y, A.children T x = [y] ∧ s.Fits A T y
  | .split p s t, x => p = x.2.length ∧
      ∃ y z, A.children T x = [y, z] ∧ s.Fits A T y ∧ t.Fits A T z

/-- The perimeter of a fitting tree is the perimeter of the cycle it fits. -/
theorem PeelTree.size_eq_of_fits {A : PeelingAlgorithm} {T : Triangulation}
    {s : PeelTree} {x : ℕ × List T.Dart} (h : s.Fits A T x) :
    s.size = x.2.length := by
  cases s <;> exact h.1

/-- At the end of a finite exploration, every recorded cycle has a positive peel tree. -/
theorem exists_positive_fits {A : PeelingAlgorithm} {T : Triangulation} {N : ℕ}
    (hN : (A.explore T N).holes = []) {x : ℕ × List T.Dart} (hx : Recorded A x) :
    ∃ s : PeelTree, s.Positive ∧ s.Fits A T x := by
  suffices H : ∀ l : ℕ, ∀ x : ℕ × List T.Dart, N - x.1 = l → Recorded A x →
      ∃ s : PeelTree, s.Positive ∧ s.Fits A T x from H _ _ rfl hx
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro x hl hx
    have hp := (peeled_of_ends hN hx).2
    have hpos : 0 < x.2.length := List.length_pos_iff.mpr hx.ne_nil
    have child (y : ℕ × List T.Dart) (hy : y ∈ A.children T x) :
        ∃ s : PeelTree, s.Positive ∧ s.Fits A T y := by
      have hy' := hx.child hy
      have ht := child_time_lt hp hy
      have hN' := (peeled_of_ends hN hy').1
      exact ih (N - y.1) (by omega) y rfl hy'
    rcases children_cases A x with ⟨m, d, hd, ha, hn, hc⟩ | ⟨h, -⟩
    · rcases newCycles_cases hd with ⟨he, -⟩ | ⟨y, he, -⟩ | ⟨y, z, he, -⟩
      · exact ⟨.close x.2.length, hpos, rfl, by simpa [he] using hc⟩
      · rw [he] at hc
        obtain ⟨s, hs, hs'⟩ := child (m + 1, y) (by simp [hc])
        exact ⟨.grow x.2.length s, ⟨hpos, hs⟩, rfl, (m + 1, y), hc, hs'⟩
      · rw [he] at hc
        obtain ⟨s, hs, hs'⟩ := child (m + 1, y) (by simp [hc])
        obtain ⟨t, ht, ht'⟩ := child (m + 1, z) (by simp [hc])
        exact ⟨.split x.2.length s t, ⟨hpos, hs, ht⟩, rfl, (m + 1, y), (m + 1, z),
          hc, hs', ht'⟩
    · exact (hp.elim fun m hm => h m hm).elim

/-- The ordered genealogy determines the fitting tree uniquely. -/
theorem fits_unique {A : PeelingAlgorithm} {T : Triangulation} {s t : PeelTree}
    {x : ℕ × List T.Dart} (hs : s.Fits A T x) (ht : t.Fits A T x) : s = t := by
  induction s generalizing t x with
  | close p =>
    obtain ⟨hpx, hc⟩ := hs
    cases t with
    | close q => exact congrArg PeelTree.close (hpx.trans ht.1.symm)
    | grow q u => obtain ⟨_, y, hy, _⟩ := ht; rw [hc] at hy; cases hy
    | split q u v => obtain ⟨_, y, z, hy, _, _⟩ := ht; rw [hc] at hy; cases hy
  | grow p s ih =>
    obtain ⟨hpx, y, hc, hy⟩ := hs
    cases t with
    | close q => have h := ht.2; rw [hc] at h; cases h
    | grow q t =>
      obtain ⟨hqx, z, hz, ht⟩ := ht
      rw [hc, List.cons.injEq] at hz
      obtain rfl := hz.1
      rw [ih hy ht, hpx.trans hqx.symm]
    | split q t u =>
      obtain ⟨_, z, w, hz, _, _⟩ := ht
      rw [hc] at hz
      cases hz
  | split p s₁ s₂ ih₁ ih₂ =>
    obtain ⟨hpx, y, z, hc, hy, hz⟩ := hs
    cases t with
    | close q => have h := ht.2; rw [hc] at h; cases h
    | grow q a => obtain ⟨_, w, h, _⟩ := ht; rw [hc] at h; cases h
    | split q a b =>
      obtain ⟨hqx, v, w, h, hv, hw⟩ := ht
      rw [hc] at h
      obtain ⟨rfl, rfl⟩ : y = v ∧ z = w := by simpa using h
      rw [ih₁ hy hv, ih₂ hz hw, hpx.trans hqx.symm]

end Lemma17Node
end PlanarMapsGrowthFragmentations
