/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Twigs.CellSystemCareers
public import PlanarMapsGrowthFragmentations.Twigs.CellSystemDriving

/-!
# Products of transition weights along the twigs of a finite tree
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

open PeelingD2 Proposition3Finite

private theorem markedKernel_nonneg (p : ℕ) (z : ℕ × ℕ) : 0 ≤ markedKernel p z := by
  by_cases hp : p = 0
  · subst p
    simp only [markedKernel, ite_true]
    split_ifs <;> positivity
  · have hq : 0 < p := Nat.pos_of_ne_zero hp
    rw [markedKernel, ite_eq_right hp]
    refine add_nonneg (add_nonneg ?_ ?_) (Finset.sum_nonneg fun k hk => ?_)
    · split_ifs
      · exact eventWeight_nonneg hq (E := .grow) trivial
      · exact le_rfl
    · split_ifs with h
      · exact eventWeight_nonneg hq (E := .close) h.1
      · exact le_rfl
    · split_ifs
      · exact eventWeight_nonneg hq (E := .split k) (Finset.mem_range.mp hk)
      · exact le_rfl

private theorem atStep_shift (s : Option PeelTree) (k : ℕ) :
    PeelTree.atStep s (k + 1) = PeelTree.atStep (s.bind PeelTree.next) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun t => t.bind PeelTree.next) ih

/-- At the next step the career of the mother follows her continuing subtree. -/
theorem PeelTree.career_succ (s : Option PeelTree) (k : ℕ) :
    PeelTree.career s (k + 1) = PeelTree.career (s.bind PeelTree.next) k := by
  simp only [PeelTree.career, atStep_shift]

@[simp] theorem PeelTree.career_none (k : ℕ) : PeelTree.career none k = (0, 0) := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [PeelTree.career_succ, Option.bind_none] using ih

@[simp] theorem PeelTree.career_start (s : PeelTree) :
    (PeelTree.career (some s) 0).1 = s.size := rfl

/-- After the prescribed number of peels the twig is at zero and has no more births. -/
theorem PeelTree.career_eq_zero {s : PeelTree} {k : ℕ} (hk : s.duration ≤ k) :
    PeelTree.career (some s) k = (0, 0) := by
  induction s generalizing k with
  | close p =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by
      simp only [PeelTree.duration] at hk
      omega)
    rw [PeelTree.career_succ]
    exact PeelTree.career_none k
  | grow p s ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by
      simp only [PeelTree.duration] at hk
      omega)
    rw [PeelTree.career_succ]
    exact ih (by simpa [PeelTree.duration] using hk)
  | split p s t ih _ =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by
      simp only [PeelTree.duration] at hk
      omega)
    rw [PeelTree.career_succ]
    exact ih (by simpa [PeelTree.duration] using hk)

/-- Product along the continuing twig, through its final peel. -/
noncomputable def PeelTree.twigWeight (s : PeelTree) : ℝ≥0∞ :=
  ∏ k ∈ Finset.range s.duration, ENNReal.ofReal
    (markedKernel (PeelTree.career (some s) k).1
      ((PeelTree.career (some s) (k + 1)).1, (PeelTree.career (some s) k).2))

/-- The probability of a completely prescribed twig career at its own starting perimeter. -/
theorem PeelTree.twigWeight_eq_probability {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Ω → Ulam → ℕ → ℕ → ℕ × ℕ}
    (hD : IsMarkedDriving D μ) (u : Ulam) (s : PeelTree) :
    μ {ω | D ω u s.size = PeelTree.career (some s)} = s.twigWeight := by
  rw [markedDriving_complete_probability hD u s.size s.duration _ (s.career_start)
    (fun _ => PeelTree.career_eq_zero), PeelTree.twigWeight, ENNReal.ofReal_prod_of_nonneg]
  exact fun _ _ => markedKernel_nonneg _ _

private theorem PeelTree.twigWeight_close_eq (p : ℕ) :
    (PeelTree.close p).twigWeight = ENNReal.ofReal (markedKernel p (0, 0)) := by
  simp [PeelTree.twigWeight, PeelTree.duration,
    PeelTree.next, PeelTree.career, PeelTree.atStep, PeelTree.size, PeelTree.daughter]

private theorem PeelTree.twigWeight_grow_eq (p : ℕ) (s : PeelTree) :
    (PeelTree.grow p s).twigWeight =
      ENNReal.ofReal (markedKernel p (s.size, 0)) * s.twigWeight := by
  rw [PeelTree.twigWeight, PeelTree.duration, Finset.prod_range_succ']
  simp only [PeelTree.career_succ (some (.grow p s)), Option.bind_some, PeelTree.next]
  rw [mul_comm]
  rfl

private theorem PeelTree.twigWeight_split_eq (p : ℕ) (s t : PeelTree) :
    (PeelTree.split p s t).twigWeight =
      ENNReal.ofReal (markedKernel p (s.size, t.size)) * s.twigWeight := by
  rw [PeelTree.twigWeight, PeelTree.duration, Finset.prod_range_succ']
  simp only [PeelTree.career_succ (some (.split p s t)), Option.bind_some, PeelTree.next]
  rw [mul_comm]
  rfl

/-- Factor the product of all peel weights into the root twig's weight and the products
for its ranked daughter trees. -/
theorem PeelTree.weight_eq_twigs (s : PeelTree) :
    s.weight = s.twigWeight * (s.ranked.map PeelTree.weight).prod := by
  have he : (s.ranked.map PeelTree.weight).prod = (s.daughters.map PeelTree.weight).prod :=
    ((List.mergeSort_perm _ _).map PeelTree.weight).prod_eq
  rw [he]
  clear he
  induction s with
  | close p => simp [PeelTree.weight, PeelTree.daughters, PeelTree.twigWeight_close_eq]
  | grow p s ih =>
    rw [PeelTree.weight, PeelTree.twigWeight_grow_eq, PeelTree.daughters, ih]
    ac_rfl
  | split p s t ih _ =>
    rw [PeelTree.weight, PeelTree.twigWeight_split_eq, PeelTree.daughters, ih,
      List.map_cons, List.prod_cons]
    ac_rfl

end Lemma17Node
end PlanarMapsGrowthFragmentations
