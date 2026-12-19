/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaH1
public import PlanarMapsGrowthFragmentations.StageB.LemmaH1Terminal
public import PlanarMapsGrowthFragmentations.StageB.LemmaH1Growth

/-!
# Finite weighted censuses for the annular recursion

The annular cutoff is by number of darts. The disk census only needs a
volume cutoff because its mass will be bounded by the full partition function.
-/

@[expose] public section

open Set
open scoped Classical BigOperators

namespace PlanarMapsGrowthFragmentations
namespace StageB.Corollary26.Annulus

/-- Finite annuli with at most `m` darts, indexed by volume. -/
abbrev BoundedAnnuli (m k p : ℕ) :=
  Σ n : Fin (m + 1), {_a : census n.val k p // 6 * n.val + 4 * (p + k) ≤ m}

/-- Disks with at most `m` inner vertices, indexed by volume. -/
abbrev BoundedDisks (m p : ℕ) :=
  Σ n : Fin (m + 1), triangulations n.val p

noncomputable instance (n k p : ℕ) : Fintype ↑(census n k p) :=
  (census_finite n k p).fintype

noncomputable instance (n p : ℕ) : Fintype ↑(triangulations n p) :=
  (Enumeration.finite_triangulations n p).fintype

/-- The selected representative of a bounded annular class. -/
noncomputable def boundedRep {m k p : ℕ} (a : BoundedAnnuli m k p) : Annulus :=
  Quotient.out a.2.1.val

theorem boundedRep_size {m k p : ℕ} (a : BoundedAnnuli m k p) :
    (boundedRep a).volume = a.1.val ∧ (boundedRep a).innerPerimeter = k ∧
      (boundedRep a).perimeter = p := census_out a.2.1

theorem boundedRep_darts {m k p : ℕ} (a : BoundedAnnuli m k p) :
    Nat.card (boundedRep a).Dart ≤ m := by
  obtain ⟨hn, hk, hp⟩ := boundedRep_size a
  simpa only [(boundedRep a).card_dart, hn, hk, hp] using a.2.2

/-- The finite weighted sum is exactly the truncation used by the recursion. -/
theorem sum_boundedAnnuli (m k p : ℕ) :
    (∑ a : BoundedAnnuli m k p, criticalWeight ^ a.1.val) = truncatedMass m k p := by
  let w (n : ℕ) : ℝ :=
    if 6 * n + 4 * (p + k) ≤ m then criticalWeight ^ n * (census n k p).ncard else 0
  have he (n : Fin (m + 1)) :
      (∑ _a : {a : census n.val k p // 6 * n.val + 4 * (p + k) ≤ m},
        criticalWeight ^ n.val) = w n.val := by
    by_cases h : 6 * n.val + 4 * (p + k) ≤ m
    · have hc : Nat.card {a : census n.val k p // 6 * n.val + 4 * (p + k) ≤ m} =
          (census n.val k p).ncard :=
        Nat.card_congr
          { toFun := Subtype.val
            invFun := fun a => ⟨a, h⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, hc]
      rw [show w n.val = _ from ite_eq_left h, mul_comm]
    · have he : IsEmpty {a : census n.val k p // 6 * n.val + 4 * (p + k) ≤ m} :=
        ⟨fun a => h a.property⟩
      simp [w, h]
  rw [Fintype.sum_sigma]
  change (∑ n : Fin (m + 1), ∑ _a : {a : census n.val k p // 6 * n.val + 4 * (p + k) ≤ m},
    criticalWeight ^ n.val) = _
  simp_rw [he]
  exact Fin.sum_univ_eq_sum_range w (m + 1)

/-- The weight of the finite disk census is bounded by the partition function. -/
theorem sum_boundedDisks_le (m p : ℕ) (hp : 1 ≤ p) :
    (∑ a : BoundedDisks m p, criticalWeight ^ a.1.val) ≤ Z p := by
  let w (n : ℕ) : ℝ := criticalWeight ^ n * (triangulations n p).ncard
  have he (n : Fin (m + 1)) :
      (∑ _a : triangulations n.val p, criticalWeight ^ n.val) = w n.val := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact mul_comm _ _
  rw [Fintype.sum_sigma]
  change (∑ n : Fin (m + 1), ∑ _a : triangulations n.val p, criticalWeight ^ n.val) ≤ _
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range]
  exact (partitionFunction.1 p hp).sum_le_tsum _ (by
    intro i hi
    unfold w criticalWeight
    positivity)

end StageB.Corollary26.Annulus
end PlanarMapsGrowthFragmentations
