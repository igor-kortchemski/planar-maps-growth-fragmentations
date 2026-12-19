/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.Ell3Rank
public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# The finite cubic rearrangement inequality

The proof removes inversions by permutations, using the cubic Monge inequality.
-/

@[expose] public section

open Set Function
open Equiv Equiv.Perm Finset OrderDual

namespace PlanarMapsGrowthFragmentations

namespace NodeB2

private theorem cube_monge {a b c d : ℝ} (hab : b ≤ a) (hcd : d ≤ c) :
    |a - c| ^ 3 + |b - d| ^ 3 ≤ |a - d| ^ 3 + |b - c| ^ 3 := by
  rcases abs_cases (a - c) with hac | hac <;>
    rcases abs_cases (b - d) with hbd | hbd <;>
    rcases abs_cases (a - d) with had | had <;>
    rcases abs_cases (b - c) with hbc | hbc <;>
    rw [hac.1, hbd.1, had.1, hbc.1]
  all_goals
    first
    | nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
        sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]
    | {
      have hsum : 0 ≤ a + b - c - d := by linarith
      have hp : 0 ≤ 3 * (a - b) * (c - d) * (a + b - c - d) := by positivity
      have hid : (a - d) ^ 3 + (b - c) ^ 3 - ((a - c) ^ 3 + (b - d) ^ 3) =
          3 * (a - b) * (c - d) * (a + b - c - d) := by ring
      rw [← sub_nonneg, hid]
      exact hp
    }
    | {
      have hsum : 0 ≤ -(a + b - c - d) := by linarith
      have hsum' : a + b - c - d ≤ 0 := by linarith
      have hq : 0 ≤ 3 * (a - b) * (c - d) := by positivity
      have hz : 3 * (a - b) * (c - d) * (a + b - c - d) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hq hsum'
      have hp : 0 ≤ -3 * (a - b) * (c - d) * (a + b - c - d) := by linarith
      have hid : (-(a - d)) ^ 3 + (-(b - c)) ^ 3 -
          ((-(a - c)) ^ 3 + (-(b - d)) ^ 3) =
          -3 * (a - b) * (c - d) * (a + b - c - d) := by ring
      rw [← sub_nonneg, hid]
      exact hp
    }

/-- Sorting two finite families in the same order minimizes their cubic `ℓ³` cost. -/
theorem cube_sum_antitone_le_comp_perm {ι : Type*} [LinearOrder ι] [Fintype ι]
    (a b : ι → ℝ) (ha : Antitone a) (hb : Antitone b) (σ : Equiv.Perm ι) :
    (∑ i, |a i - b i| ^ 3) ≤ ∑ i, |a i - b (σ i)| ^ 3 := by
  classical
  have hm : MonovaryOn a b (Set.univ : Set ι) := by
    intro i _ j _ hij
    apply ha
    by_contra hnot
    have hij' : i < j := lt_of_not_ge hnot
    exact (not_lt_of_ge (hb hij'.le)) hij
  have H : ∀ s : Finset ι, MonovaryOn a b s → ∀ σ : Equiv.Perm ι,
      {x | σ x ≠ x} ⊆ s → (∑ i ∈ s, |a i - b i| ^ 3) ≤
        ∑ i ∈ s, |a i - b (σ i)| ^ 3 := by
    intro s hfg σ hσ
    induction s using induction_on_max_value fun i ↦ toLex (b i, a i) generalizing σ with
    | empty => simp only [le_rfl, Finset.sum_empty]
    | insert i s has hamax hind =>
      set τ : Perm ι := σ.trans (swap i (σ i)) with hτ
      have hτs : {x | τ x ≠ x} ⊆ s := by
        intro x hx
        simp only [τ, Ne, Set.mem_ofPred_eq, Equiv.swap_comp_apply] at hx
        split_ifs at hx with h₁ h₂
        · obtain rfl | hix := eq_or_ne x i
          · contradiction
          · exact mem_of_mem_insert_of_ne (hσ fun h ↦ hix <| h.symm.trans h₁) hix
        · exact (hx <| σ.injective h₂.symm).elim
        · exact mem_of_mem_insert_of_ne (hσ hx) (ne_of_apply_ne _ h₂)
      specialize hind (hfg.subset <| Finset.subset_insert _ _) τ hτs
      simp_rw [sum_insert has]
      grw [hind]
      obtain hσi | hσi := eq_or_ne i (σ i)
      · rw [hτ, ← hσi, swap_self, trans_refl]
      have h1s : σ.symm i ∈ s := by
        rw [Ne, ← inv_eq_iff_eq] at hσi
        refine mem_of_mem_insert_of_ne (hσ fun h ↦ hσi ?_) hσi
        rwa [apply_symm_apply, eq_comm] at h
      simp only [← s.sum_erase_add _ h1s, add_comm]
      rw [← add_assoc, ← add_assoc]
      simp only [hτ, swap_apply_left, Function.comp_apply, Equiv.coe_trans, apply_symm_apply]
      refine add_le_add (cube_monge ?_ ?_) (sum_congr rfl fun x hx ↦ ?_).le
      · specialize hamax (σ.symm i) h1s
        rw [Prod.Lex.toLex_le_toLex] at hamax
        rcases hamax with hamax | hamax
        · exact hfg (mem_insert_of_mem h1s) (mem_insert_self _ _) hamax
        · exact hamax.2
      · specialize hamax (σ i) (mem_of_mem_insert_of_ne (hσ <| σ.injective.ne hσi.symm) hσi.symm)
        rw [Prod.Lex.toLex_le_toLex] at hamax
        rcases hamax with hamax | hamax
        · exact hamax.le
        · exact hamax.1.le
      · rw [mem_erase, Ne, eq_symm_apply] at hx
        rw [swap_apply_of_ne_of_ne hx.1 (σ.injective.ne _)]
        rintro rfl
        exact has hx.2
  simpa using H Finset.univ
    (fun i _ j _ hij => hm (Set.mem_univ i) (Set.mem_univ j) hij) σ (by intro; simp)

/-- The descending tuple sorts have smaller cubic distance than the original pairing. -/
theorem cube_sum_tupleSort {n : ℕ} (f g : Fin n → ℝ) :
    (∑ i : Fin n, |f (Tuple.sort f i.rev) - g (Tuple.sort g i.rev)| ^ 3) ≤
      ∑ i, |f i - g i| ^ 3 := by
  classical
  let τf : Equiv.Perm (Fin n) := Fin.revPerm.trans (Tuple.sort f)
  let τg : Equiv.Perm (Fin n) := Fin.revPerm.trans (Tuple.sort g)
  have hf : Antitone (fun i => f (τf i)) := by
    intro i j hij
    simpa only [τf, Equiv.coe_trans, Function.comp_apply, Fin.revPerm_apply] using
      Tuple.monotone_sort f (Fin.rev_le_rev.2 hij)
  have hg : Antitone (fun i => g (τg i)) := by
    intro i j hij
    simpa only [τg, Equiv.coe_trans, Function.comp_apply, Fin.revPerm_apply] using
      Tuple.monotone_sort g (Fin.rev_le_rev.2 hij)
  have h := cube_sum_antitone_le_comp_perm (fun i => f (τf i)) (fun i => g (τg i)) hf hg
    (τf.trans τg.symm)
  calc
    (∑ i : Fin n, |f (Tuple.sort f i.rev) - g (Tuple.sort g i.rev)| ^ 3) =
        ∑ i, |f (τf i) - g (τg i)| ^ 3 := by
      simp only [τf, τg, Equiv.coe_trans, Function.comp_apply, Fin.revPerm_apply]
    _ ≤ ∑ i, |f (τf i) - g (τg ((τf.trans τg.symm) i))| ^ 3 := h
    _ = ∑ i, |f (τf i) - g (τf i)| ^ 3 := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Equiv.coe_trans, Function.comp_apply, τg.apply_symm_apply]
    _ = ∑ i, |f i - g i| ^ 3 := Equiv.sum_comp τf (fun i => |f i - g i| ^ 3)

end NodeB2

end PlanarMapsGrowthFragmentations
