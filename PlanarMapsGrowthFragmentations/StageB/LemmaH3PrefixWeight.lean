/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaH3Inputs
public import PlanarMapsGrowthFragmentations.StageB.LemmaH1Encoding

/-!
# Weighted counts for adaptive first-contact codes

A captured prefix can change the next peel index using the recorded split
orientation and the whole side filling. Once each prefix is represented
injectively, its weighted count is bounded by the cumulative spine reward.
-/

@[expose] public section

open scoped BigOperators Classical

namespace PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus

open Lemma25Node K1Weights

/-- An arithmetic bound for one branching count, allowing the restriction on
the continuing child to depend on its sibling disk and the split orientation. -/
theorem split_prefixWeight_le {m k p : ℕ} (f : ℕ → ℝ)
    (allowed : SplitCode m k p → Prop) (hn : ∀ z, 1 ≤ z → 0 ≤ f z)
    (hchild : ∀ (i : Fin k) (b : Bool) (t : BoundedDisks (m + 1) (i.val + 1)),
      (∑ a : BoundedAnnuli m (k - i.val) p,
        if allowed ⟨i, b, a, t⟩ then criticalWeight ^ a.1.val else 0) ≤
          C (k - i.val) * f (k - i.val)) :
    (∑ x : SplitCode m k p, if allowed x then codeWeight (.inr (.inr x)) else 0) ≤
      ∑ i ∈ Finset.range k, 2 * (Z (i + 1) * (C (k - i) * f (k - i))) := by
  rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range
    (fun i => 2 * (Z (i + 1) * (C (k - i) * f (k - i)))) k]
  apply Finset.sum_le_sum
  intro i _
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have hi : 1 ≤ k - i.val := by have := i.isLt; omega
  have hw (b : Bool) :
      (∑ pair : BoundedAnnuli m (k - i.val) p × BoundedDisks (m + 1) (i.val + 1),
          if allowed ⟨i, b, pair⟩ then
            codeWeight (.inr (.inr ⟨i, b, pair⟩)) else 0) ≤
        Z (i.val + 1) * (C (k - i.val) * f (k - i.val)) := by
    rw [Fintype.sum_prod_type_right]
    calc
      _ = ∑ t : BoundedDisks (m + 1) (i.val + 1),
          criticalWeight ^ t.1.val * ∑ a : BoundedAnnuli m (k - i.val) p,
            if allowed ⟨i, b, a, t⟩ then criticalWeight ^ a.1.val else 0 := by
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        dsimp only [codeWeight]
        split_ifs <;> ring
      _ ≤ ∑ t : BoundedDisks (m + 1) (i.val + 1),
          criticalWeight ^ t.1.val * (C (k - i.val) * f (k - i.val)) :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hchild i b t) (by
          unfold criticalWeight
          positivity)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_boundedDisks_le _ _ (by omega))
          (mul_nonneg (C_pos hi).le (hn _ hi))
  rw [two_mul]
  exact add_le_add (hw true) (hw false)

/-- The normalized branching bound is the one-step spine operator. -/
theorem prefixWeight_spineStep (f : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    C k * spineStep f k = criticalWeight * (C (k + 1) * f (k + 1)) +
      ∑ i ∈ Finset.range k, 2 * (Z (i + 1) * (C (k - i) * f (k - i))) := by
  rw [spineStep, mul_add, Finset.mul_sum, ← marked_grow_eq hk]
  congr 1
  · have hk' : 1 ≤ k + 1 := by omega
    unfold bNew cycleWeight
    field_simp [(C_pos hk).ne', (C_pos hk').ne', (Z_pos partitionFunction hk).ne',
      (Z_pos partitionFunction hk').ne']
  · apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hj : 1 ≤ k - i := by omega
    have hi₀ : 1 ≤ i + 1 := by omega
    rw [← marked_split_eq hi']
    unfold bSplit cycleWeight
    field_simp [(C_pos hk).ne', (C_pos hj).ne', (Z_pos partitionFunction hk).ne',
      (Z_pos partitionFunction hj).ne', (Z_pos partitionFunction hi₀).ne']

/-- The uniform estimate for counts certified by a terminal reward plus
the two nonterminal contributions. -/
theorem prefixWeight_le_of_recursive_count {w : ℕ → ℕ → ℝ} {reward : ℕ → ℝ}
    (hzero : ∀ k, 1 ≤ k → w 0 k ≤ 0)
    (hstep : ∀ n k, 1 ≤ k →
      w (n + 1) k ≤ C k * reward k + criticalWeight * w n (k + 1) +
        ∑ i ∈ Finset.range k, 2 * (Z (i + 1) * w n (k - i))) (n k : ℕ) (hk : 1 ≤ k) :
    w n k ≤ C k * spineReward reward n k := by
  induction n generalizing k with
  | zero => simpa [spineReward] using hzero k hk
  | succ n ih =>
    rw [spineReward, mul_add, prefixWeight_spineStep _ hk, ← add_assoc]
    refine (hstep n k hk).trans (add_le_add (add_le_add_right ?_ _) ?_)
    · exact mul_le_mul_of_nonneg_left (ih _ (by omega)) (by unfold criticalWeight; positivity)
    · apply Finset.sum_le_sum
      intro i hi
      have hh := Finset.mem_range.mp hi
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (ih _ (by omega)) (Z_pos partitionFunction (by omega)).le)
        (by norm_num)

/-- A first-contact count certified by the bad terminal reward inherits the
power bound of Lemma F. -/
theorem prefixWeight_badContact_bound {w : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ}
    (hzero : ∀ p R s k, 1 ≤ k → w p R s 0 k ≤ 0)
    (hstep : ∀ p R s n k, 1 ≤ k →
      w p R s (n + 1) k ≤ C k * badContactReward p (R / 2) (2 * s) k +
        criticalWeight * w p R s n (k + 1) +
        ∑ i ∈ Finset.range k, 2 * (Z (i + 1) * w p R s n (k - i))) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ D : ℝ, 0 < D → ∃ K : ℝ, 0 < K ∧
      ∀ p R s n : ℕ, 1 ≤ p → 1 ≤ s → R ^ 2 ≤ p → B₀ * (s : ℝ) ≤ R →
        w p R s n 1 ≤ K * (p : ℝ) ^ 2 * Z p * ((s : ℝ) / R) ^ D := by
  obtain ⟨B₀, hB₀, hpot⟩ := earlyContact_spine_bound
  refine ⟨B₀, hB₀, fun D hD => ?_⟩
  obtain ⟨K, hK, hb⟩ := hpot D hD
  have hC := C_pos (show 1 ≤ (1 : ℕ) by decide)
  refine ⟨C 1 * K, mul_pos hC hK, fun p R s n hp hs hper hscale => ?_⟩
  calc
    _ ≤ C 1 * spineReward (badContactReward p (R / 2) (2 * s)) n 1 :=
      prefixWeight_le_of_recursive_count (hzero p R s) (hstep p R s) n 1 le_rfl
    _ ≤ C 1 * (K * (p : ℝ) ^ 2 * Z p * ((s : ℝ) / R) ^ D) :=
      mul_le_mul_of_nonneg_left (hb p R s n 1 hp hs le_rfl hper hscale) hC.le
    _ = _ := by ring

end PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus
