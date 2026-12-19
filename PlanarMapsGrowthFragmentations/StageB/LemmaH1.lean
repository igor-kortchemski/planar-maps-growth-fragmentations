/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.AnnulusCounting
public import PlanarMapsGrowthFragmentations.StageB.LemmaH1Potential

/-!
# From finite annular peeling to the cylinder estimate

Truncation by dart count allows induction along peeling without any prior
summability assumption on the annular partition function.
-/

@[expose] public section

open scoped BigOperators

namespace PlanarMapsGrowthFragmentations
namespace StageB.Corollary26.Annulus

open Lemma25Node K1Weights

/-- The annular mass with at most `m` darts. -/
noncomputable def truncatedMass (m k p : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (m + 1),
    if 6 * n + 4 * (p + k) ≤ m then criticalWeight ^ n * (census n k p).ncard else 0

/-- Normalized one-step decomposition at the inner root. Each nonterminal child
has fewer darts than the parent, so its contribution may use cutoff `m`.
The terminal term counts the opened polygon with a mark on the old outer face. -/
def PeelingRecursion : Prop :=
  ∀ (m p k : ℕ), 1 ≤ p → 1 ≤ k →
    truncatedMass (m + 1) k p / C k ≤ contactReward p k +
      spineStep (fun j => truncatedMass m j p / C j) k

/-- The annular recursion gives a bound for every partial sum of the partition function. -/
theorem partial_partition_le_of_peelingRecursion (hrec : PeelingRecursion) :
    ∃ K : ℝ, 0 < K ∧ ∀ (k p : ℕ), 1 ≤ k → 1 ≤ p → ∀ m : ℕ,
      (∑ n ∈ Finset.range m, criticalWeight ^ n * ((census n k p).ncard : ℝ)) ≤
        K * C k * (p : ℝ) ^ 2 * Z p := by
  obtain ⟨K, hK, hpot⟩ := spineReward_contact_le
  refine ⟨K, hK, fun k p hk hp m => ?_⟩
  have hpart (m j : ℕ) (hj : 1 ≤ j) :
      truncatedMass m j p / C j ≤ spineReward (contactReward p) m j := by
    induction m generalizing j with
    | zero =>
      have hn : p ≠ 0 := by omega
      simp [truncatedMass, hn, spineReward]
    | succ m ih =>
      exact (hrec m p j hp hj).trans (add_le_add_right (spineStep_mono ih j) _)
  have hc : 0 < C k := C_pos hk
  have hcrit : 0 ≤ criticalWeight := by unfold criticalWeight; positivity
  let t := 6 * m + 4 * (p + k)
  have hsub : Finset.range m ⊆ Finset.range (t + 1) := by
    apply Finset.range_mono
    dsimp [t]
    omega
  have hweights :
      (∑ n ∈ Finset.range m, criticalWeight ^ n * ((census n k p).ncard : ℝ)) ≤
        truncatedMass t k p := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => by split <;> positivity))
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mem_range] at hn
    rw [ite_eq_left (show 6 * n + 4 * (p + k) ≤ t by dsimp [t]; omega)]
  have h := (hpart t k hk).trans (hpot p t k hp hk)
  rw [div_le_iff₀ hc] at h
  exact hweights.trans (h.trans_eq (by ring))

/-- The cylinder estimate follows from the one-step annular counting inequality. -/
theorem partition_le_of_peelingRecursion (hrec : PeelingRecursion) :
    ∃ K : ℝ, 0 < K ∧ ∀ (k p : ℕ), 1 ≤ k → 1 ≤ p →
      partition k p ≤ K * C k * (p : ℝ) ^ 2 * Z p := by
  obtain ⟨K, hK, hbound⟩ := partial_partition_le_of_peelingRecursion hrec
  have hw : 0 ≤ criticalWeight := by unfold criticalWeight; positivity
  exact ⟨K, hK, fun k p hk hp =>
    Real.tsum_le_of_sum_range_le (fun _ => by positivity) (hbound k p hk hp)⟩

end StageB.Corollary26.Annulus
end PlanarMapsGrowthFragmentations
