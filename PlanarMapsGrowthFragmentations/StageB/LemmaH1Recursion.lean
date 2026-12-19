/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaH1Encoding

/-!
# The annulus partition bound

Summing the finite peeling records gives the truncated annular recursion.
Its nonterminal coefficients are the marked perimeter spine coefficients.
-/

@[expose] public section

open scoped BigOperators Classical

namespace PlanarMapsGrowthFragmentations
namespace StageB.Corollary26.Annulus

open Lemma25Node K1Weights

private theorem product_weight {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → ℝ) (g : Y → ℝ) :
    (∑ a : X × Y, f a.1 * g a.2) = (∑ x, f x) * ∑ y, g y := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  simp_rw [Finset.mul_sum]

private theorem split_code_sum_le (m k p : ℕ) :
    (∑ x : SplitCode m k p, codeWeight (.inr (.inr x))) ≤
      ∑ i ∈ Finset.range k, 2 * (Z (i + 1) * truncatedMass m (k - i) p) := by
  rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range
    (fun i => 2 * (Z (i + 1) * truncatedMass m (k - i) p)) k]
  apply Finset.sum_le_sum
  intro i _
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  change ((∑ a : BoundedAnnuli m (k - i.val) p × BoundedDisks (m + 1) (i.val + 1),
    criticalWeight ^ a.1.1.val * criticalWeight ^ a.2.1.val) +
    ∑ a : BoundedAnnuli m (k - i.val) p × BoundedDisks (m + 1) (i.val + 1),
      criticalWeight ^ a.1.1.val * criticalWeight ^ a.2.1.val) ≤ _
  have hh := product_weight
    (fun a : BoundedAnnuli m (k - i.val) p => criticalWeight ^ a.1.val)
    (fun a : BoundedDisks (m + 1) (i.val + 1) => criticalWeight ^ a.1.val)
  rw [hh, ← two_mul, sum_boundedAnnuli, mul_comm (truncatedMass m _ p)]
  have hm : 0 ≤ truncatedMass m (k - i.val) p := by
    unfold truncatedMass
    have hc : 0 ≤ criticalWeight := by unfold criticalWeight; positivity
    exact Finset.sum_nonneg fun _ _ => by split <;> positivity
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (sum_boundedDisks_le (m + 1) (i.val + 1) (Nat.succ_pos _)) hm) (by norm_num)

private theorem code_sum_le (m k p : ℕ) :
    (∑ x : PeelCode m k p, codeWeight x) ≤
      (p : ℝ) * Z (k + p + 1) + (criticalWeight * truncatedMass m (k + 1) p +
        ∑ i ∈ Finset.range k, 2 * (Z (i + 1) * truncatedMass m (k - i) p)) := by
  simp only [Fintype.sum_sum_type]
  apply add_le_add
  · rw [Fintype.sum_prod_type]
    change (∑ _ : Fin p, ∑ a : BoundedDisks (m + 1) (k + p + 1),
      criticalWeight ^ a.1.val) ≤ _
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    gcongr
    exact sum_boundedDisks_le _ _ (by omega)
  · apply add_le_add _ (split_code_sum_le m k p)
    change (∑ a : BoundedAnnuli m (k + 1) p, criticalWeight * criticalWeight ^ a.1.val) ≤ _
    rw [← Finset.mul_sum, sum_boundedAnnuli]

private theorem truncatedMass_step (m k p : ℕ) :
    truncatedMass (m + 1) k p ≤
      (p : ℝ) * Z (k + p + 1) + (criticalWeight * truncatedMass m (k + 1) p +
        ∑ i ∈ Finset.range k, 2 * (Z (i + 1) * truncatedMass m (k - i) p)) := by
  rw [← sum_boundedAnnuli]
  refine le_trans ?_ (code_sum_le m k p)
  apply Finset.sum_le_sum_of_injOn (peelCode (m := m) (k := k) (p := p))
    (peelCode_injective m k p).injOn (Finset.subset_univ _)
  · intro a _
    exact (peelCode_weight a).symm.le
  · intro a _ _
    exact codeWeight_nonneg a

private theorem normalized_step (m k p : ℕ) (hk : 1 ≤ k) :
    C k * spineStep (fun j => truncatedMass m j p / C j) k =
      criticalWeight * truncatedMass m (k + 1) p +
        ∑ i ∈ Finset.range k, 2 * (Z (i + 1) * truncatedMass m (k - i) p) := by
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

/-- The bounded annular mass satisfies the spine recursion with no enumeration
or summability assumptions on annuli. -/
theorem peelingRecursion : PeelingRecursion := by
  intro m p k _ hk
  have hc := C_pos hk
  apply (div_le_iff₀ hc).mpr
  rw [add_mul, mul_comm (spineStep _ k), normalized_step m k p hk]
  unfold contactReward
  rw [div_mul_cancel₀ _ hc.ne']
  exact truncatedMass_step m k p

/-- The cylinder partition function is bounded by the disk partition function
times the perimeter factors of the two boundaries. -/
theorem partition_le :
    ∃ K : ℝ, 0 < K ∧ ∀ k p : ℕ, 1 ≤ k → 1 ≤ p →
      partition k p ≤ K * C k * (p : ℝ) ^ 2 * Z p :=
  partition_le_of_peelingRecursion peelingRecursion

/-- The positive-perimeter annular census has summable Boltzmann weights. -/
theorem partition_summable {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) :
    Summable fun n : ℕ => criticalWeight ^ n * ((census n k p).ncard : ℝ) := by
  obtain ⟨K, _, hbound⟩ := partial_partition_le_of_peelingRecursion peelingRecursion
  have hw : 0 ≤ criticalWeight := by unfold criticalWeight; positivity
  exact summable_of_sum_range_le (fun _ => by positivity) (hbound k p hk hp)

end StageB.Corollary26.Annulus
end PlanarMapsGrowthFragmentations
