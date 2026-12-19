/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma13DriftLimit

/-!
# Perimeter increment estimates for the occupation argument

Reflection reduces the ordered perimeter transitions to a single summable bound. The
first moment tends to zero and the discarded first moments tend uniformly to zero as
the truncation level grows.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace PlanarMapsGrowthFragmentations
namespace Lemma13Geometry

open K1Weights

/-- The expected perimeter change of the larger child for perimeters at least three. -/
noncomputable def perimeterDrift (m : ℕ) : ℝ :=
  bNew m - ∑ k ∈ Finset.range m, bSplit m k * (min k (m - 1 - k) : ℕ)

private noncomputable def pairedLoss (m : ℕ) (D : ℕ → ℝ) :=
  pairedSplit (fun k => bSplit m k * D (min k (m - 1 - k))) m

private theorem pairedLoss_eq (m : ℕ) (D : ℕ → ℝ) {k : ℕ}
    (hk : k < m) (hk' : k ≤ m - 1 - k) :
    pairedLoss m D k = bSplit m k * D k +
      if k < m - 1 - k then bSplit m k * D k else 0 := by
  rw [pairedLoss, pairedSplit, ite_eq_left ⟨hk, hk'⟩, min_eq_left hk']
  by_cases he : k < m - 1 - k
  · rw [ite_eq_left he, ite_eq_left he, bSplit_reflect hk,
      show m - 1 - (m - 1 - k) = k by omega, min_eq_right hk']
  · rw [ite_eq_right he, ite_eq_right he]

private theorem pairedLoss_le (hZ : PartitionFunction) {C : ℝ} (hC : 0 < C)
    (hC' : ∀ m : ℕ, 1 ≤ m → ∀ k < m,
      bSplit m k ≤ C * ((min (k + 1) (m - k) : ℕ) : ℝ) ^ (-(5 / 2) : ℝ))
    {m : ℕ} (hm : 1 ≤ m) (D : ℕ → ℝ) (hD : ∀ k, 0 ≤ D k ∧ D k ≤ k) (k : ℕ) :
    0 ≤ pairedLoss m D k ∧
      pairedLoss m D k ≤ 2 * C * ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) := by
  by_cases h : k < m ∧ k ≤ m - 1 - k
  · rw [pairedLoss_eq m D h.1 h.2]
    have hn := bSplit_nonneg hZ hm h.1
    have hz : 0 ≤ bSplit m k * D k := mul_nonneg hn (hD k).1
    have hp : (0 : ℝ) < (↑(k + 1) : ℝ) := by positivity
    have hb := hC' m hm k h.1
    rw [min_eq_left (by omega : k + 1 ≤ m - k)] at hb
    have ht : bSplit m k * D k ≤ C * ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) := calc
      _ ≤ (C * ((k + 1 : ℕ) : ℝ) ^ (-(5 / 2) : ℝ)) * (↑(k + 1) : ℝ) :=
        mul_le_mul hb ((hD k).2.trans (by exact_mod_cast Nat.le_succ k))
          (hD k).1 (by positivity)
      _ = _ := calc
        _ = C * (((k + 1 : ℕ) : ℝ) ^ (-(5 / 2) : ℝ) *
            ((k + 1 : ℕ) : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one, mul_assoc]
        _ = _ := by rw [← Real.rpow_add hp]; norm_num
    split
    · exact ⟨by positivity, by rw [two_mul C, add_mul]; exact add_le_add ht ht⟩ 
    · refine ⟨by simpa using hz, ?_⟩
      rw [add_zero, two_mul C, add_mul]
      exact ht.trans (le_add_of_nonneg_right (by positivity))
  · simp only [pairedLoss, pairedSplit, ite_eq_right h, le_refl, true_and]
    positivity

private theorem summable_majorant (C : ℝ) :
    Summable fun k : ℕ => 2 * C * ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) :=
  ((Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)).comp_injective
    Nat.succ_injective).mul_left (2 * C)

/-- The mean perimeter increment tends to zero. This supplies the drift term in the block
oscillation estimate. -/
theorem tendsto_perimeterDrift (hZ : PartitionFunction) :
    Tendsto perimeterDrift atTop (𝓝 0) := by
  obtain ⟨C, hC, hC'⟩ := split_bound hZ
  let D : ℕ → ℝ := fun k => k
  let Q : ℕ → ℝ := fun k => 2 * ((k : ℝ) * smallWeight k)
  have ht (k : ℕ) : Tendsto (fun m => pairedLoss m D k) atTop (𝓝 (Q k)) := by
    have ht' := ((tendsto_bSplit_fixed hZ k).mul_const (k : ℝ)).const_mul 2
    have hq : 2 * (smallWeight k * (k : ℝ)) = Q k := by dsimp [Q]; ring
    rw [← hq]
    apply ht'.congr'
    filter_upwards [eventually_gt_atTop (2 * k + 1)] with m hm
    rw [pairedLoss_eq m D (by omega) (by omega), ite_eq_left (by omega : k < m - 1 - k)]
    dsimp [D]
    ring
  have he : Tendsto (fun m => ∑' k, pairedLoss m D k) atTop (𝓝 (2 * (aTri : ℝ))) := by
    have hi := tendsto_tsum_of_dominated_convergence (summable_majorant C) ht
      ((eventually_ge_atTop (1 : ℕ)).mono fun m hm k => by
        have h := pairedLoss_le hZ hC hC' hm D (fun k => ⟨Nat.cast_nonneg k, le_rfl⟩) k
        simpa [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2)
    simpa only [Q, tsum_mul_left, (hasSum_smallWeight_first hZ).tsum_eq] using hi
  have ha : 1 / √(3 : ℝ) - 2 * (aTri : ℝ) = 0 := by
    unfold aTri
    push_cast
    change 1 / √(3 : ℝ) - 2 * (1 / (2 * √(3 : ℝ))) = 0
    have : √(3 : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  unfold perimeterDrift
  simpa only [ha, pairedLoss, tsum_pairedSplit, D] using
    (tendsto_bNew hZ).sub he

/-- The contribution of large perimeter decrements to the absolute first moment tends to zero
uniformly in the current perimeter. -/
theorem perimeterLoss_tail_uniform (hZ : PartitionFunction) :
    ∀ η : ℝ, 0 < η → ∃ B : ℕ, ∀ m : ℕ, 1 ≤ m →
      (∑ k ∈ Finset.range m, if B ≤ min k (m - 1 - k) then
        bSplit m k * (min k (m - 1 - k) : ℕ) else 0) ≤ η := by
  classical
  intro η hη
  obtain ⟨C, hC, hC'⟩ := split_bound hZ
  let g (k : ℕ) := 2 * C * ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ)
  have hgs : Summable g := summable_majorant C
  have htail (B : ℕ) : (∑' k, if B ≤ k then g k else 0) =
      (∑' k, g k) - ∑ k ∈ Finset.range B, g k := by
    have h₁ : ∀ k : ℕ, (if B ≤ k then g k else 0) =
        g k - if k ∈ Finset.range B then g k else 0 := by
      intro k
      by_cases hk : B ≤ k
      · simp [hk, show ¬k < B by omega]
      · simp [hk, show k < B by omega]
    have h₂ : Summable fun k => if k ∈ Finset.range B then g k else 0 :=
      summable_of_ne_finset_zero (s := Finset.range B) (fun k hk => ite_eq_right hk)
    rw [tsum_congr h₁, hgs.tsum_sub h₂,
      tsum_eq_sum (s := Finset.range B) (fun k hk => ite_eq_right hk)]
    congr 1
    exact Finset.sum_congr rfl fun k hk => ite_eq_left hk
  have hv : Tendsto (fun B => (∑' k, if B ≤ k then g k else 0)) atTop (𝓝 0) := by
    simp_rw [htail]
    simpa only [sub_self] using hgs.hasSum.tendsto_sum_nat.const_sub (∑' k, g k)
  obtain ⟨B, hB⟩ := ((tendsto_order.mp hv).2 η hη).exists
  refine ⟨B, fun m hm => ?_⟩
  let D (k : ℕ) := if B ≤ k then (k : ℝ) else 0
  have hD (k : ℕ) : 0 ≤ D k ∧ D k ≤ k := by by_cases hk : B ≤ k <;> simp [D, hk]
  have hp (k : ℕ) : pairedLoss m D k ≤ if B ≤ k then g k else 0 := by
    by_cases hk : B ≤ k
    · rw [ite_eq_left hk]
      exact (pairedLoss_le hZ hC hC' hm D hD k).2
    · by_cases he : k < m ∧ k ≤ m - 1 - k
      · simp [pairedLoss_eq m D he.1 he.2, D, hk]
      · simp [pairedLoss, pairedSplit, he, hk]
  have hg (k : ℕ) : 0 ≤ g k := by dsimp [g]; positivity
  have hbound : Summable fun k => if B ≤ k then g k else 0 :=
    Summable.of_nonneg_of_le (fun k => by by_cases hk : B ≤ k <;> simp [hk, hg])
      (fun k => by by_cases hk : B ≤ k <;> simp [hk, hg]) hgs
  have hs : Summable (pairedLoss m D) :=
    Summable.of_nonneg_of_le (fun k => (pairedLoss_le hZ hC hC' hm D hD k).1) hp hbound
  have he := hs.tsum_le_tsum hp hbound
  rw [pairedLoss, tsum_pairedSplit] at he
  simp only [D, mul_ite, mul_zero] at he
  exact he.trans hB.le

/-- The oriented split omitting one low vertex has probability bounded away from zero at
large perimeters. -/
theorem one_low_probability_lower (hZ : PartitionFunction) :
    ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, ∀ m ≥ M, c ≤ bSplit m (m - 2) := by
  have hp : 0 < smallWeight 1 := div_pos (Z_pos hZ (by omega)) (by positivity)
  have he : ∀ᶠ m : ℕ in atTop, smallWeight 1 / 2 < bSplit m 1 :=
    (tendsto_order.mp (tendsto_bSplit_fixed hZ 1)).1 _ (by linarith)
  obtain ⟨M, hM⟩ := eventually_atTop.mp he
  refine ⟨smallWeight 1 / 2, by positivity, max 4 M, fun m hm => ?_⟩
  have h₄ : 4 ≤ m := (le_max_left 4 M).trans hm
  rw [show m - 2 = m - 1 - 1 by omega, bSplit_reflect (by omega)]
  exact (hM m ((le_max_right 4 M).trans hm)).le

/-- The expected perimeter increment with losses of size at least `B` discarded. -/
noncomputable def truncatedPerimeterDrift (B m : ℕ) : ℝ :=
  bNew m - ∑ k ∈ Finset.range m, if B ≤ min k (m - 1 - k)
    then 0 else bSplit m k * (min k (m - 1 - k) : ℕ)

/-- The expected absolute loss discarded at cutoff `B`. -/
noncomputable def perimeterTailMean (B m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, if B ≤ min k (m - 1 - k)
    then bSplit m k * (min k (m - 1 - k) : ℕ) else 0

/-- One fixed truncation makes both the tail expectation and the predictable drift small. -/
theorem truncatedPerimeterDrift_and_tail_le (hZ : PartitionFunction) :
    ∀ η : ℝ, 0 < η → ∃ B M : ℕ, 2 ≤ B ∧
      (∀ m ≥ M, |truncatedPerimeterDrift B m| ≤ η) ∧
      (∀ m ≥ 1, perimeterTailMean B m ≤ η) := by
  intro η hη
  obtain ⟨B, hB⟩ := perimeterLoss_tail_uniform hZ (η / 2) (by positivity)
  have he := (tendsto_order.mp (tendsto_perimeterDrift hZ)).1
    (- (η / 2)) (by linarith)
  have he' := (tendsto_order.mp (tendsto_perimeterDrift hZ)).2
    (η / 2) (by positivity)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (he.and he')
  have htail' (m : ℕ) (hm : 1 ≤ m) : perimeterTailMean (max 2 B) m ≤ η / 2 := by
    refine le_trans ?_ (hB m hm)
    unfold perimeterTailMean
    apply Finset.sum_le_sum
    intro k hk
    split
    · rename_i hle
      rw [ite_eq_left ((le_max_right 2 B).trans hle)]
    · split
      · exact mul_nonneg (bSplit_nonneg hZ hm (Finset.mem_range.mp hk)) (Nat.cast_nonneg _)
      · exact le_rfl
  refine ⟨max 2 B, max 1 M, le_max_left _ _, ?_, fun m hm => (htail' m hm).trans (by linarith)⟩
  intro m hm
  have hm' : 1 ≤ m := (le_max_left _ _).trans hm
  let W (k : ℕ) := bSplit m k * (min k (m - 1 - k) : ℕ)
  let L (D : ℕ) := ∑ k ∈ Finset.range m, if D ≤ min k (m - 1 - k) then W k else 0
  have hnonneg (k : ℕ) (hk : k ∈ Finset.range m) : 0 ≤ W k :=
    mul_nonneg (bSplit_nonneg hZ hm' (Finset.mem_range.mp hk)) (Nat.cast_nonneg _)
  have htail : 0 ≤ L (max 2 B) := by
    apply Finset.sum_nonneg
    intro k hk
    split <;> first | exact hnonneg k hk | exact le_rfl
  have hsplit : truncatedPerimeterDrift (max 2 B) m = perimeterDrift m + L (max 2 B) := by
    unfold truncatedPerimeterDrift perimeterDrift L
    change bNew m - (∑ k ∈ Finset.range m, if max 2 B ≤ min k (m - 1 - k) then 0 else W k) =
      bNew m - (∑ k ∈ Finset.range m, W k) +
        ∑ k ∈ Finset.range m, if max 2 B ≤ min k (m - 1 - k) then W k else 0
    have heq : (∑ k ∈ Finset.range m, W k) =
        (∑ k ∈ Finset.range m, if max 2 B ≤ min k (m - 1 - k) then 0 else W k) +
        ∑ k ∈ Finset.range m, if max 2 B ≤ min k (m - 1 - k) then W k else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      split <;> simp
    rw [heq]
    ring
  rw [hsplit, abs_le]
  have hw := hM m ((le_max_right _ _).trans hm)
  have hsmall : L (max 2 B) ≤ η / 2 := htail' m hm'
  exact ⟨by linarith [hw.1], by linarith [hw.2]⟩

/-- The predictable increment of the truncated perimeter is uniformly small at large perimeters. -/
theorem abs_truncatedPerimeterDrift_le (hZ : PartitionFunction) :
    ∀ η : ℝ, 0 < η → ∃ B M : ℕ, 2 ≤ B ∧ ∀ m ≥ M,
      |truncatedPerimeterDrift B m| ≤ η := by
  intro η hη
  obtain ⟨B, M, hB, hM, _⟩ := truncatedPerimeterDrift_and_tail_le hZ η hη
  exact ⟨B, M, hB, hM⟩

end Lemma13Geometry
end PlanarMapsGrowthFragmentations
