/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Weights.DriftBounds

/-!
# Strict drift of the square-root-weighted volume
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations

open Finset
open scoped Real

namespace K1Weights

/-- The expected sum of a weight evaluated at the positive child perimeters. -/
noncomputable def offspringMean (m : ℕ) (f : ℕ → ℝ) : ℝ :=
  bNew m * f (m + 1) + ∑ k ∈ range m, bSplit m k * (f (k + 1) + f (m - k))

private lemma offspringMean_add (m : ℕ) (f g : ℕ → ℝ) :
    offspringMean m (fun n => f n + g n) = offspringMean m f + offspringMean m g := by
  unfold offspringMean
  have hs : (∑ k ∈ range m, bSplit m k * ((f (k + 1) + g (k + 1)) + (f (m-k) + g (m-k)))) =
      (∑ k ∈ range m, bSplit m k * (f (k + 1) + f (m - k))) +
        (∑ k ∈ range m, bSplit m k * (g (k + 1) + g (m - k))) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    ring
  rw [hs]
  ring

private lemma offspringMean_mul (m : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    offspringMean m (fun n => a * f n) = a * offspringMean m f := by
  unfold offspringMean
  rw [mul_add a, mul_sum]
  congr 1
  · ring
  · apply sum_congr rfl
    intro k _
    ring

private lemma offspringMean_congr (m : ℕ) {f g : ℕ → ℝ}
    (h : ∀ n : ℕ, 1 ≤ n → f n = g n) : offspringMean m f = offspringMean m g := by
  unfold offspringMean
  rw [h (m + 1) (by omega)]
  congr 1
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  rw [h (k + 1) (by omega), h (m - k) (by omega)]

/-- The perimeter times volume weight is preserved in the offspring mean. -/
lemma offspringMean_mul_volume (hZ : PartitionFunction) {m : ℕ} (hm : 1 ≤ m) :
    offspringMean m (fun n => n * volumeWeight n) = m * volumeWeight m := by
  let a : ℝ := √6 / (3 * √Real.pi)
  have ha : a ≠ 0 := by dsimp [a]; positivity
  apply mul_left_cancel₀ ha
  rw [← offspringMean_mul]
  calc
    offspringMean m (fun n => a * (n * volumeWeight n)) = offspringMean m cycleWeight :=
      offspringMean_congr m fun _ hn => (cycleWeight_eq_sqrt hZ hn).symm
    _ = cycleWeight m := cycleWeight_mean hZ hm
    _ = _ := cycleWeight_eq_sqrt hZ hm

private noncomputable def gap (m n : ℕ) : ℝ :=
  volumeWeight n * (√(n : ℝ) - √(m : ℝ)) ^ 2

private lemma gap_nonneg (m : ℕ) {n : ℕ} (hn : 1 ≤ n) : 0 ≤ gap m n :=
  mul_nonneg (volumeWeight_pos hn).le (sq_nonneg _)

private lemma drift_identity (hZ : PartitionFunction) {m : ℕ} (hm : 1 ≤ m) :
    2 * √(m : ℝ) * (driftWeight m - offspringMean m driftWeight) =
      m * bNew m + offspringMean m (gap m) := by
  have hg : offspringMean m volumeWeight = volumeWeight m - bNew m := by
    unfold offspringMean
    linarith [volumeWeight_mean hZ hm]
  have hid (n : ℕ) :
      2 * √(m : ℝ) * driftWeight n =
        m * volumeWeight n + n * volumeWeight n + -1 * gap m n := by
    unfold driftWeight gap
    linear_combination
      volumeWeight n * (Real.sq_sqrt (Nat.cast_nonneg n) + Real.sq_sqrt (Nat.cast_nonneg m))
  have hs := congrArg (offspringMean m) (funext hid)
  rw [offspringMean_mul, offspringMean_add, offspringMean_add, offspringMean_mul,
    offspringMean_mul, hg, offspringMean_mul_volume hZ hm] at hs
  rw [show driftWeight m = √(m : ℝ) * volumeWeight m from rfl]
  linear_combination -hs + 2 * volumeWeight m * Real.sq_sqrt (Nat.cast_nonneg m)

private lemma gap_sum_le_mean (hZ : PartitionFunction) {m : ℕ} (hm : 1 ≤ m)
    {s : Finset ℕ} (hs : s ⊆ range m) :
    (∑ k ∈ s, bSplit m k * gap m (k + 1)) ≤ offspringMean m (gap m) := by
  unfold offspringMean
  calc
    _ ≤ ∑ k ∈ range m, bSplit m k * gap m (k + 1) :=
      sum_le_sum_of_subset_of_nonneg hs fun k hk _ =>
        mul_nonneg (bSplit_nonneg hZ hm (mem_range.mp hk)) (gap_nonneg m (by omega))
    _ ≤ _ := by
      apply le_add_of_nonneg_of_le (mul_nonneg (bNew_nonneg hZ hm) (gap_nonneg m (by omega)))
      apply sum_le_sum
      intro k hk
      have hk' := mem_range.mp hk
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (gap_nonneg m (by omega)))
        (bSplit_nonneg hZ hm hk')

private lemma gap_middle {m k : ℕ} (hs : k ∈ Ico (m / 4) (m / 2)) :
    (m : ℝ) ^ 3 / 1536 ≤ gap m (k + 1) := by
  obtain ⟨hl, hh⟩ := mem_Ico.mp hs
  have hl' : m ≤ 4 * (k + 1) := by omega
  have hh' : 2 * (k + 1) ≤ m := by omega
  have h₁ : (m : ℝ) / 4 ≤ (↑(k + 1) : ℝ) := by
    have h : (m : ℝ) ≤ 4 * (↑(k + 1) : ℝ) := by exact_mod_cast hl'
    linarith
  have h₂ : (↑(k + 1) : ℝ) ≤ (m : ℝ) / 2 := by
    have h : (2 : ℝ) * (↑(k + 1) : ℝ) ≤ m := by exact_mod_cast hh'
    linarith
  have hmk : √(↑(k + 1) : ℝ) ≤ 3 / 4 * √(m : ℝ) := by
    have hp : (0 : ℝ) ≤ 3 / 4 * √(m : ℝ) := by positivity
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) hp).mp
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hsq : (m : ℝ) / 16 ≤ (√(↑(k + 1) : ℝ) - √(m : ℝ)) ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ √(m : ℝ) / 4)
      (show √(m : ℝ) / 4 ≤ √(m : ℝ) - √(↑(k + 1) : ℝ) by linarith) 2
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h
    convert h using 1 <;> ring
  have hvol : (m : ℝ) ^ 2 / 96 ≤ volumeWeight (k + 1) := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ (m : ℝ) / 4) h₁ 2
    rw [div_pow] at h
    linarith [(volumeWeight_comparison (show 1 ≤ k + 1 by omega)).1]
  unfold gap
  calc
    (m : ℝ) ^ 3 / 1536 = ((m : ℝ) ^ 2 / 96) * ((m : ℝ) / 16) := by ring
    _ ≤ _ := mul_le_mul hvol hsq (by positivity) (volumeWeight_pos (by omega)).le

private lemma rpow_cancel_cube {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) ^ (-(5 / 2) : ℝ) * (m : ℝ) ^ 3 = √(m : ℝ) := by
  have hp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [← Real.rpow_natCast _ 3, ← Real.rpow_add hp, Real.sqrt_eq_rpow]
  norm_num

private lemma gap_mean_large (hZ : PartitionFunction) {c : ℝ} (hc : 0 < c)
    (hl : ∀ m : ℕ, 1 ≤ m → ∀ k : ℕ, k < m →
      c * (min (k + 1) (m - k) : ℕ) ^ (-(5 / 2) : ℝ) ≤ bSplit m k)
    {m : ℕ} (hm : 8 ≤ m) :
    (c / 12288) * (m : ℝ) * √(m : ℝ) ≤ offspringMean m (gap m) := by
  let s := Ico (m / 4) (m / 2)
  have hm₁ : 1 ≤ m := by omega
  have hs : s ⊆ range m := by
    intro k hk
    have hk' := (mem_Ico.mp hk).2
    exact mem_range.mpr (by omega)
  have hcard : (m : ℝ) / 8 ≤ (s.card : ℝ) := by
    have hh : m ≤ 8 * s.card := by
      dsimp [s]
      rw [Nat.card_Ico]
      omega
    have hh' : (m : ℝ) ≤ 8 * (s.card : ℝ) := by exact_mod_cast hh
    linarith
  have hterm (k : ℕ) (hk : k ∈ s) :
      c / 1536 * √(m : ℝ) ≤ bSplit m k * gap m (k + 1) := by
    have hk' := mem_range.mp (hs hk)
    have hmin : (0 : ℝ) < (min (k + 1) (m - k) : ℕ) := by
      exact_mod_cast (show 0 < min (k + 1) (m - k) by omega)
    have hle : (min (k + 1) (m - k) : ℕ) ≤ (m : ℝ) := by
      exact_mod_cast (show min (k + 1) (m - k) ≤ m by omega)
    have hpow := Real.rpow_le_rpow_of_nonpos hmin hle (by norm_num : -(5 / 2 : ℝ) ≤ 0)
    have hb := (mul_le_mul_of_nonneg_left hpow hc.le).trans (hl m hm₁ k hk')
    calc
      _ = (c * (m : ℝ) ^ (-(5 / 2) : ℝ)) * ((m : ℝ) ^ 3 / 1536) := by
        rw [← rpow_cancel_cube hm₁]
        ring
      _ ≤ _ := mul_le_mul hb (gap_middle hk) (by positivity) (bSplit_nonneg hZ hm₁ hk')
  calc
    _ = ((m : ℝ) / 8) * (c / 1536 * √(m : ℝ)) := by ring
    _ ≤ s.card * (c / 1536 * √(m : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ∑ _k ∈ s, c / 1536 * √(m : ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ s, bSplit m k * gap m (k + 1) := sum_le_sum hterm
    _ ≤ _ := gap_sum_le_mean hZ hm₁ hs

/-- The expected total drift weight of the children drops by at least a constant times the
parent perimeter. -/
theorem weight_drift (hZ : PartitionFunction) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m →
      offspringMean m driftWeight ≤ driftWeight m - c * m := by
  obtain ⟨a, ha, C, _, hb⟩ := split_bounds hZ
  obtain ⟨q, hq, hqmin⟩ := exists_min_image (Ico 1 8) bNew
    (show (Ico 1 8 : Finset ℕ).Nonempty from ⟨1, by simp⟩)
  have hqpos := bNew_pos hZ (mem_Ico.mp hq).1
  let c := min (a / 24576) (bNew q / 6)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c, hc, fun m hm => ?_⟩
  have hnon : 0 ≤ offspringMean m (gap m) := by
    simpa using gap_sum_le_mean hZ hm (empty_subset (range m))
  have hS : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < m by omega))
  have hdrop : 2 * √(m : ℝ) * (c * m) ≤ m * bNew m + offspringMean m (gap m) := by
    by_cases h : 8 ≤ m
    · have hbound := gap_mean_large hZ ha (fun m hm k hk => (hb m hm k hk).1) h
      have hca : c ≤ a / 24576 := min_le_left _ _
      calc
        _ ≤ 2 * √(m : ℝ) * (a / 24576 * m) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hca (by positivity))
            (by positivity)
        _ = a / 12288 * m * √(m : ℝ) := by ring
        _ ≤ _ := le_add_of_nonneg_of_le (mul_nonneg (by positivity) (bNew_nonneg hZ hm)) hbound
    · have hcm : c ≤ bNew m / 6 :=
        (min_le_right _ _).trans (div_le_div_of_nonneg_right
          (hqmin m (mem_Ico.mpr ⟨hm, by omega⟩)) (by norm_num))
      have hs : √(m : ℝ) ≤ 3 := by
        have hcast : (m : ℝ) ≤ 9 := by exact_mod_cast (show m ≤ 9 by omega)
        exact (Real.sqrt_le_sqrt hcast).trans_eq (by rw [show (9 : ℝ) = 3 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)])
      calc
        _ ≤ 6 * (bNew m / 6 * m) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hcm (by positivity))
            (by positivity) (by norm_num)
        _ = m * bNew m := by ring
        _ ≤ _ := le_add_of_nonneg_right hnon
  rw [← drift_identity hZ hm] at hdrop
  have hfinal := (mul_le_mul_iff_right₀ (show 0 < 2 * √(m : ℝ) by positivity)).mp hdrop
  linarith

end K1Weights
end PlanarMapsGrowthFragmentations
