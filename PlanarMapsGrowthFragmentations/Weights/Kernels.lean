/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Weights.Transitions

/-!
# Nonnegativity and normalization of the discrete kernels

Finite-support sums are evaluated directly; ordered split terms are summed separately, so ties are
not counted only once.
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations

open Finset
open scoped Real

namespace K1Weights

lemma bNew_pos (hZ : PartitionFunction) {m : ℕ} (hm : 1 ≤ m) : 0 < bNew m := by
  unfold bNew criticalWeight
  have hc : 0 < 1 / (12 * √3) := by positivity
  exact div_pos (mul_pos hc (Z_pos hZ (by omega))) (Z_pos hZ hm)

lemma bNew_nonneg (hZ : PartitionFunction) {m : ℕ} (hm : 1 ≤ m) : 0 ≤ bNew m :=
  (bNew_pos hZ hm).le

lemma bSplit_pos (hZ : PartitionFunction) {m k : ℕ} (hm : 1 ≤ m) (hk : k < m) :
    0 < bSplit m k := by
  unfold bSplit
  exact div_pos (mul_pos (Z_pos hZ (by omega)) (Z_pos hZ (by omega))) (Z_pos hZ hm)

lemma bSplit_nonneg (hZ : PartitionFunction) {m k : ℕ} (hm : 1 ≤ m) (hk : k < m) :
    0 ≤ bSplit m k := (bSplit_pos hZ hm hk).le

lemma bClose_pos (hZ : PartitionFunction) : 0 < bClose := by
  unfold bClose
  exact div_pos zero_lt_one (Z_pos hZ (by norm_num))

lemma markedKernel_nonneg (hZ : PartitionFunction) (m : ℕ) (x : ℕ × ℕ) :
    0 ≤ markedKernel m x := by
  by_cases hm : m = 0
  · subst m
    by_cases hx : x = (0, 0) <;> simp [markedKernel, hx]
  · have hm1 : 1 ≤ m := by omega
    simp only [markedKernel, show m ≠ 0 by omega]
    apply add_nonneg
    · apply add_nonneg
      · split_ifs
        · exact bNew_nonneg hZ hm1
        · exact le_rfl
      · split_ifs
        · exact bClose_pos hZ |>.le
        · exact le_rfl
    · apply Finset.sum_nonneg
      intro k hk
      split_ifs
      · exact bSplit_nonneg hZ hm1 (mem_range.mp hk)
      · exact le_rfl

lemma kernel_nonneg (hZ : PartitionFunction) (m q : ℕ) : 0 ≤ kernel m q := by
  unfold kernel
  exact Finset.sum_nonneg fun d hd => markedKernel_nonneg hZ m (q, d)

private lemma hasSum_marked_components {m : ℕ} (hm : 1 ≤ m) :
    HasSum (markedKernel m)
      (bNew m + (if m = 2 then bClose else 0) + ∑ k ∈ range m, bSplit m k) := by
  have hn : HasSum (fun x : ℕ × ℕ => if x = (m + 1, 0) then bNew m else 0) (bNew m) :=
    hasSum_ite_eq (m + 1, 0) (bNew m)
  have hc : HasSum (fun x : ℕ × ℕ => if m = 2 ∧ x = (0, 0) then bClose else 0)
      (if m = 2 then bClose else 0) := by
    by_cases h2 : m = 2
    · subst m
      simpa using hasSum_ite_eq (0, 0) bClose
    · simp [h2]
  have hs : HasSum (fun x : ℕ × ℕ =>
      ∑ k ∈ range m, if x = (max (k + 1) (m - k), min (k + 1) (m - k)) then bSplit m k else 0)
      (∑ k ∈ range m, bSplit m k) := by
    apply hasSum_sum
    intro k hk
    exact hasSum_ite_eq (max (k + 1) (m - k), min (k + 1) (m - k)) (bSplit m k)
  unfold markedKernel
  simp only [show m ≠ 0 by omega]
  exact (hn.add hc).add hs

/-- The marked peeling kernel is a probability distribution, including at the cemetery state. -/
theorem hasSum_markedKernel (hZ : PartitionFunction) (m : ℕ) : HasSum (markedKernel m) 1 := by
  by_cases hm : m = 0
  · subst m
    unfold markedKernel
    simpa using hasSum_ite_eq (0, 0) (1 : ℝ)
  · have hm1 : 1 ≤ m := by omega
    have h := hasSum_marked_components hm1
    have hp := peeling_probabilities hZ hm1
    have heq : bNew m + (if m = 2 then bClose else 0) + ∑ k ∈ range m, bSplit m k = 1 := by
      linarith
    rwa [heq] at h

private lemma kernel_eq_zero_of_large {m q : ℕ} (hm : 1 ≤ m) (hq : m + 2 ≤ q) : kernel m q = 0 := by
  unfold kernel
  apply Finset.sum_eq_zero
  intro d hd
  have hn : ¬(q, d) = (m + 1, 0) := by
    intro h
    have : q = m + 1 := congrArg Prod.fst h
    omega
  have hc : ¬(m = 2 ∧ (q, d) = (0, 0)) := by
    rintro ⟨h2, h0⟩
    have : q = 0 := congrArg Prod.fst h0
    omega
  simp only [markedKernel, show m ≠ 0 by omega, ite_eq_right hn, ite_eq_right hc, zero_add,
    ite_false]
  apply Finset.sum_eq_zero
  intro k hk
  apply ite_eq_right
  intro h
  have hqmax : q = max (k + 1) (m - k) := congrArg Prod.fst h
  have hkm : k < m := mem_range.mp hk
  have hmax : max (k + 1) (m - k) ≤ m := max_le (by omega) (by omega)
  omega

private lemma sum_rect_single {m a b : ℕ} (ha : a < m + 2) (hb : b < m + 2) (r : ℝ) :
    (∑ q ∈ range (m + 2), ∑ d ∈ range (m + 2),
      if (q, d) = (a, b) then r else 0) = r := by
  have hq (q : ℕ) : (∑ d ∈ range (m + 2), if (q, d) = (a, b) then r else 0) =
      if q = a then r else 0 := by
    by_cases hqa : q = a
    · subst q
      simp [Prod.ext_iff, hb]
    · simp [Prod.ext_iff, hqa]
  calc
    (∑ q ∈ range (m + 2), ∑ d ∈ range (m + 2), if (q, d) = (a, b) then r else 0) =
        ∑ q ∈ range (m + 2), if q = a then r else 0 := by
      apply Finset.sum_congr rfl
      intro q hqmem
      exact hq q
    _ = r := (Finset.sum_ite_eq' (range (m + 2)) a (fun _ => r)).trans (by simp [ha])

private lemma kernel_rectangle {m : ℕ} (hm : 1 ≤ m) :
    (∑ q ∈ range (m + 2), kernel m q) =
      bNew m + (if m = 2 then bClose else 0) + ∑ k ∈ range m, bSplit m k := by
  have hm0 : m ≠ 0 := by omega
  have hN : m + 1 < m + 2 := by omega
  have hclose : (∑ q ∈ range (m + 2), ∑ d ∈ range (m + 2),
      if m = 2 ∧ (q, d) = (0, 0) then bClose else 0) = if m = 2 then bClose else 0 := by
    by_cases h2 : m = 2
    · subst m
      simpa using sum_rect_single (m := 2) (a := 0) (b := 0) (by norm_num) (by norm_num) bClose
    · simp [h2]
  have hs (k : ℕ) (hk : k < m) : max (k + 1) (m - k) < m + 2 := by
    exact (max_le (show k + 1 ≤ m by omega) (show m - k ≤ m by omega)).trans_lt (by omega)
  have hmn (k : ℕ) (hk : k < m) : min (k + 1) (m - k) < m + 2 := by
    exact (min_le_left _ _).trans_lt (by omega : k + 1 < m + 2)
  have hsplit (k : ℕ) (hk : k < m) :
      (∑ q ∈ range (m + 2), ∑ d ∈ range (m + 2),
        if (q, d) = (max (k + 1) (m - k), min (k + 1) (m - k)) then bSplit m k else 0) =
        bSplit m k := sum_rect_single (hs k hk) (hmn k hk) (bSplit m k)
  have hcomm (q : ℕ) :
      (∑ d ∈ range (m + 2), ∑ k ∈ range m,
        if (q, d) = (max (k + 1) (m - k), min (k + 1) (m - k)) then bSplit m k else 0) =
      ∑ k ∈ range m, ∑ d ∈ range (m + 2),
        if (q, d) = (max (k + 1) (m - k), min (k + 1) (m - k)) then bSplit m k else 0 := by
    rw [Finset.sum_comm]
  have hswap :
      (∑ q ∈ range (m + 2), ∑ d ∈ range (m + 2), ∑ k ∈ range m,
        if (q, d) = (max (k + 1) (m - k), min (k + 1) (m - k)) then bSplit m k else 0) =
        ∑ k ∈ range m, ∑ q ∈ range (m + 2), ∑ d ∈ range (m + 2),
          if (q, d) = (max (k + 1) (m - k), min (k + 1) (m - k)) then bSplit m k else 0 := by
    calc
      _ = ∑ q ∈ range (m + 2), ∑ k ∈ range m, ∑ d ∈ range (m + 2),
          if (q, d) = (max (k + 1) (m - k), min (k + 1) (m - k)) then bSplit m k else 0 := by
        apply Finset.sum_congr rfl
        intro q hq
        exact hcomm q
      _ = _ := Finset.sum_comm
  calc
    (∑ q ∈ range (m + 2), kernel m q) =
        ((∑ q ∈ range (m + 2), ∑ d ∈ range (m + 2),
          if (q, d) = (m + 1, 0) then bNew m else 0) +
        (∑ q ∈ range (m + 2), ∑ d ∈ range (m + 2),
          if m = 2 ∧ (q, d) = (0, 0) then bClose else 0)) +
        ∑ q ∈ range (m + 2), ∑ d ∈ range (m + 2), ∑ k ∈ range m,
          if (q, d) = (max (k + 1) (m - k), min (k + 1) (m - k)) then bSplit m k else 0 := by
      unfold kernel markedKernel
      simp only [hm0, ite_false]
      simp only [Finset.sum_add_distrib]
    _ = bNew m + (if m = 2 then bClose else 0) + ∑ k ∈ range m, bSplit m k := by
      rw [hswap, sum_rect_single hN (by omega) (bNew m), hclose]
      exact congrArg (fun x : ℝ => bNew m + (if m = 2 then bClose else 0) + x)
        (Finset.sum_congr rfl (fun k hk => hsplit k (mem_range.mp hk)))

/-- The locally-largest-perimeter kernel is a probability distribution for every initial state. -/
theorem hasSum_kernel (hZ : PartitionFunction) (m : ℕ) : HasSum (kernel m) 1 := by
  by_cases hm : m = 0
  · subst m
    have heq : kernel 0 = fun q => if q = 0 then 1 else 0 := by
      funext q
      by_cases hq : q = 0
      · subst q
        norm_num [kernel, markedKernel]
      · simp [kernel, markedKernel, hq, Prod.ext_iff]
    rw [heq]
    exact hasSum_ite_eq 0 (1 : ℝ)
  · have hm1 : 1 ≤ m := by omega
    have hfin : HasSum (kernel m) (∑ q ∈ range (m + 2), kernel m q) :=
      hasSum_sum_of_ne_finset_zero (fun q hq => kernel_eq_zero_of_large hm1 (by
        simp only [mem_range, not_lt] at hq
        exact hq))
    rw [kernel_rectangle hm1] at hfin
    have hp := peeling_probabilities hZ hm1
    have heq : bNew m + (if m = 2 then bClose else 0) + ∑ k ∈ range m, bSplit m k = 1 := by
      linarith
    rwa [heq] at hfin

end K1Weights
end PlanarMapsGrowthFragmentations
