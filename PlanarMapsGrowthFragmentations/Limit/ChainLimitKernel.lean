/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Results.PartitionFunction
public import PlanarMapsGrowthFragmentations.Weights.Kernels
public import SelfSimilarMarkovChains.MainStatements

/-!
# The perimeter kernel on positive integers
-/

@[expose] public section

open Filter MeasureTheory Set Topology Finset
open scoped ENNReal NNReal
open SelfSimilarMarkovChains

namespace PlanarMapsGrowthFragmentations.D61

/-- Above perimeter two, the next state is positive and its ratio is at least one half. -/
theorem kernel_eq_zero_of_outside {m q : ℕ} (hm : 3 ≤ m)
    (hq : q = 0 ∨ q > m + 1 ∨ 2 * q < m) : kernel m q = 0 := by
  unfold kernel
  apply sum_eq_zero
  intro d _
  have hn : (q, d) ≠ (m + 1, 0) := by
    intro h
    have := congrArg Prod.fst h
    omega
  simp only [markedKernel, ite_eq_right (show m ≠ 0 by omega), hn,
    show m ≠ 2 by omega, false_and, ite_false, zero_add]
  apply sum_eq_zero
  intro k hk
  have hk' := mem_range.mp hk
  have hs : (q, d) ≠ (max (k + 1) (m - k), min (k + 1) (m - k)) := by
    intro h
    have he : q = max (k + 1) (m - k) := congrArg Prod.fst h
    have h₁ := le_max_left (k + 1) (m - k)
    have h₂ := le_max_right (k + 1) (m - k)
    have h₃ : max (k + 1) (m - k) ≤ m + 1 := max_le (by omega) (by omega)
    omega
  rw [ite_eq_right hs]

/-- The nonzero perimeters carry the entire mass of a row above two. -/
theorem tsum_positive {m : ℕ} (hm : 3 ≤ m) :
    (∑' q : ℕ+, ENNReal.ofReal (kernel m q)) = 1 := by
  have h := K1Weights.hasSum_kernel partitionFunction m
  have he : (∑' q : ℕ, ENNReal.ofReal (kernel m q)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (K1Weights.kernel_nonneg partitionFunction m)
      h.summable, h.tsum_eq, ENNReal.ofReal_one]
  change (∑' q : ↥({q : ℕ | 0 < q}), ENNReal.ofReal (kernel m q)) = 1
  rw [_root_.tsum_subtype {q : ℕ | 0 < q} (fun q => ENNReal.ofReal (kernel m q))]
  convert he using 1
  apply tsum_congr
  intro q
  by_cases hq : 0 < q
  · exact indicator_of_mem hq _
  · have hq0 : q = 0 := by omega
    have hnq : q ∉ {q : ℕ | 0 < q} := hq
    rw [indicator_of_notMem hnq, kernel_eq_zero_of_outside hm (Or.inl hq0), ENNReal.ofReal_zero]

/-- The probability row on positive perimeters above two. -/
noncomputable def positiveRow (n : ℕ+) (hn : 3 ≤ (n : ℕ)) : PMF ℕ+ :=
  ⟨fun q => ENNReal.ofReal (kernel n q), ENNReal.summable.hasSum_iff.mpr (tsum_positive hn)⟩

/-- The modified perimeter chain keeps the original rows above two and absorbs at one and two. -/
noncomputable def positiveKernel (n : ℕ+) : PMF ℕ+ :=
  if hn : 3 ≤ (n : ℕ) then positiveRow n hn else PMF.pure n

theorem positiveKernel_apply_of_ge {n : ℕ+} (hn : 3 ≤ (n : ℕ)) (q : ℕ+) :
    positiveKernel n q = ENNReal.ofReal (kernel n q) := by
  rw [positiveKernel, dite_eq_left hn]
  rfl

theorem positiveKernel_apply_of_lt {n : ℕ+} (hn : (n : ℕ) < 3) (q : ℕ+) :
    positiveKernel n q = if q = n then 1 else 0 := by
  simp [positiveKernel, not_le_of_gt hn, PMF.pure_apply]

private theorem kernel_pred_pos {m : ℕ} (hm : 3 ≤ m) : 0 < kernel m (m - 1) := by
  have hmax : max (1 + 1) (m - 1) = m - 1 := max_eq_right (by omega)
  have hmin : min (1 + 1) (m - 1) = 2 := min_eq_left (by omega)
  have hsplit := K1Weights.bSplit_pos partitionFunction (m := m) (k := 1) (by omega) (by omega)
  have hbound : bSplit m 1 ≤ markedKernel m (m - 1, 2) := by
    have hs := single_le_sum
      (f := fun k => if (m - 1, 2) = (max (k + 1) (m - k), min (k + 1) (m - k))
        then bSplit m k else 0)
      (s := range m) (a := 1)
      (fun k hk => by
        split_ifs
        · exact K1Weights.bSplit_nonneg partitionFunction (by omega) (mem_range.mp hk)
        · exact le_rfl) (mem_range.mpr (by omega : 1 < m))
    simp only [hmax, hmin, ite_true] at hs
    simpa [markedKernel, show m ≠ 0 by omega, show m ≠ 2 by omega, Prod.ext_iff,
      show m - 1 ≠ m + 1 by omega] using hs
  exact hsplit.trans_le (hbound.trans (single_le_sum
    (fun d _ => K1Weights.markedKernel_nonneg partitionFunction m (m - 1, d))
    (mem_range.mpr (by omega : 2 < m + 2))))

/-- The modified positive chain can follow successive decrements to reach perimeter two. -/
theorem accessible : Accessible positiveKernel 2 := by
  have h (m : ℕ) : ∀ hm : 0 < m, ∃ (k : ℕ) (x : ℕ → ℕ+), x 0 = ⟨m, hm⟩ ∧
      x k ≤ 2 ∧ ∀ i < k, positiveKernel (x i) (x (i + 1)) ≠ 0 := by
    induction m with
    | zero => omega
    | succ m ih =>
      intro hm
      by_cases hsmall : m + 1 ≤ 2
      · exact ⟨0, fun _ => ⟨m + 1, hm⟩, rfl, hsmall, by omega⟩
      obtain ⟨k, x, hx, hk, hs⟩ := ih (by omega)
      let y : ℕ → ℕ+ := fun i => Nat.casesOn i ⟨m + 1, hm⟩ x
      refine ⟨k + 1, y, rfl, hk, ?_⟩
      intro i hi
      cases i with
      | zero =>
        change positiveKernel ⟨m + 1, hm⟩ (x 0) ≠ 0
        have hge : 3 ≤ ((⟨m + 1, hm⟩ : ℕ+) : ℕ) := by
          change 3 ≤ m + 1
          omega
        have hp := positiveKernel_apply_of_ge hge (x 0)
        rw [hx] at hp
        rw [hx, hp]
        apply (ENNReal.ofReal_pos.mpr _).ne'
        change 0 < kernel (m + 1) m
        simpa using kernel_pred_pos (show 3 ≤ m + 1 by omega)
      | succ i => exact hs i (by omega)
  intro n
  exact h n n.pos

end PlanarMapsGrowthFragmentations.D61
