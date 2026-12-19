/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.SpineOccupation

/-!
# An offspring potential for the second moment at the stopping line

The spine side-weight bound gives a potential for the creation of pairs of frozen holes.
At a split the two ordered choices of distinct children produce the source term in
the potential equation.
-/

@[expose] public section

open Filter Set
open scoped BigOperators Topology

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

private theorem spineStep_nonneg (r : ℕ → ℝ) (hr : ∀ z, 1 ≤ z → 0 ≤ r z) (z : ℕ) :
    0 ≤ spineStep r z := by
  calc
    0 = spineStep (fun _ => 0) z := by simp [spineStep]
    _ ≤ _ := spineStep_mono hr z

private theorem spineReward_monotone_time (r : ℕ → ℝ) (hr : ∀ z, 1 ≤ z → 0 ≤ r z)
    (z : ℕ) (hz : 1 ≤ z) : Monotone (fun n => spineReward r n z) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing z with
  | zero => exact add_nonneg (hr z hz) (spineStep_nonneg _ (fun _ _ => le_rfl) z)
  | succ n ih =>
    change r z + spineStep (spineReward r n) z ≤ r z + spineStep (spineReward r (n + 1)) z
    exact add_le_add_right (spineStep_mono ih z) _

private theorem spineStep_tendsto {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (h : ∀ z, 1 ≤ z → Tendsto (fun n => f n z) atTop (𝓝 (g z))) {z : ℕ} (hz : 1 ≤ z) :
    Tendsto (fun n => spineStep (f n) z) atTop (𝓝 (spineStep g z)) := by
  unfold spineStep
  apply Tendsto.add
  · exact tendsto_const_nhds.mul (h _ (by omega))
  · apply tendsto_finsetSum
    intro k hk
    have hk' := Finset.mem_range.mp hk
    exact tendsto_const_nhds.mul (tendsto_const_nhds.mul (h _ (by omega)))

private theorem spineSideMean_nonneg (z : ℕ) : 0 ≤ spineSideMean z := by
  unfold spineSideMean
  apply Finset.sum_nonneg
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have hz : 1 ≤ z := by omega
  have hl := spineWeight_pos hz
  have hr := spineWeight_pos (by omega : 1 ≤ z - k)
  have hc : 0 ≤ cycleWeight (k + 1) :=
    div_nonneg (K1Weights.C_pos (Nat.succ_pos k)).le
      (K1Weights.Z_pos partitionFunction (Nat.succ_pos k)).le
  have hdown := spineDown_nonneg k
  positivity

private theorem spineSideMean_mul_cycleWeight {z : ℕ} (hz : 1 ≤ z) :
    cycleWeight z * spineSideMean z =
      ∑ k ∈ Finset.range z, bSplit z k * (2 * cycleWeight (k + 1) * cycleWeight (z - k)) := by
  have hf := (div_pos (K1Weights.C_pos hz) (K1Weights.Z_pos partitionFunction hz)).ne'
  rw [spineSideMean, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have h := marked_split_eq (Finset.mem_range.mp hk)
  calc
    _ = cycleWeight z * (2 * (spineDown k * (spineWeight (z - k) / spineWeight z)) *
        cycleWeight (k + 1)) := by ring
    _ = _ := by
      rw [← h]
      field_simp [show cycleWeight z ≠ 0 from hf]

/-- A nonnegative potential with a cubic cutoff bound pays for the ordered pairs
of distinct offspring at each peel below the cutoff. -/
theorem exists_offspringPair_potential :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ∃ U : ℕ → ℝ,
      (∀ z : ℕ, 1 ≤ z → 0 ≤ U z ∧ U z ≤ C * (m : ℝ) ^ 3 * cycleWeight z) ∧
      ∀ z : ℕ, 1 ≤ z → z ≤ m →
        bNew z * U (z + 1) +
          ∑ k ∈ Finset.range z, bSplit z k *
            (U (k + 1) + U (z - k) + 2 * cycleWeight (k + 1) * cycleWeight (z - k)) =
          U z := by
  obtain ⟨C, hC, hbound⟩ := spineReward_side_le
  refine ⟨C, hC, fun m => ?_⟩
  let r (z : ℕ) := if z ≤ m then spineSideMean z else 0
  let V (z : ℕ) := ⨆ n, spineReward r n z
  have hB (z : ℕ) (hz : 1 ≤ z) : BddAbove (range fun n => spineReward r n z) :=
    ⟨C * (m : ℝ) ^ 3, fun _ ⟨n, hn⟩ => hn ▸ hbound m n z hz⟩
  have hr (z : ℕ) (_ : 1 ≤ z) : 0 ≤ r z := by
    dsimp [r]
    split
    · exact spineSideMean_nonneg z
    · exact le_rfl
  have hlim (z : ℕ) (hz : 1 ≤ z) : Tendsto (fun n => spineReward r n z) atTop (𝓝 (V z)) :=
    tendsto_atTop_ciSup (spineReward_monotone_time r hr z hz) (hB z hz)
  have hV (z : ℕ) (hz : 1 ≤ z) : V z = r z + spineStep V z := by
    have ht := (hlim z hz).comp (tendsto_add_atTop_nat 1)
    have hstep := (tendsto_const_nhds (x := r z)).add (spineStep_tendsto hlim hz)
    exact tendsto_nhds_unique ht hstep
  refine ⟨fun z => cycleWeight z * V z, ?_, ?_⟩
  · intro z hz
    have hf : 0 ≤ cycleWeight z :=
      div_nonneg (K1Weights.C_pos hz).le (K1Weights.Z_pos partitionFunction hz).le
    have h0 : 0 ≤ V z := le_ciSup (hB z hz) 0
    exact ⟨mul_nonneg hf h0, by
      change cycleWeight z * V z ≤ _
      rw [mul_comm (cycleWeight z)]
      exact mul_le_mul_of_nonneg_right (ciSup_le fun n => hbound m n z hz) hf⟩
  · intro z hz hzm
    have hf : 0 < cycleWeight z :=
      div_pos (K1Weights.C_pos hz) (K1Weights.Z_pos partitionFunction hz)
    have hstep := congrArg (fun x => cycleWeight z * x) (hV z hz)
    change cycleWeight z * V z = cycleWeight z * (r z + spineStep V z) at hstep
    rw [mul_add, show r z = spineSideMean z by simp [r, hzm],
      spineSideMean_mul_cycleWeight hz, spineStep_eq_marked hz,
      ← mul_div_assoc, mul_div_cancel_left₀ _ hf.ne'] at hstep
    dsimp only
    rw [hstep]
    simp only [mul_assoc, mul_add, Finset.sum_add_distrib]
    abel

end Lemma25Node
end PlanarMapsGrowthFragmentations
