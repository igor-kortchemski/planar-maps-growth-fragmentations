/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.Basic

/-!
# Almost sure control of countably many clock errors along a subsequence
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations.Corollary19Node

/-- Countably many sequences of exceptional events with vanishing probabilities can be
avoided eventually along one deterministic subsequence. -/
theorem exists_subseq_ae_avoid {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {I : Type*} [Countable I] (bad : I → ℕ → Set Ω)
    (hbad : ∀ i, Tendsto (fun n => μ (bad i n)) atTop (𝓝 0)) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ w ∂μ, ∀ i,
      ∀ᶠ n in atTop, w ∉ bad i (r n) := by
  classical
  by_cases hempty : Nonempty I
  · let _ : Nonempty I := hempty
    obtain ⟨index, hindex⟩ := exists_surjective_nat I
    let B (k n : ℕ) := ⋃ i : Fin (k + 1), bad (index i) n
    have hB (k : ℕ) : Tendsto (fun n => μ (B k n)) atTop (𝓝 0) := by
      have hsum : Tendsto (fun n => ∑ i : Fin (k + 1), μ (bad (index i) n)) atTop (𝓝 0) := by
        simpa only [Finset.sum_const_zero] using
          tendsto_finsetSum (Finset.univ : Finset (Fin (k + 1)))
            (fun i _ => hbad (index i))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
        (fun _ => zero_le) fun n => (measure_iUnion_le _).trans_eq (tsum_fintype _)
    let δ (k : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ k
    have hδ k : 0 < δ k := ENNReal.pow_pos (by norm_num) _
    choose N hN using fun k =>
      eventually_atTop.mp ((hB k).eventually (Iio_mem_nhds (hδ k)))
    let r : ℕ → ℕ := Nat.rec (N 0) (fun k i => max (i + 1) (N (k + 1)))
    have hr : StrictMono r :=
      strictMono_nat_of_lt_succ fun k => (Nat.lt_succ_self _).trans_le (le_max_left _ _)
    have hNr : ∀ k, N k ≤ r k := by
      intro k
      cases k with
      | zero => rfl
      | succ k => exact le_max_right _ _
    have hs : (∑' k, μ (B k (r k))) ≠ ⊤ := by
      apply ne_top_of_le_ne_top (b := ∑' k, δ k)
      · rw [ENNReal.tsum_geometric_two]
        exact ENNReal.ofNat_ne_top
      · exact ENNReal.tsum_le_tsum fun k => (hN k (r k) (hNr k)).le
    refine ⟨r, hr, ?_⟩
    filter_upwards [ae_eventually_notMem hs] with w hw i
    obtain ⟨k, rfl⟩ := hindex i
    filter_upwards [hw, eventually_ge_atTop k] with n hn hkn hmem
    exact hn (mem_iUnion.mpr ⟨⟨k, Nat.lt_succ_of_le hkn⟩, hmem⟩)
  · let _ : IsEmpty I := not_nonempty_iff.mp hempty
    exact ⟨id, strictMono_id, ae_of_all _ fun _ i => isEmptyElim i⟩

end PlanarMapsGrowthFragmentations.Corollary19Node
