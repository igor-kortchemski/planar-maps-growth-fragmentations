/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Results.FiniteExtinction
public import PlanarMapsGrowthFragmentations.Paths.Ell3Rank

/-!
# Absorption of the growth-fragmentation at extinction
-/

@[expose] public section

open Set
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations
namespace Corollary27Proof

open LampertiPath

private theorem birthAge_lt_lifetime {γ : ℝ} {c : ℝ≥0} {y : Ulam → ℝ≥0 → ℝ}
    {u : Ulam} (hreg : CellPathRegularity (cell γ c y u)) {L : ℝ≥0}
    (hzero : ∀ t ≥ L, cell γ c y u t = 0) (hdrop : drop (cell γ c y u) L = 0)
    (j : ℕ) :
    ∃ b : ℝ≥0, birthAge γ c y (j :: u) = b ∧ b < L := by
  obtain ⟨b, hb⟩ := exists_isRankedJump hreg.2.1 hzero hreg.2.2.2.2.2 j
  refine ⟨b, jumpTime_of_isRankedJump hreg.2.1 hzero hb, ?_⟩
  apply lt_of_not_ge
  intro hLb
  rcases hLb.eq_or_lt with rfl | hLb
  · exact hb.1.ne' hdrop
  · exact hb.1.ne' (drop_eq_zero_of_absorbed hzero hLb)

/-- Every living cell can be traced to a living ancestor at each earlier time. -/
theorem exists_cellAt_pos_of_le {γ : ℝ} {c : ℝ≥0} {y : Ulam → ℝ≥0 → ℝ}
    (hreg : ∀ u, CellPathRegularity (cell γ c y u)) (u : Ulam) {s t : ℝ≥0}
    (hst : s ≤ t) (ht : cellAt γ c y u t ≠ 0) :
    ∃ v, 0 < cellAt γ c y v s := by
  classical
  induction u generalizing s t with
  | nil =>
    use []
    obtain ⟨L, _, hpos, hzero, _⟩ := (hreg []).2.2.2.1
    have hh : t < L := lt_of_not_ge fun h => ht (by simpa [cellAt, birthTime] using hzero t h)
    simpa [cellAt, birthTime] using hpos s (hst.trans_lt hh)
  | cons j u ih =>
    let B := birthTime γ c y (j :: u)
    have hBt : B ≤ (t : ℝ≥0∞) := by
      by_contra hb
      exact ht (ite_eq_right hb)
    have hB : B ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hBt
    by_cases hBs : B ≤ (s : ℝ≥0∞)
    · use j :: u
      rw [cellAt, ite_eq_left hBs]
      obtain ⟨L, _, hpos, hzero, _⟩ := (hreg (j :: u)).2.2.2.1
      have hh : t - B.toNNReal < L := lt_of_not_ge fun h => ht (by
        rw [cellAt, ite_eq_left hBt]
        exact hzero _ h)
      exact hpos _ ((tsub_le_tsub_right hst _).trans_lt hh)
    · obtain ⟨L, _, hpos, hzero, hdrop⟩ := (hreg u).2.2.2.1
      obtain ⟨b, hb, hbL⟩ := birthAge_lt_lifetime (hreg u) hzero hdrop j
      have hsum : B = birthTime γ c y u + (b : ℝ≥0∞) := by simp [B, birthTime, hb]
      have hBu : birthTime γ c y u ≤ B := by rw [hsum]; exact le_self_add
      have hBu' : birthTime γ c y u ≠ ⊤ := ne_top_of_le_ne_top hB hBu
      have hage : B.toNNReal - (birthTime γ c y u).toNNReal = b := by
        rw [hsum, ENNReal.toNNReal_add hBu' ENNReal.coe_ne_top, ENNReal.toNNReal_coe,
          add_tsub_cancel_left]
      have hval : 0 < cellAt γ c y u B.toNNReal := by
        rw [cellAt, ite_eq_left (by rwa [ENNReal.coe_toNNReal hB]), hage]
        exact hpos b hbL
      apply ih (t := B.toNNReal) _ hval.ne'
      exact ENNReal.coe_le_coe.mp (by simpa only [ENNReal.coe_toNNReal hB] using (le_of_not_ge hBs))

/-- The state is absorbing after the extinction time. -/
theorem all_cellAt_zero_of_extinctionTime_lt {γ : ℝ} {c : ℝ≥0} {y : Ulam → ℝ≥0 → ℝ}
    (hreg : ∀ u, CellPathRegularity (cell γ c y u)) {t : ℝ≥0}
    (ht : extinctionTime γ c y < (t : ℝ≥0∞)) : ∀ v, cellAt γ c y v t = 0 := by
  obtain ⟨r, hr⟩ := iInf_lt_iff.mp ht
  obtain ⟨hdead, hrt⟩ := iInf_lt_iff.mp hr
  intro v
  by_contra hv
  obtain ⟨w, hw⟩ := exists_cellAt_pos_of_le hreg v (ENNReal.coe_le_coe.mp hrt.le) hv
  exact hw.ne' (hdead w)

end Corollary27Proof
end PlanarMapsGrowthFragmentations
