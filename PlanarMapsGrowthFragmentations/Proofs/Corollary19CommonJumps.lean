/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary19BirthShift
public import PlanarMapsGrowthFragmentations.Proofs.Corollary19DistinctSplits

/-!
# Common jumps of two limiting absolute-height paths
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.Corollary19Node

open LampertiPath Lemma17Node CellLaw.Measurable

private theorem rankedBirthAge {y : Ulam → ℝ≥0 → ℝ} {γ : ℝ} {c : ℝ≥0}
    (hc : 0 < c) (hy : RegularCellDrivers γ y) (u : Ulam) (j : ℕ) :
    ∃ s : ℝ≥0, 0 < s ∧ IsRankedJump (cell γ c y u) j s ∧
      birthAge γ c y (j :: u) = (s : ℝ≥0∞) := by
  obtain ⟨_, hcad, _, ⟨T, _, _, h0, _⟩, _, hinf⟩ := cell_has_regular_path hc hy u
  obtain ⟨s, hs⟩ := exists_isRankedJump hcad h0 hinf j
  have hs0 : 0 < s := pos_of_ne_zero (by
    rintro rfl
    have hh := hs.1
    simp [drop, leftLim_eq_of_isBot isBot_zero] at hh)
  exact ⟨s, hs0, hs, jumpTime_of_isRankedJump hcad h0 hs⟩

/-- All ranked limiting daughters are born at finite absolute times under regular drivers. -/
theorem birthTime_ne_top {y : Ulam → ℝ≥0 → ℝ} {γ : ℝ} {c : ℝ≥0}
    (hc : 0 < c) (hy : RegularCellDrivers γ y) (u : Ulam) : birthTime γ c y u ≠ ⊤ := by
  induction u with
  | nil => simp [birthTime]
  | cons j u ih =>
    obtain ⟨s, _, _, hs⟩ := rankedBirthAge hc hy u j
    rw [birthTime, hs]
    exact ENNReal.add_ne_top.mpr ⟨ih, ENNReal.coe_ne_top⟩

/-- With regular drivers the absolute cell is the age path started at its finite birth time. -/
theorem cellAt_eq_fromBirth {y : Ulam → ℝ≥0 → ℝ} {γ : ℝ} {c : ℝ≥0}
    (hc : 0 < c) (hy : RegularCellDrivers γ y) (u : Ulam) :
    cellAt γ c y u = fromBirth (birthTime γ c y u).toNNReal (cell γ c y u) := by
  funext t
  rw [cellAt, fromBirth]
  simp only [← ENNReal.coe_le_coe (r := (birthTime γ c y u).toNNReal),
    ENNReal.coe_toNNReal (birthTime_ne_top hc hy u)]

/-- A jump of a limiting absolute path belongs to a ranked split, either by the cell itself or
by its mother at the cell's birth. -/
theorem exists_split_of_drop_cellAt {y : Ulam → ℝ≥0 → ℝ} {γ : ℝ} {c : ℝ≥0}
    (hc : 0 < c) (hy : RegularCellDrivers γ y) {u : Ulam} {t : ℝ≥0}
    (ht : drop (cellAt γ c y u) t ≠ 0) :
    ∃ (v : Ulam) (j : ℕ) (s : ℝ≥0), IsRankedJump (cell γ c y v) j s ∧
      t = (birthTime γ c y v).toNNReal + s ∧ (u = v ∨ u = j :: v) := by
  let b := (birthTime γ c y u).toNNReal
  rw [cellAt_eq_fromBirth hc hy u] at ht
  rcases lt_trichotomy t b with h | h | h
  · have hh : drop (fromBirth b (cell γ c y u)) t = 0 := by
      by_cases ht0 : t = 0
      · subst t
        simp [drop, leftLim_eq_of_isBot isBot_zero]
      · have he : fromBirth b (cell γ c y u) =ᶠ[𝓝[<] t] fun _ => 0 := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          exact ite_eq_right ((show s < t from hs).trans h).not_ge
        let : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_of_ne_zero ht0⟩
        rw [drop, leftLim_eq_of_tendsto (tendsto_const_nhds.congr' he.symm), fromBirth,
          ite_eq_right h.not_ge, sub_zero]
    exact (ht hh).elim
  · cases u with
    | nil =>
      have he : t = 0 := h
      exact (ht (by rw [he]; simp [drop, leftLim_eq_of_isBot isBot_zero])).elim
    | cons j v =>
      obtain ⟨s, _, hs, ha⟩ := rankedBirthAge hc hy v j
      refine ⟨v, j, s, hs, ?_, Or.inr rfl⟩
      change t = (birthTime γ c y (j :: v)).toNNReal at h
      rw [h, birthTime, ha, ENNReal.toNNReal_add (birthTime_ne_top hc hy v) ENNReal.coe_ne_top,
        ENNReal.toNNReal_coe]
  · have ⟨_, hcad, hnonneg, ⟨T, _, _, h0, _⟩, _, _⟩ := cell_has_regular_path hc hy u
    rw [drop_fromBirth_of_lt hcad h] at ht
    obtain ⟨j, hj⟩ := exists_isRankedJump_of_pos hcad h0
      (lt_of_le_of_ne (hnonneg (t - b)) ht.symm)
    exact ⟨u, j, t - b, hj, (add_tsub_cancel_of_le h.le).symm, Or.inl rfl⟩

/-- If the positive-age splits of different cells occur at distinct absolute times, the only
common jumps of distinct absolute paths are those of a mother and her newborn daughter. -/
theorem common_drop_cellAt {y : Ulam → ℝ≥0 → ℝ} {γ : ℝ} {c : ℝ≥0}
    (hc : 0 < c) (hy : RegularCellDrivers γ y)
    (hsep : ∀ u v : Ulam, u ≠ v → ∀ s t,
      0 < drop (cell γ c y u) s → 0 < drop (cell γ c y v) t →
      (birthTime γ c y u).toNNReal + s ≠ (birthTime γ c y v).toNNReal + t)
    {u v : Ulam} (huv : u ≠ v) {t : ℝ≥0}
    (hu : drop (cellAt γ c y u) t ≠ 0) (hv : drop (cellAt γ c y v) t ≠ 0) :
    ∃ (j : ℕ) (s : ℝ≥0),
      ((v = j :: u ∧ IsRankedJump (cell γ c y u) j s ∧
        t = (birthTime γ c y u).toNNReal + s) ∨
       (u = j :: v ∧ IsRankedJump (cell γ c y v) j s ∧
        t = (birthTime γ c y v).toNNReal + s)) := by
  obtain ⟨a, i, s, hsi, hts, hua⟩ := exists_split_of_drop_cellAt hc hy hu
  obtain ⟨a', j, s', hsj, hts', hva⟩ := exists_split_of_drop_cellAt hc hy hv
  have he : a = a' := by
    by_contra hne
    exact hsep a a' hne s s' hsi.1 hsj.1 (hts.symm.trans hts')
  subst a'
  have he' : s = s' := add_left_cancel (hts.symm.trans hts')
  subst s'
  have hij := hsi.2.symm.trans hsj.2
  have hij : i = j := by exact_mod_cast hij
  subst j
  rcases hua with rfl | rfl <;> rcases hva with rfl | rfl
  · exact (huv rfl).elim
  · exact ⟨i, s, Or.inl ⟨rfl, hsi, hts⟩⟩
  · exact ⟨i, s, Or.inr ⟨rfl, hsi, hts⟩⟩
  · exact (huv rfl).elim

end PlanarMapsGrowthFragmentations.Corollary19Node
