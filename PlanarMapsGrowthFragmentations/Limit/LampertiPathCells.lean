/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.LampertiPathScaling

/-!
# Regularity of all cells under deterministic regularity assumptions

The cell recursion is regular whenever every driving path has finite lifetime, tends to `−∞`, has
no upward jump, has infinitely many downward jumps, and has distinct Lamperti drop sizes.
-/

@[expose] public section

open Filter Function Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.LampertiPath

/-- Deterministic regularity of a cell path, including the jump supply needed by its daughters. -/
def CellPathRegularity (f : ℝ≥0 → ℝ) : Prop :=
  0 < f 0 ∧ IsCadlag f ∧ (∀ t, 0 ≤ drop f t) ∧
    (∃ T : ℝ≥0, 0 < T ∧ (∀ t < T, 0 < f t) ∧ (∀ t ≥ T, f t = 0) ∧ drop f T = 0) ∧
    InjOn (drop f) {t | 0 < drop f t} ∧ {t | 0 < drop f t}.Infinite

private theorem cell_nil_eq_scaled {γ : ℝ} {c : ℝ≥0} {y : Ulam → ℝ≥0 → ℝ} (t : ℝ≥0) :
    cell γ c y [] t = scaled γ (y []) 1 c t := by
  simp [cell, scaled]

private theorem cell_cons_eq_scaled {γ : ℝ} {c : ℝ≥0} {y : Ulam → ℝ≥0 → ℝ}
    {j : ℕ} {u : Ulam} (hx : 0 < jumpSize (cell γ c y u) j) (t : ℝ≥0) :
    cell γ c y (j :: u) t =
      scaled γ (y (j :: u)) (jumpSize (cell γ c y u) j).toNNReal c t := by
  simp only [cell, scaled, Real.coe_toNNReal _ hx.le, mul_assoc]

/-- Every cell is regular when all driving paths satisfy the deterministic regularity conditions. -/
theorem cell_regularity_of_regular_drivers {γ : ℝ} {c : ℝ≥0} (hc : 0 < c)
    {y : Ulam → ℝ≥0 → ℝ} (hy : ∀ u, IsCadlag (y u)) (hy0 : ∀ u, y u 0 = 0)
    (hdecay : ∀ u, Tendsto (y u) atTop atBot) (hlife : ∀ u, lifetime γ (y u) ≠ ⊤)
    (hnonneg : ∀ u t, 0 ≤ drop (y u) t)
    (hinf : ∀ u, {t | 0 < drop (y u) t}.Infinite)
    (hties : ∀ u, InjOn (fun s => Real.exp (Function.leftLim (y u) s) - Real.exp ((y u) s))
      {t | 0 < drop (y u) t}) :
    ∀ u, CellPathRegularity (cell γ c y u) := by
  have hlamp_nonneg (u : Ulam) : ∀ t, 0 ≤ drop (lamperti γ (y u)) t :=
    drop_lamperti_nonneg (hy u) (hdecay u) (hlife u) (hnonneg u)
  have hlamp_inf (u : Ulam) : {t | 0 < drop (lamperti γ (y u)) t}.Infinite :=
    infinite_drop_lamperti (hy u) (hinf u)
  have hlamp_ties (u : Ulam) : InjOn (drop (lamperti γ (y u)))
      {t | 0 < drop (lamperti γ (y u)) t} :=
    injOn_drop_lamperti (hy u) (hdecay u) (hlife u) (hties u)
  intro u
  induction u with
  | nil =>
      have h := scaled_regularity (hy []) (hy0 []) (hdecay []) (hlife []) zero_lt_one hc
        (hlamp_nonneg []) (hlamp_inf []) (hlamp_ties [])
      have heq : cell γ c y [] = scaled γ (y []) 1 c := funext cell_nil_eq_scaled
      rw [CellPathRegularity, heq]
      exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2, h.2⟩
  | cons j u ih =>
      obtain ⟨hpos, hcad, hdrops, hextinction, hties_parent, hinf_parent⟩ := ih
      obtain ⟨t, ht⟩ := exists_isRankedJump hcad hextinction.choose_spec.2.2.1 hinf_parent j
      have hx : 0 < jumpSize (cell γ c y u) j := by
        rw [jumpSize_of_isRankedJump hcad hextinction.choose_spec.2.2.1 ht]
        exact ht.1
      have h := scaled_regularity (hy (j :: u)) (hy0 (j :: u)) (hdecay (j :: u))
        (hlife (j :: u)) (Real.toNNReal_pos.mpr hx) hc (hlamp_nonneg (j :: u))
        (hlamp_inf (j :: u)) (hlamp_ties (j :: u))
      have heq : cell γ c y (j :: u) =
          scaled γ (y (j :: u)) (jumpSize (cell γ c y u) j).toNNReal c :=
        funext (cell_cons_eq_scaled hx)
      rw [CellPathRegularity, heq]
      exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2, h.2⟩

end PlanarMapsGrowthFragmentations.LampertiPath
