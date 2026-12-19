/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.LampertiPathCells

/-!
# Dependence of a cell system on its ancestors

The cell recursion only uses the drivers indexed by suffixes. This module records the resulting
restriction properties for cells, birth times, and cells observed at an absolute time.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.CellLaw.Dependence

open LampertiPath

/-- The path of a cell depends only on the drivers of its ancestors, itself included. -/
theorem cell_eq_of_suffix {γ : ℝ} {c : ℝ≥0} {y z : Ulam → ℝ≥0 → ℝ} (u : Ulam)
    (h : ∀ v, v <:+ u → y v = z v) : cell γ c y u = cell γ c z u := by
  induction u with
  | nil =>
      funext t
      simp only [cell]
      rw [h [] (by simp)]
  | cons j u ih =>
      have hparent : cell γ c y u = cell γ c z u := ih fun v hv =>
        h v (hv.trans (by simp))
      funext t
      simp only [cell]
      rw [hparent, h (j :: u) (by simp)]

/-- A birth time depends only on the drivers of the strict ancestors of the word. -/
theorem birthTime_eq_of_strict_suffix {γ : ℝ} {c : ℝ≥0} {y z : Ulam → ℝ≥0 → ℝ} (u : Ulam)
    (h : ∀ v, v <:+ u → v ≠ u → y v = z v) :
    birthTime γ c y u = birthTime γ c z u := by
  induction u with
  | nil => rfl
  | cons j u ih =>
      have hparent : birthTime γ c y u = birthTime γ c z u := ih fun v hv _ =>
        h v (hv.trans (by simp)) (by
          intro heq
          rw [heq] at hv
          have hl := hv.length_le
          simp at hl)
      have hcell : cell γ c y u = cell γ c z u := cell_eq_of_suffix u fun v hv =>
        h v (hv.trans (by simp)) (by
          intro heq
          rw [heq] at hv
          have hl := hv.length_le
          simp at hl)
      simp only [birthTime, birthAge]
      rw [hparent, hcell]

/-- If all drivers start at zero, an initial cell size depends only on its strict ancestors. -/
theorem cell_zero_eq_of_strict_suffix {γ : ℝ} {c : ℝ≥0} {y z : Ulam → ℝ≥0 → ℝ}
    (hy : ∀ u, IsCadlag (y u)) (hy0 : ∀ u, y u 0 = 0)
    (hz : ∀ u, IsCadlag (z u)) (hz0 : ∀ u, z u 0 = 0) (u : Ulam)
    (h : ∀ v, v <:+ u → v ≠ u → y v = z v) :
    cell γ c y u 0 = cell γ c z u 0 := by
  induction u with
  | nil => simp only [cell, mul_zero, lamperti_zero (hy []) (hy0 []),
      lamperti_zero (hz []) (hz0 [])]
  | cons j u ih =>
      have hparent : cell γ c y u = cell γ c z u := cell_eq_of_suffix u fun v hv =>
        h v (hv.trans (by simp)) (by
          intro heq
          rw [heq] at hv
          have hl := hv.length_le
          simp at hl)
      simp only [cell, mul_zero, lamperti_zero (hy _) (hy0 _),
        lamperti_zero (hz _) (hz0 _), mul_one]
      rw [hparent]

/-- The absolute-time cell observation has the same ancestor dependence as the cell and its birth
time. -/
theorem cellAt_eq_of_suffix {γ : ℝ} {c : ℝ≥0} {y z : Ulam → ℝ≥0 → ℝ} (u : Ulam)
    (h : ∀ v, v <:+ u → y v = z v) (t : ℝ≥0) :
    cellAt γ c y u t = cellAt γ c z u t := by
  have hcell : cell γ c y u = cell γ c z u := cell_eq_of_suffix u h
  have hstrict : ∀ v, v <:+ u → v ≠ u → y v = z v := fun v hv _ => h v hv
  have hbirth := birthTime_eq_of_strict_suffix (γ := γ) (c := c) u hstrict
  simp only [cellAt, hcell, hbirth]

end PlanarMapsGrowthFragmentations.CellLaw.Dependence
