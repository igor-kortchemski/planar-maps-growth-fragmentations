/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.CellLawRanked
public import PlanarMapsGrowthFragmentations.Limit.CellLawTime
public import PlanarMapsGrowthFragmentations.Limit.LampertiPathCells

/-!
# Measurability of cell systems

Under the deterministic regularity conditions of the cell recursion, all cell paths, their ranked
jumps, birth times, and absolute-time observations are measurable.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.CellLaw.Measurable

open CellLaw.Ranked CellLaw.Time CellMeasurable LampertiPath

/-- The deterministic driver hypotheses which guarantee regularity of every cell path. -/
structure RegularCellDrivers (γ : ℝ) (y : Ulam → ℝ≥0 → ℝ) : Prop where
  cadlag : ∀ u, IsCadlag (y u)
  zero : ∀ u, y u 0 = 0
  decay : ∀ u, Tendsto (y u) atTop atBot
  lifetime : ∀ u, lifetime γ (y u) ≠ ⊤
  nonneg : ∀ u t, 0 ≤ drop (y u) t
  infinite : ∀ u, {t | 0 < drop (y u) t}.Infinite
  ties : ∀ u, InjOn (fun s => Real.exp (Function.leftLim (y u) s) - Real.exp ((y u) s))
    {t | 0 < drop (y u) t}

private theorem cell_regularity {γ : ℝ} {c : ℝ≥0} (hc : 0 < c)
    {y : Ulam → ℝ≥0 → ℝ} (hy : RegularCellDrivers γ y) (u : Ulam) :
    CellPathRegularity (cell γ c y u) :=
  cell_regularity_of_regular_drivers hc hy.cadlag hy.zero hy.decay hy.lifetime hy.nonneg
    hy.infinite hy.ties u

private theorem cell_cadlag {γ : ℝ} {c : ℝ≥0} (hc : 0 < c)
    {y : Ulam → ℝ≥0 → ℝ} (hy : RegularCellDrivers γ y) (u : Ulam) :
    IsCadlag (cell γ c y u) := (cell_regularity hc hy u).2.1

private theorem cell_absorption {γ : ℝ} {c : ℝ≥0} (hc : 0 < c)
    {y : Ulam → ℝ≥0 → ℝ} (hy : RegularCellDrivers γ y) (u : Ulam) :
    ∃ T : ℝ≥0, ∀ t ≥ T, cell γ c y u t = 0 := by
  obtain ⟨T, -, -, habs, -⟩ := (cell_regularity hc hy u).2.2.2.1
  exact ⟨T, habs⟩

private theorem cell_jumpSize_pos {γ : ℝ} {c : ℝ≥0} (hc : 0 < c)
    {y : Ulam → ℝ≥0 → ℝ} (hy : RegularCellDrivers γ y) (u : Ulam) (j : ℕ) :
    0 < jumpSize (cell γ c y u) j := by
  obtain ⟨T, habs⟩ := cell_absorption hc hy u
  obtain ⟨t, ht⟩ := exists_isRankedJump (cell_cadlag hc hy u) habs
    (cell_regularity hc hy u).2.2.2.2.2 j
  rw [jumpSize_of_isRankedJump (cell_cadlag hc hy u) habs ht]
  exact ht.1

private theorem measurable_rpow_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {x : Ω → ℝ≥0} (hx : Measurable x) (hxpos : ∀ ω, 0 < x ω) (a : ℝ) :
    Measurable fun ω => x ω ^ a := by
  let X : Ω → {r : ℝ≥0 // r ≠ 0} := fun ω => ⟨x ω, (hxpos ω).ne'⟩
  have hX : Measurable X := hx.subtype_mk
  have hcont : Continuous fun r : {r : ℝ≥0 // r ≠ 0} => (r.1 : ℝ≥0) ^ a :=
    continuous_iff_continuousAt.2 fun r => by
      simpa only [Function.comp_def] using
        (NNReal.continuousAt_rpow_const (Or.inl r.2)).comp continuousAt_subtype_val
  exact hcont.measurable.comp hX

/-- All cell paths are jointly measurable in the sample and age. -/
theorem measurable_cell {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : ∀ ω u, IsCadlag (ξ ω u))
    (hmeas : ∀ u t, Measurable fun ω => ξ ω u t) {γ : ℝ} {c : ℝ≥0} (hc : 0 < c)
    (hreg : ∀ ω, RegularCellDrivers γ (ξ ω)) (u : Ulam) :
    Measurable fun p : Ω × ℝ≥0 => cell γ c (ξ p.1) u p.2 := by
  induction u with
  | nil =>
      have hlamp := measurable_lamperti (fun ω => hξ ω []) (hmeas []) γ
      have hpair : Measurable fun p : Ω × ℝ≥0 => (p.1, c * p.2) :=
        measurable_fst.prodMk (measurable_const.mul measurable_snd)
      exact hlamp.comp hpair
  | cons j u ih =>
      have hparent : ∀ ω, IsCadlag (cell γ c (ξ ω) u) :=
        fun ω => cell_cadlag hc (hreg ω) u
      have hparentEval : ∀ t, Measurable fun ω => cell γ c (ξ ω) u t :=
        fun t => ih.comp (measurable_id.prodMk measurable_const)
      have habs : ∀ ω, ∃ T : ℝ≥0, ∀ t ≥ T, cell γ c (ξ ω) u t = 0 :=
        fun ω => cell_absorption hc (hreg ω) u
      have hsize : Measurable fun ω => jumpSize (cell γ c (ξ ω) u) j :=
        measurable_jumpSize hparent hparentEval habs j
      have hpos : ∀ ω, 0 < jumpSize (cell γ c (ξ ω) u) j :=
        fun ω => cell_jumpSize_pos hc (hreg ω) u j
      have hxNN : Measurable fun ω => (jumpSize (cell γ c (ξ ω) u) j).toNNReal :=
        measurable_real_toNNReal.comp hsize
      have hpow : Measurable fun ω =>
          (jumpSize (cell γ c (ξ ω) u) j).toNNReal ^ (-γ) :=
        measurable_rpow_of_pos hxNN (fun ω => Real.toNNReal_pos.mpr (hpos ω)) (-γ)
      have hlamp := measurable_lamperti (fun ω => hξ ω (j :: u)) (hmeas (j :: u)) γ
      have htime : Measurable fun p : Ω × ℝ≥0 =>
          (jumpSize (cell γ c (ξ p.1) u) j).toNNReal ^ (-γ) * (c * p.2) :=
        (hpow.comp measurable_fst).mul (measurable_const.mul measurable_snd)
      have hpair : Measurable fun p : Ω × ℝ≥0 => (p.1,
          (jumpSize (cell γ c (ξ p.1) u) j).toNNReal ^ (-γ) * (c * p.2)) :=
        measurable_fst.prodMk htime
      exact (hsize.comp measurable_fst).mul (hlamp.comp hpair)

/-- Ranked times of cell paths are measurable in the sample. -/
theorem measurable_cell_jumpTime {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : ∀ ω u, IsCadlag (ξ ω u))
    (hmeas : ∀ u t, Measurable fun ω => ξ ω u t) {γ : ℝ} {c : ℝ≥0} (hc : 0 < c)
    (hreg : ∀ ω, RegularCellDrivers γ (ξ ω)) (u : Ulam) (j : ℕ) :
    Measurable fun ω => jumpTime (cell γ c (ξ ω) u) j := by
  have hparent : ∀ ω, IsCadlag (cell γ c (ξ ω) u) :=
    fun ω => cell_cadlag hc (hreg ω) u
  have hcell := measurable_cell hξ hmeas hc hreg u
  have heval : ∀ t, Measurable fun ω => cell γ c (ξ ω) u t :=
    fun t => hcell.comp (measurable_id.prodMk measurable_const)
  exact measurable_jumpTime hparent heval (fun ω => cell_absorption hc (hreg ω) u) j

/-- Cell birth ages are measurable. -/
theorem measurable_birthAge {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : ∀ ω u, IsCadlag (ξ ω u))
    (hmeas : ∀ u t, Measurable fun ω => ξ ω u t) {γ : ℝ} {c : ℝ≥0} (hc : 0 < c)
    (hreg : ∀ ω, RegularCellDrivers γ (ξ ω)) (u : Ulam) :
    Measurable fun ω => birthAge γ c (ξ ω) u := by
  cases u with
  | nil => exact measurable_const
  | cons j u => exact measurable_cell_jumpTime hξ hmeas hc hreg u j

/-- Cell birth times are measurable. -/
theorem measurable_birthTime {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : ∀ ω u, IsCadlag (ξ ω u))
    (hmeas : ∀ u t, Measurable fun ω => ξ ω u t) {γ : ℝ} {c : ℝ≥0} (hc : 0 < c)
    (hreg : ∀ ω, RegularCellDrivers γ (ξ ω)) (u : Ulam) :
    Measurable fun ω => birthTime γ c (ξ ω) u := by
  induction u with
  | nil => exact measurable_const
  | cons j u ih =>
      exact ih.add (measurable_birthAge hξ hmeas hc hreg (j :: u))

/-- Cells observed at an absolute time are jointly measurable in the sample and time. -/
theorem measurable_cellAt {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : ∀ ω u, IsCadlag (ξ ω u))
    (hmeas : ∀ u t, Measurable fun ω => ξ ω u t) {γ : ℝ} {c : ℝ≥0} (hc : 0 < c)
    (hreg : ∀ ω, RegularCellDrivers γ (ξ ω)) (u : Ulam) :
    Measurable fun p : Ω × ℝ≥0 => cellAt γ c (ξ p.1) u p.2 := by
  have hbirth := measurable_birthTime hξ hmeas hc hreg u
  have hset : MeasurableSet {p : Ω × ℝ≥0 |
      birthTime γ c (ξ p.1) u ≤ (p.2 : ℝ≥0∞)} :=
    measurableSet_le (hbirth.comp measurable_fst)
      (ENNReal.continuous_coe.measurable.comp measurable_snd)
  have htime : Measurable fun p : Ω × ℝ≥0 =>
      p.2 - (birthTime γ c (ξ p.1) u).toNNReal :=
    measurable_snd.sub (ENNReal.measurable_toNNReal.comp (hbirth.comp measurable_fst))
  have hpair : Measurable fun p : Ω × ℝ≥0 => (p.1,
      p.2 - (birthTime γ c (ξ p.1) u).toNNReal) := measurable_fst.prodMk htime
  exact Measurable.ite hset ((measurable_cell hξ hmeas hc hreg u).comp hpair) measurable_const

end PlanarMapsGrowthFragmentations.CellLaw.Measurable
