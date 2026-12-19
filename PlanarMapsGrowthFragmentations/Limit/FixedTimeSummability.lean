/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Results.BertoinCorollary4
public import PlanarMapsGrowthFragmentations.Proofs.FixedTimeSummabilityInputs

/-!
# Fixed-time summability

Corollary 4 controls every exponent strictly between `2` and `3`. A comparison test extends
this to all larger exponents, including `3`. The endpoint `2` is supplied by the fixed-time
square moment input.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

universe u

namespace PlanarMapsGrowthFragmentations.FixedTime

open Generations LampertiPath

/-- A nonnegative `r`-summable family is `q`-summable for every `q ≥ r`. -/
theorem summable_rpow_of_summable_rpow {x : Ulam → ℝ} (hx : ∀ u, 0 ≤ x u)
    {r q : ℝ} (hr : 0 < r) (hrq : r ≤ q) (hsum : Summable fun u => x u ^ r) :
    Summable fun u => x u ^ q := by
  have hev : ∀ᶠ u in cofinite, x u ^ r ≤ 1 :=
    hsum.tendsto_cofinite_zero.eventually_le_const zero_lt_one
  apply Summable.of_norm_bounded_eventually hsum
  filter_upwards [hev] with u hu
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hx u) q)]
  have hxone : x u ≤ 1 := by
    rcases (hx u).eq_or_lt with hz | hpos
    · simp [← hz]
    · rcases (Real.rpow_le_one_iff_of_pos hpos).mp hu with hbad | hgood
      · linarith [hbad.1]
      · exact hgood.1
  exact Real.rpow_le_rpow_of_exponent_ge' (hx u) hxone hr.le hrq

/-- Corollary 4 gives a.s. summability of the suprema of every fixed power strictly between
`2` and `3`. -/
theorem ae_summable_iSup_rpow {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ξ : Ω → Ulam → ℝ≥0 → ℝ) (hξ : IsDriving ξ μ)
    {q : ℝ} (hq : q ∈ Ioo (2 : ℝ) 3) :
    ∀ᵐ ω ∂μ, Summable fun u => ⨆ t, cell (1 / 2) 1 (ξ ω) u t ^ q := by
  have hγ : (0 : ℝ) < 1 / 2 := by norm_num
  have hgen := CellCanonical.cellGenerationLaw hξ hγ (zero_lt_one : (0 : ℝ≥0) < 1)
  have hfin := (bertoinCorollary4 (1 / 2) 1 hγ zero_lt_one Ω μ ξ hξ).1 q hq
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun u =>
      hgen.aemeasurable_iSup_rpow u q (by linarith [hq.1])) hfin.ne,
    CellMoments.ae_cellPathRegularity μ hξ hγ zero_lt_one] with ω hsum hreg
  have hreal : Summable fun u =>
      (⨆ t, ENNReal.ofReal (cell (1 / 2) 1 (ξ ω) u t ^ q)).toReal :=
    ENNReal.summable_toReal hsum.ne
  apply hreal.congr
  intro u
  rw [← ofReal_iSup_rpow_of_cellRegularity (hreg u) (by linarith [hq.1]),
    ENNReal.toReal_ofReal (iSup_rpow_nonneg_of_cellRegularity (hreg u) (by linarith [hq.1]))]

/-- At a fixed time, Corollary 4 implies summability for every exponent strictly between
`2` and `3`. -/
theorem ae_summable_cellAt_rpow {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ξ : Ω → Ulam → ℝ≥0 → ℝ) (hξ : IsDriving ξ μ)
    {q : ℝ} (hq : q ∈ Ioo (2 : ℝ) 3) :
    ∀ᵐ ω ∂μ, ∀ t, Summable fun u => cellAt (1 / 2) 1 (ξ ω) u t ^ q := by
  have hγ : (0 : ℝ) < 1 / 2 := by norm_num
  filter_upwards [ae_summable_iSup_rpow μ ξ hξ hq,
    CellMoments.ae_cellPathRegularity μ hξ hγ zero_lt_one] with ω hsum hreg
  intro t
  apply Summable.of_nonneg_of_le
    (fun u => Real.rpow_nonneg (cellAt_nonneg hreg u t) q) _ hsum
  intro u
  classical
  rw [cellAt]
  split_ifs
  · exact le_ciSup (bddAbove_rpow_of_cellRegularity (hreg u) (by linarith [hq.1])) _
  · rw [Real.zero_rpow (by linarith [hq.1] : q ≠ 0)]
    exact iSup_rpow_nonneg_of_cellRegularity (hreg u) (by linarith [hq.1])

/-- The fixed-time square bound implies a.s. square-summability. -/
theorem ae_summable_cellAt_square (hsq : FixedTimeSquareBound.{u}) {Ω : Type u}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : Ω → Ulam → ℝ≥0 → ℝ) (hξ : IsDriving ξ μ) (t : ℝ≥0) :
    ∀ᵐ ω ∂μ, Summable fun u => cellAt (1 / 2) 1 (ξ ω) u t ^ (2 : ℝ) := by
  obtain ⟨hmeas, hbound⟩ := hsq Ω μ ξ hξ t
  have hfin : (∫⁻ ω, ∑' u,
      ENNReal.ofReal (cellAt (1 / 2) 1 (ξ ω) u t ^ (2 : ℝ)) ∂μ) < ⊤ :=
    hbound.trans_lt (by exact ENNReal.one_lt_top)
  have hγ : (0 : ℝ) < 1 / 2 := by norm_num
  filter_upwards [ae_lt_top' hmeas hfin.ne,
    CellMoments.ae_cellPathRegularity μ hξ hγ zero_lt_one] with ω hsum hreg
  have hreal : Summable fun u =>
      (ENNReal.ofReal (cellAt (1 / 2) 1 (ξ ω) u t ^ (2 : ℝ))).toReal :=
    ENNReal.summable_toReal hsum.ne
  apply hreal.congr
  intro u
  exact ENNReal.toReal_ofReal (Real.rpow_nonneg (cellAt_nonneg hreg u t) 2)

/-- Every exponent in `(2, 3]` is controlled by some exponent supplied by Corollary 4. -/
theorem summable_cellAt_of_gt_two {Ω : Type u} {ω : Ω} {ξ : Ω → Ulam → ℝ≥0 → ℝ} {t : ℝ≥0}
    (hreg : ∀ u, CellPathRegularity (cell (1 / 2) 1 (ξ ω) u))
    (hall : ∀ r ∈ Ioo (2 : ℝ) 3, Summable fun u => cellAt (1 / 2) 1 (ξ ω) u t ^ r)
    {q : ℝ} (hq : q ∈ Ioc (2 : ℝ) 3) :
    Summable fun u => cellAt (1 / 2) 1 (ξ ω) u t ^ q := by
  let r := min ((2 + q) / 2) (5 / 2 : ℝ)
  have hr : r ∈ Ioo (2 : ℝ) 3 := by
    constructor
    · dsimp [r]
      exact lt_min (by linarith [hq.1]) (by norm_num)
    · exact (min_le_right _ _).trans_lt (by norm_num)
  have hrq : r ≤ q := by
    apply (min_le_left _ _).trans
    linarith [hq.1]
  exact summable_rpow_of_summable_rpow (fun u => cellAt_nonneg hreg u t)
    (by linarith [hr.1]) hrq (hall r hr)

/-- A countable family of exponents tending to `2` controls every exponent in `(2, 3]`. -/
theorem summable_cellAt_of_gt_two_of_sequence {Ω : Type u} {ω : Ω}
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} {t : ℝ≥0}
    (hreg : ∀ u, CellPathRegularity (cell (1 / 2) 1 (ξ ω) u))
    (hall : ∀ n : ℕ, Summable fun u =>
      cellAt (1 / 2) 1 (ξ ω) u t ^ (2 + 1 / ((n : ℝ) + 2)))
    {q : ℝ} (hq : q ∈ Ioc (2 : ℝ) 3) :
    Summable fun u => cellAt (1 / 2) 1 (ξ ω) u t ^ q := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hq.1)
  have hlt : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
    one_div_lt_one_div_of_lt (by positivity) (by norm_num)
  apply summable_rpow_of_summable_rpow (fun u => cellAt_nonneg hreg u t)
    (by positivity) (q := q) (by linarith) (hall n)

/-- The full fixed-time assertion, conditional on the many-to-one square estimate. -/
theorem fixedTimeSummability_of_inputs (hsq : FixedTimeSquareBound.{u}) :
    FixedTimeSummability.{u} := by
  intro Ω _ μ _ ξ hξ t
  have hγ : (0 : ℝ) < 1 / 2 := by norm_num
  have hseq (n : ℕ) : 2 + 1 / ((n : ℝ) + 2) ∈ Ioo (2 : ℝ) 3 := by
    have hfrac : 1 / ((n : ℝ) + 2) ∈ Ioo (0 : ℝ) 1 := by
      constructor
      · positivity
      · apply (div_lt_one (by positivity)).2
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
    exact ⟨by linarith [hfrac.1], by linarith [hfrac.2]⟩
  filter_upwards [ae_summable_cellAt_square hsq μ ξ hξ t,
    CellMoments.ae_cellPathRegularity μ hξ hγ zero_lt_one,
    ae_all_iff.2 (fun n : ℕ => ae_summable_cellAt_rpow μ ξ hξ (hseq n))]
    with ω hsquare hreg hall
  intro q hq
  rcases eq_or_lt_of_le hq.1 with hq2 | hq2
  · rw [← hq2]
    exact hsquare
  · exact summable_cellAt_of_gt_two_of_sequence hreg (fun n => hall n t) ⟨hq2, hq.2⟩

end PlanarMapsGrowthFragmentations.FixedTime
