/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Theorem1Core
public import PlanarMapsGrowthFragmentations.Proofs.Lemma21Core
public import PlanarMapsGrowthFragmentations.Proofs.Lemma22Core
public import PlanarMapsGrowthFragmentations.Results.BertoinCorollary4
public import PlanarMapsGrowthFragmentations.Results.ExistsCellSystem
public import PlanarMapsGrowthFragmentations.Limit.CellCanonicalBirth

/-!
# Summability inputs for Theorem 1 and Lemmas 21 and 22

Corollary 4 gives an almost surely finite extended-nonnegative-real sum of suprema.  On the
almost-sure event where all cells are regular, this becomes real summability.  The resulting
uniform cubic sum supplies the birth and absolute-time estimates required by Lemmas 21 and 22.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations

universe u

open Generations CellScale LampertiPath

namespace SummabilityInputsNode

/-- The speed occurring in Corollaries 18 and 19 and in Lemmas 21 and 22. -/
private noncomputable def speed : ℝ≥0 := 2 * tTri / aTri

private theorem speed_pos : 0 < speed := by
  have ha : 0 < aTri := by
    unfold aTri
    positivity
  exact div_pos Proposition12Node.peelingSpeed_pos ha

/-- Corollary 4 yields real summability of the suprema on the regular-cell event. -/
private theorem ae_summable_iSup_rpow {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    {γ : ℝ} {c : ℝ≥0} (hγ : 0 < γ) (hc : 0 < c) {q : ℝ} (hq : q ∈ Ioo (2 : ℝ) 3) :
    ∀ᵐ ω ∂μ, Summable fun u => ⨆ t, cell γ c (ξ ω) u t ^ q := by
  have hgen := CellCanonical.cellGenerationLaw hξ hγ hc
  have hfin := (bertoinCorollary4 γ c hγ hc Ω μ ξ hξ).1 q hq
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun u =>
      hgen.aemeasurable_iSup_rpow u q (by linarith [hq.1])) hfin.ne,
    CellMoments.ae_cellPathRegularity μ hξ hγ hc] with ω hsum hy
  have hreal : Summable fun u =>
      (⨆ t, ENNReal.ofReal (cell γ c (ξ ω) u t ^ q)).toReal :=
    ENNReal.summable_toReal hsum.ne
  apply hreal.congr
  intro u
  rw [← ofReal_iSup_rpow_of_cellRegularity (hy u) (by linarith [hq.1]),
    ENNReal.toReal_ofReal (iSup_rpow_nonneg_of_cellRegularity (hy u) (by linarith [hq.1]))]

/-- The regular-cell event and the uniform cubic summability needed in Lemmas 21 and 22. -/
private theorem ae_regular_and_summable_iSup_cube {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ}
    (hξ : IsDriving ξ μ) :
    ∀ᵐ ω ∂μ, (∀ u, CellPathRegularity (cell (1 / 2) speed (ξ ω) u)) ∧
      Summable fun u => ⨆ t, cell (1 / 2) speed (ξ ω) u t ^ (3 : ℝ) := by
  have hq : (5 / 2 : ℝ) ∈ Ioo 2 3 := by norm_num
  have hsum := ae_summable_iSup_rpow hξ (γ := (1 / 2 : ℝ)) (c := speed)
    (by norm_num) speed_pos hq
  filter_upwards [CellMoments.ae_cellPathRegularity μ hξ (γ := (1 / 2 : ℝ))
    (by norm_num) speed_pos, hsum] with ω hy hs
  exact ⟨hy, Theorem1Node.summable_iSup_cube_of_summable hq hy hs⟩

/-- The canonical cell system satisfies all the inputs of Lemma 21. -/
private theorem exists_lemma21Inputs (h18 : Corollary18.{0}) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (ξ : Ω → Ulam → ℝ≥0 → ℝ),
      IsProbabilityMeasure μ ∧ Lemma21Inputs Ω μ ξ := by
  obtain ⟨Ω, mΩ, μ, ξ, hprob, hξ⟩ := existsCellSystem
  let _ : MeasurableSpace Ω := mΩ
  let _ : IsProbabilityMeasure μ := hprob
  refine ⟨Ω, mΩ, μ, ξ, hprob, {
    corollary18 := h18
    driving := hξ
    birth_atomless := ?_
    birth_summable := ?_ }⟩
  · intro v hv ε hε
    exact CellCanonical.birth_atomless hξ (by norm_num) speed_pos v hv ε hε
  · filter_upwards [ae_regular_and_summable_iSup_cube hξ] with ω hω
    obtain ⟨hy, hcube⟩ := hω
    apply Summable.tsum_ofReal_ne_top
    apply Summable.of_nonneg_of_le
      (fun v => pow_nonneg (cell_nonneg_of_cellRegularity (hy v) 0) 3) _ hcube
    intro v
    rw [← Real.rpow_natCast _ 3]
    exact le_ciSup (bddAbove_rpow_of_cellRegularity (hy v) (by norm_num)) 0

end SummabilityInputsNode

open SummabilityInputsNode

/-- Bertoin's Corollary 4 supplies the uniform real summability input to Theorem 1. -/
theorem bertoinUniformSummability : BertoinUniformSummability.{u} := by
  intro Ω _ μ _ ξ hξ c hc
  refine ⟨5 / 2, by norm_num, ?_⟩
  exact ae_summable_iSup_rpow hξ (by norm_num) hc (by norm_num)

/-- Lemma 21 follows from Corollary 18 and the summability given by Corollary 4. -/
theorem lemma21_of_corollary18 (h18 : Corollary18.{0}) : Lemma21 := by
  obtain ⟨Ω, mΩ, μ, ξ, hprob, h⟩ := exists_lemma21Inputs h18
  let _ : MeasurableSpace Ω := mΩ
  let _ : IsProbabilityMeasure μ := hprob
  exact lemma21_of_inputs h

/-- Lemma 22 follows from Corollaries 18 and 19 and the summability given by Corollary 4. -/
theorem lemma22_of_corollaries (h18 : Corollary18.{0}) (h19 : Corollary19.{0}) : Lemma22 := by
  obtain ⟨Ω, mΩ, μ, ξ, hprob, h21⟩ := exists_lemma21Inputs h18
  let _ : MeasurableSpace Ω := mΩ
  let _ : IsProbabilityMeasure μ := hprob
  apply lemma22_of_inputs { h21 with corollary19 := h19, supremum_summable := ?_ }
  filter_upwards [ae_regular_and_summable_iSup_cube h21.driving] with ω hω
  obtain ⟨hy, hcube⟩ := hω
  simp_rw [← Real.rpow_natCast _ 3]
  apply ne_top_of_le_ne_top hcube.tsum_ofReal_ne_top
  apply ENNReal.tsum_le_tsum
  intro v
  apply iSup_le
  intro t
  exact ENNReal.ofReal_le_ofReal (cellAt_cube_le_iSup hy v t)

/-- Theorem 1 follows from Corollaries 18 and 19 through Lemmas 21 and 22. -/
theorem theorem1_of_corollaries (h18 : Corollary18.{0}) (h19 : Corollary19.{0}) :
    Theorem1.{0} := by
  exact theorem1_of_inputs {
    corollary19 := h19
    lemma22 := lemma22_of_corollaries h18 h19
    summability := bertoinUniformSummability }

end PlanarMapsGrowthFragmentations
