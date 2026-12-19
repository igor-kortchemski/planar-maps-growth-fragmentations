/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.ExponentsGammaNu

/-!
# Sign of `κ`

The Gamma recurrence determines the sign on each interval separated by `2` and `3`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology intervalIntegral
open scoped ENNReal NNReal Topology

namespace PlanarMapsGrowthFragmentations.K2

lemma Gamma_q_sub_three_neg_of_between {q : ℝ} (hq2 : 2 < q) (hq3 : q < 3) :
    Real.Gamma (q - 3) < 0 := by
  have h := Real.Gamma_add_one (s := q - 3) (by linarith)
  rw [show q - 3 + 1 = q - 2 by ring] at h
  have hpos : 0 < Real.Gamma (q - 2) := Real.Gamma_pos_of_pos (by linarith)
  by_contra hn
  have hn' : 0 ≤ Real.Gamma (q - 3) := le_of_not_gt hn
  have hm : (q - 3) * Real.Gamma (q - 3) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hn'
  rw [← h] at hm
  linarith

lemma Gamma_q_sub_three_pos_of_between {q : ℝ} (hq : 3 / 2 < q) (hq2 : q < 2) :
    0 < Real.Gamma (q - 3) := by
  have h3 := Real.Gamma_add_one (s := q - 3) (by linarith)
  have h2 := Real.Gamma_add_one (s := q - 2) (by linarith)
  rw [show q - 3 + 1 = q - 2 by ring] at h3
  rw [show q - 2 + 1 = q - 1 by ring] at h2
  have hpos : 0 < Real.Gamma (q - 1) := Real.Gamma_pos_of_pos (by linarith)
  by_contra hn
  have hn' : Real.Gamma (q - 3) ≤ 0 := le_of_not_gt hn
  have hm3 : 0 ≤ (q - 3) * Real.Gamma (q - 3) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) hn'
  rw [← h3] at hm3
  have hm2 : (q - 2) * Real.Gamma (q - 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hm3
  rw [← h2] at hm2
  linarith

lemma kappa_nonpos_iff_of_gt {q : ℝ} (hq : 3 / 2 < q) :
    kappa q ≤ 0 ↔ q ∈ Icc 2 3 := by
  have hnum : 0 < Real.Gamma (q - 3 / 2) := Real.Gamma_pos_of_pos (by linarith)
  constructor
  · intro hk
    rw [kappa_eq_gamma hq] at hk
    have hk' : 4 * √Real.pi / 3 * (Real.Gamma (q - 3 / 2) / Real.Gamma (q - 3)) ≤ 0 := by
      exact EReal.coe_le_coe_iff.mp (by simpa using hk)
    constructor
    · by_contra h2
      have hq2 : q < 2 := lt_of_not_ge h2
      have hden : 0 < Real.Gamma (q - 3) := Gamma_q_sub_three_pos_of_between hq hq2
      have hval : 0 < 4 * √Real.pi / 3 * (Real.Gamma (q - 3 / 2) / Real.Gamma (q - 3)) :=
        mul_pos (by positivity) (div_pos hnum hden)
      linarith
    · by_contra h3
      have hq3 : 3 < q := lt_of_not_ge h3
      have hden : 0 < Real.Gamma (q - 3) := Real.Gamma_pos_of_pos (by linarith)
      have hval : 0 < 4 * √Real.pi / 3 * (Real.Gamma (q - 3 / 2) / Real.Gamma (q - 3)) :=
        mul_pos (by positivity) (div_pos hnum hden)
      linarith
  · rintro ⟨h2, h3⟩
    rcases eq_or_lt_of_le h2 with heq2 | hq2
    · have hq2' : q = 2 := heq2.symm
      subst q
      rw [kappa_eq_gamma (by norm_num)]
      have hzero : Real.Gamma ((2 : ℝ) - 3) = 0 := by
        convert Real.Gamma_neg_nat_eq_zero 1 using 1
        norm_num
      rw [hzero]
      norm_num
    rcases eq_or_lt_of_le h3 with heq3 | hq3
    · subst q
      rw [kappa_eq_gamma (by norm_num)]
      norm_num [Real.Gamma_zero]
    rw [kappa_eq_gamma hq]
    have hden : Real.Gamma (q - 3) < 0 := Gamma_q_sub_three_neg_of_between hq2 hq3
    have hval : 4 * √Real.pi / 3 * (Real.Gamma (q - 3 / 2) / Real.Gamma (q - 3)) ≤ 0 :=
      (mul_neg_of_pos_of_neg (by positivity) (div_neg_of_pos_of_neg hnum hden)).le
    exact EReal.coe_le_coe_iff.mpr hval

/-- The positive nonpositive values of `κ` are exactly the interval `[2,3]`. -/
lemma set_pos_kappa_nonpos : {q : ℝ | 0 < q ∧ kappa q ≤ 0} = Icc 2 3 := by
  ext q
  simp only [Set.mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨hq0, hk⟩
    by_cases hq : 3 / 2 < q
    · exact (kappa_nonpos_iff_of_gt hq).1 hk
    have hle : q ≤ 3 / 2 := le_of_not_gt hq
    rw [kappa_eq_top_of_le hle] at hk
    simp at hk
  · rintro ⟨h2, h3⟩
    have hq : 3 / 2 < q := by linarith
    exact ⟨by linarith, (kappa_nonpos_iff_of_gt hq).2 ⟨h2, h3⟩⟩

end PlanarMapsGrowthFragmentations.K2
