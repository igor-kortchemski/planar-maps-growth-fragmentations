/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.Lemma25PairProcess

/-!
# Probability of a large hole in an unconditioned monogon

The first moment and the bound on ordered pairs give the inverse-cube lower bound
for the probability of a nonempty stopping line.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

/-- The expected ordered-pair count is bounded by a constant times the expected frozen count. -/
theorem lintegral_frozenHolePairs_le_mean :
    ∃ D : ℝ, 0 < D ∧ ∀ p m : ℕ, 1 ≤ p → p ≤ m →
      (∫⁻ T, ENNReal.ofReal ((frozenHoleCount m T : ℝ) ^ 2 - frozenHoleCount m T) ∂boltzmann p) ≤
        ENNReal.ofReal (D * (cycleWeight p / cycleWeight m)) := by
  obtain ⟨C, hC, hpair⟩ := lintegral_frozenHolePairs_le
  let a := √6 / (18 * √Real.pi)
  let D := C / a
  have ha : 0 < a := by dsimp [a]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, fun p m hp hpm => ?_⟩
  let μ := boltzmann p
  let J (T : Triangulation) : ℝ := frozenHoleCount m T
  let F (T : Triangulation) : ℝ≥0∞ := ENNReal.ofReal (J T ^ 2 - J T)
  let M := cycleWeight p / cycleWeight m
  have hf := MartingaleNode.cycleWeight_pos (hp.trans hpm)
  have hfp := MartingaleNode.cycleWeight_pos hp
  have hflo : a * (m : ℝ) ^ 3 ≤ cycleWeight m :=
    (K1Weights.cycleWeight_comparison partitionFunction (hp.trans hpm)).1
  have hJi := (integrable_and_integral_frozenHoleCount hp hpm).1
  have hJae : AEMeasurable J μ := hJi.aestronglyMeasurable.aemeasurable
  have hF : AEMeasurable F μ := (hJae.pow_const 2 |>.sub hJae).ennreal_ofReal
  have hh := hpair p m hp hpm
  change (∫⁻ T, ENNReal.ofReal (cycleWeight m ^ 2 * (J T ^ 2 - J T)) ∂μ) ≤ _ at hh
  simp only [ENNReal.ofReal_mul (sq_nonneg (cycleWeight m))] at hh
  change (∫⁻ T, ENNReal.ofReal (cycleWeight m ^ 2) * F T ∂μ) ≤ _ at hh
  rw [lintegral_const_mul'' _ hF] at hh
  have hnice : C * (m : ℝ) ^ 3 * cycleWeight p ≤ cycleWeight m ^ 2 * (D * M) := by
    calc
      _ ≤ D * cycleWeight m * cycleWeight p := by
        have h := mul_le_mul_of_nonneg_left hflo hD.le
        rw [show D * (a * (m : ℝ) ^ 3) = C * (m : ℝ) ^ 3 by dsimp [D]; field_simp] at h
        exact mul_le_mul_of_nonneg_right h hfp.le
      _ = _ := by dsimp [M]; field_simp
  have hh' := hh.trans (ENNReal.ofReal_le_ofReal hnice)
  rw [ENNReal.ofReal_mul (sq_nonneg (cycleWeight m))] at hh'
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (pow_pos hf _)).ne'
    ENNReal.ofReal_ne_top).mp hh'

/-- The second moment at the stopping line is at most a constant times its first moment. -/
theorem lintegral_frozenHoleCount_sq_le_mean :
    ∃ B : ℝ, 0 < B ∧ ∀ p m : ℕ, 1 ≤ p → p ≤ m →
      (∫⁻ T, ENNReal.ofReal ((frozenHoleCount m T : ℝ) ^ 2) ∂boltzmann p) ≤
        ENNReal.ofReal (B * (cycleWeight p / cycleWeight m)) := by
  obtain ⟨D, hD, hbound⟩ := lintegral_frozenHolePairs_le_mean
  refine ⟨D + 1, by positivity, fun p m hp hpm => ?_⟩
  let μ := boltzmann p
  let J (T : Triangulation) : ℝ := frozenHoleCount m T
  let F (T : Triangulation) : ℝ≥0∞ := ENNReal.ofReal (J T ^ 2 - J T)
  let M := cycleWeight p / cycleWeight m
  have hM : 0 ≤ M :=
    div_nonneg (MartingaleNode.cycleWeight_pos hp).le
      (MartingaleNode.cycleWeight_pos (hp.trans hpm)).le
  obtain ⟨hJi, hJint⟩ := integrable_and_integral_frozenHoleCount hp hpm
  have hnon (T : Triangulation) : 0 ≤ J T := Nat.cast_nonneg _
  have hJ : (∫⁻ T, ENNReal.ofReal (J T) ∂μ) = ENNReal.ofReal M := by
    rw [← ofReal_integral_eq_lintegral_ofReal hJi (ae_of_all _ hnon), hJint]
  have hsplit (T : Triangulation) : ENNReal.ofReal (J T ^ 2) = F T + ENNReal.ofReal (J T) := by
    have hF : 0 ≤ J T ^ 2 - J T := by
      by_cases h : frozenHoleCount m T = 0
      · simp [J, h]
      · have hJ1 : 1 ≤ J T := by
          change 1 ≤ (frozenHoleCount m T : ℝ)
          exact_mod_cast (show 1 ≤ frozenHoleCount m T from Nat.pos_of_ne_zero h)
        nlinarith [mul_nonneg (hnon T) (sub_nonneg.mpr hJ1)]
    rw [← ENNReal.ofReal_add hF (hnon T)]
    congr 1
    ring
  change (∫⁻ T, ENNReal.ofReal (J T ^ 2) ∂μ) ≤ ENNReal.ofReal ((D + 1) * M)
  simp_rw [hsplit]
  rw [lintegral_add_right' F (hJi.aestronglyMeasurable.aemeasurable.ennreal_ofReal), hJ]
  have h := add_le_add_left (hbound p m hp hpm) (ENNReal.ofReal M)
  refine h.trans_eq ?_
  rw [← ENNReal.ofReal_add (mul_nonneg hD.le hM) hM]
  congr 1
  ring

/-- The probability that the perimeter-`m` stopping line contains a hole, under the
unconditioned monogon law, is bounded below by a positive constant times `m⁻³`. -/
theorem boltzmann_frozenHoleCount_pos_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m →
      ENNReal.ofReal (c / (m : ℝ) ^ 3) ≤
        boltzmann 1 {T | 0 < frozenHoleCount m T} := by
  obtain ⟨D, hD, hpair⟩ := lintegral_frozenHolePairs_le_mean
  let b := √6 / √Real.pi
  let L := 2 * D + 1
  have hb : 0 < b := by dsimp [b]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hf1 := MartingaleNode.cycleWeight_pos (m := 1) le_rfl
  refine ⟨cycleWeight 1 / (2 * L * b), by positivity, fun m hm => ?_⟩
  let μ := boltzmann 1
  let := boltzmannProbability 1 le_rfl
  let J (T : Triangulation) : ℝ := frozenHoleCount m T
  let S : Set Triangulation := {T | 0 < frozenHoleCount m T}
  let F (T : Triangulation) : ℝ≥0∞ := ENNReal.ofReal (J T ^ 2 - J T)
  let M := cycleWeight 1 / cycleWeight m
  have hf := MartingaleNode.cycleWeight_pos hm
  have hfhi : cycleWeight m ≤ b * (m : ℝ) ^ 3 :=
    (K1Weights.cycleWeight_comparison partitionFunction hm).2
  obtain ⟨hJi, hJint⟩ := integrable_and_integral_frozenHoleCount le_rfl hm
  have hJae : AEMeasurable J μ := hJi.aestronglyMeasurable.aemeasurable
  have hF : AEMeasurable F μ := (hJae.pow_const 2 |>.sub hJae).ennreal_ofReal
  have hJ : (∫⁻ T, ENNReal.ofReal (J T) ∂μ) = ENNReal.ofReal M := by
    rw [← ofReal_integral_eq_lintegral_ofReal hJi (ae_of_all _ fun _ => Nat.cast_nonneg _), hJint]
  have hfactorial : ∫⁻ T, F T ∂μ ≤ ENNReal.ofReal (D * M) :=
    hpair 1 m le_rfl hm
  have hpoint (T : Triangulation) : ENNReal.ofReal (J T) ≤
      S.indicator (fun _ => ENNReal.ofReal L) T + ENNReal.ofReal ((2 * D)⁻¹) * F T := by
    have hj : 0 ≤ J T := Nat.cast_nonneg _
    by_cases hT : T ∈ S
    · rw [indicator_of_mem hT]
      by_cases hsmall : J T ≤ L
      · exact (ENNReal.ofReal_le_ofReal hsmall).trans le_self_add
      · have hbnd : J T ≤ (2 * D)⁻¹ * (J T ^ 2 - J T) := by
          rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
          have hh : 0 ≤ J T - (2 * D + 1) := by dsimp [L] at hsmall; linarith
          nlinarith [mul_nonneg hj hh]
        exact (ENNReal.ofReal_le_ofReal hbnd).trans (by
          rw [ENNReal.ofReal_mul (by positivity)]
          exact le_add_self)
    · have hzero : frozenHoleCount m T = 0 := Nat.eq_zero_of_not_pos hT
      simp [J, hzero]
  have hineq : ENNReal.ofReal M ≤ ENNReal.ofReal L * μ S + ENNReal.ofReal (M / 2) := by
    calc
      _ = ∫⁻ T, ENNReal.ofReal (J T) ∂μ := hJ.symm
      _ ≤ ∫⁻ T, S.indicator (fun _ => ENNReal.ofReal L) T +
          ENNReal.ofReal ((2 * D)⁻¹) * F T ∂μ := lintegral_mono hpoint
      _ ≤ _ := by
        rw [lintegral_add_right' _ (AEMeasurable.const_mul hF (ENNReal.ofReal ((2 * D)⁻¹))),
          lintegral_const_mul'' _ hF]
        apply add_le_add (lintegral_indicator_const_le _ _)
        refine (mul_le_mul_right hfactorial _).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
  have hM : 0 < M := by dsimp [M]; positivity
  have hprob : M / 2 ≤ L * (μ S).toReal := by
    have hreal := ENNReal.toReal_mono (by finiteness) hineq
    rw [ENNReal.toReal_ofReal hM.le, ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hL.le,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ M / 2)] at hreal
    linarith
  have hlower : cycleWeight 1 / (2 * L * b) / (m : ℝ) ^ 3 ≤ (μ S).toReal := by
    calc
      _ = (cycleWeight 1 / (b * (m : ℝ) ^ 3)) / (2 * L) := by simp only [div_div]; ring_nf
      _ ≤ M / (2 * L) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact div_le_div_of_nonneg_left hf1.le hf hfhi
      _ ≤ _ := by
        rw [div_le_iff₀ (by positivity)]
        linarith
  exact (ENNReal.ofReal_le_ofReal hlower).trans ENNReal.ofReal_toReal_le

end Lemma25Node
end PlanarMapsGrowthFragmentations
