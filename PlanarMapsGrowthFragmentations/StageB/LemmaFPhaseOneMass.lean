/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import PlanarMapsGrowthFragmentations.StageB.LemmaFPhaseOneControl

/-!
# Uniform mass of the controlled phase-one event
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

/-- At the horizon the target has been reached, and both depth and all perimeter
positions obey their cutoffs. The length condition makes the event useful for
transferring stopped prefixes as cylinders. -/
noncomputable def phaseOneGood (B N J : ℕ) (M : ℝ) (s : IntervalState) :
    Set (List OrientedJump) :=
  {t | t.length = N ∧ B ≤ (phaseOneRule.stop B s [false] t).2.length ∧
    phaseOneRule.cost B idealLayerReward s [false] t < J ∧
    BackgroundControlled (fun e => (jumpIncrement e : ℝ)) (fun _ => False) M 0 t}

private theorem idealTraceLaw_markov (N : ℕ) (F : List OrientedJump → ℝ)
    {b : ℝ} (hb : 0 < b)
    (h : ∫⁻ t, ENNReal.ofReal (F t) ∂(idealTraceLaw N).toMeasure ≤ ENNReal.ofReal (b / 8)) :
    (idealTraceLaw N).toMeasure {t | b ≤ F t} ≤ (1 / 8 : ℝ≥0∞) := by
  let μ := (idealTraceLaw N).toMeasure
  have he : {t | b ≤ F t} = {t | ENNReal.ofReal b ≤ ENNReal.ofReal (F t)} := by
    ext t
    exact ⟨ENNReal.ofReal_le_ofReal, fun h => by
      have hF := ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr hb).trans_le h)
      exact (ENNReal.ofReal_le_ofReal_iff hF.le).mp h⟩
  have h8 : ENNReal.ofReal (b / 8) / ENNReal.ofReal b = (1 / 8 : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_div_of_pos hb]
    have heq : b / 8 / b = 1 / 8 := by field_simp
    rw [heq, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 8)]
    norm_num
  rw [he]
  refine (meas_ge_le_lintegral_div (μ := μ) Measurable.of_discrete.aemeasurable
    (by simpa) ENNReal.ofReal_ne_top).trans ?_
  have hh : (∫⁻ t, ENNReal.ofReal (F t) ∂μ) / ENNReal.ofReal b ≤
      ENNReal.ofReal (b / 8) / ENNReal.ofReal b := by gcongr
  exact hh.trans_eq h8

private theorem idealTraceLaw_displacement_compl (N : ℕ) (M : ℝ)
    (h : idealExit (fun e => (jumpIncrement e : ℝ)) M N 0 ≤ 1 / 8) :
    (idealTraceLaw N).toMeasure
      {t | ¬ BackgroundControlled (fun e => (jumpIncrement e : ℝ)) (fun _ => False) M 0 t}
        ≤ (1 / 8 : ℝ≥0∞) := by
  let X := fun e => (jumpIncrement e : ℝ)
  let S := {t | BackgroundControlled X (fun _ => False) M 0 t}
  have hz : jumpMean (jumpIndicator (fun _ => False)) = 0 := by
    simp [jumpMean, jumpIndicator]
  have hh := idealRestrictedStay_lower X (fun _ => False) M N 0
  rw [hz, sub_zero, one_pow] at hh
  have hlo : (7 / 8 : ℝ) ≤ idealRestrictedStay X (fun _ => False) M N 0 := by linarith
  have hS : (7 / 8 : ℝ≥0∞) ≤ (idealTraceLaw N).toMeasure S := by
    rw [idealTraceLaw_background]
    convert ENNReal.ofReal_le_ofReal hlo using 1
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 8)]
    norm_num
  change (idealTraceLaw N).toMeasure Sᶜ ≤ _
  rw [prob_compl_eq_one_sub MeasurableSet.of_discrete]
  refine (tsub_le_tsub_left hS _).trans_eq ?_
  have h₇ : ENNReal.ofReal (7 / 8 : ℝ) = 7 / 8 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 8)]
    norm_num
  have h₁ : ENNReal.ofReal (1 / 8 : ℝ) = 1 / 8 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 8)]
    norm_num
  rw [← h₇, ← h₁, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
  norm_num

/-- The three estimates combine into a positive probability of a controlled hit. -/
theorem phaseOne_good_probability (B N J : ℕ) (hN : 0 < N) (hJ : 0 < J)
    (M : ℝ) (s : IntervalState)
    (hpeel : ∫⁻ t, ENNReal.ofReal (phaseOneRule.cost B (fun _ _ _ => 1) s [false] t)
      ∂(idealTraceLaw N).toMeasure ≤ ENNReal.ofReal ((N : ℝ) / 8))
    (hlayer : ∫⁻ t, ENNReal.ofReal (phaseOneRule.cost B idealLayerReward s [false] t)
      ∂(idealTraceLaw N).toMeasure ≤ ENNReal.ofReal ((J : ℝ) / 8))
    (hdispl : idealExit (fun e => (jumpIncrement e : ℝ)) M N 0 ≤ 1 / 8) :
    (1 / 2 : ℝ≥0∞) ≤ (idealTraceLaw N).toMeasure (phaseOneGood B N J M s) := by
  let μ := (idealTraceLaw N).toMeasure
  let W := {t : List OrientedJump | t.length ≠ N}
  let A := {t | (N : ℝ) ≤ phaseOneRule.cost B (fun _ _ _ => 1) s [false] t}
  let D := {t | (J : ℝ) ≤ phaseOneRule.cost B idealLayerReward s [false] t}
  let C := {t | ¬ BackgroundControlled (fun e => (jumpIncrement e : ℝ)) (fun _ => False) M 0 t}
  let G := phaseOneGood B N J M s
  have hw : μ W = 0 := idealTraceLaw_wrong_length N
  have ha : μ A ≤ 1 / 8 := idealTraceLaw_markov N _ (by exact_mod_cast hN) hpeel
  have hd : μ D ≤ 1 / 8 := idealTraceLaw_markov N _ (by exact_mod_cast hJ) hlayer
  have hc : μ C ≤ 1 / 8 := idealTraceLaw_displacement_compl N M hdispl
  have hsubset : Gᶜ ⊆ W ∪ A ∪ D ∪ C := by
    intro t ht
    by_contra hbad
    have hh : t.length = N ∧
        phaseOneRule.cost B (fun _ _ _ => 1) s [false] t < N ∧
        phaseOneRule.cost B idealLayerReward s [false] t < J ∧
        BackgroundControlled (fun e => (jumpIncrement e : ℝ)) (fun _ => False) M 0 t := by
      simpa only [W, A, D, C, mem_union, mem_ofPred_eq, not_or, not_ne_iff, not_le, not_not,
        and_assoc] using hbad
    apply ht
    refine ⟨hh.1, ?_, hh.2.2.1, hh.2.2.2⟩
    by_contra hmiss
    have hused := phaseOneRule.usedTrace_eq_of_miss B s [false] t (Nat.lt_of_not_ge hmiss)
    have hpeels := hh.2.1
    rw [phaseOneRule.peel_cost, hused, hh.1] at hpeels
    exact (lt_irrefl _ hpeels)
  have hbad : μ Gᶜ ≤ (1 / 8 : ℝ≥0∞) + 1 / 8 + 1 / 8 := by
    refine (measure_mono hsubset).trans ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans
        (add_le_add ((measure_union_le _ _).trans (add_le_add hw.le ha)) hd)) hc |>.trans ?_))
    rw [zero_add]
  have hsum : μ G + μ Gᶜ = 1 := prob_add_prob_compl MeasurableSet.of_discrete
  have hcalc := hsum.symm.le.trans (add_le_add le_rfl hbad)
  have hq : (1 / 8 : ℝ≥0∞) = ↑(1 / 8 : NNReal) := by
    rw [ENNReal.coe_div (by norm_num : (8 : NNReal) ≠ 0)]
    simp
  have hc' : (1 / 8 : ℝ≥0∞) + 1 / 8 + 1 / 8 =
      ↑((1 / 8 : NNReal) + 1 / 8 + 1 / 8) := by
    rw [hq, ENNReal.coe_add, ENNReal.coe_add]
  have hhalf : (1 / 2 : ℝ≥0∞) = ↑(1 / 2 : NNReal) := by
    rw [ENNReal.coe_div (by norm_num : (2 : NNReal) ≠ 0)]
    simp
  have hlo : (1 / 2 : ℝ≥0∞) + ((1 / 8 : ℝ≥0∞) + 1 / 8 + 1 / 8) ≤ 1 := by
    rw [hc', hhalf, ← ENNReal.coe_add, ← ENNReal.coe_one, ENNReal.coe_le_coe]
    have h : (0 : NNReal) < 8 := by norm_num
    calc
      _ = 7 / 8 := by norm_num
      _ ≤ _ := (div_le_iff₀ h).mpr (by norm_num)
  have hfinite : (1 / 8 : ℝ≥0∞) + 1 / 8 + 1 / 8 ≠ ∞ := by
    rw [hc']
    exact ENNReal.coe_ne_top
  exact (ENNReal.add_le_add_iff_right hfinite).mp (hlo.trans hcalc)

/-- Uniform cubic peel, linear depth, and quadratic displacement cutoffs for the
phase-one target of sixteen squared scales. -/
theorem phaseOne_scaled_probability :
    ∃ K J A : ℕ, 0 < K ∧ 0 < J ∧ 0 < A ∧ ∀ {s : ℕ}, 1 ≤ s →
      ∀ start : IntervalState,
        (1 / 2 : ℝ≥0∞) ≤
          (idealTraceLaw (K * s ^ 3)).toMeasure
            (phaseOneGood (16 * s ^ 2) (K * s ^ 3) (J * s) (A * (s : ℝ) ^ 2) start) := by
  obtain ⟨C, hC, hcost⟩ := idealGrowth_adapted_moments
  obtain ⟨c, E, hc, hE, hwalk⟩ := idealExit_perimeter_bound
  let K := ⌈512 * C⌉₊
  let J := ⌈32 * C⌉₊
  let A := ⌈max ((K : ℝ) / c) (8 * E * K)⌉₊ + 1
  have hK : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hJ : 0 < J := Nat.ceil_pos.mpr (by positivity)
  have hAp : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by dsimp [A]; omega)
  have hA₁ : (1 : ℝ) ≤ A := by exact_mod_cast (show 1 ≤ A by dsimp [A]; omega)
  refine ⟨K, J, A, hK, hJ, by exact_mod_cast hAp, fun {s} hs start => ?_⟩
  let B := 16 * s ^ 2
  let N := K * s ^ 3
  let D := J * s
  let M := A * s ^ 2
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hs₂ : 1 ≤ s ^ 2 := Nat.one_le_pow _ _ hs
  have hB : 2 ≤ B := by dsimp [B]; omega
  have hm : 1 ≤ M := Nat.mul_pos (by exact_mod_cast hAp) hs₂
  have hn : 0 < N := Nat.mul_pos hK (by positivity)
  have hd : 0 < D := Nat.mul_pos hJ (by omega)
  have hsqrt : Real.sqrt (16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hroot : Real.sqrt (B : ℝ) = 4 * (s : ℝ) := by
    dsimp [B]
    rw [Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul (by positivity), Real.sqrt_sq hs'.le]
    rw [Nat.cast_ofNat, hsqrt]
  have hmoment := hcost B hB phaseOneRule N start
  have h₁ : C * (B : ℝ) * Real.sqrt B ≤ (N : ℝ) / 8 := by
    have hh : 512 * C ≤ (K : ℝ) := Nat.le_ceil _
    rw [hroot]
    push_cast [B, N]
    exact (le_div_iff₀ (by norm_num)).mpr (by
      convert mul_le_mul_of_nonneg_right hh (show 0 ≤ (s : ℝ) ^ 3 by positivity) using 1
      ring)
  have h₂ : C * Real.sqrt B ≤ (D : ℝ) / 8 := by
    have hh : 32 * C ≤ (J : ℝ) := Nat.le_ceil _
    rw [hroot]
    push_cast [D]
    exact (le_div_iff₀ (by norm_num)).mpr (by
      convert mul_le_mul_of_nonneg_right hh hs'.le using 1
      ring)
  have hpow : (M : ℝ) ^ (3 / 2 : ℝ) = (A : ℝ) ^ (3 / 2 : ℝ) * (s : ℝ) ^ 3 := by
    dsimp [M]
    rw [Nat.cast_mul, Nat.cast_pow, Real.mul_rpow hAp.le (by positivity),
      ← Real.rpow_natCast (s : ℝ) 2, ← Real.rpow_mul hs'.le,
      show (↑(2 : ℕ) : ℝ) * (3 / 2 : ℝ) = 3 by norm_num, Real.rpow_ofNat]
  have hAmax : max ((K : ℝ) / c) (8 * E * K) ≤ (A : ℝ) :=
    (Nat.le_ceil _).trans (by push_cast [A]; linarith)
  have hAA : (A : ℝ) ≤ (A : ℝ) ^ (3 / 2 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hA₁ (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have hscale : (N : ℝ) ≤ c * (M : ℝ) ^ (3 / 2 : ℝ) := by
    have hk : (K : ℝ) ≤ c * (A : ℝ) ^ (3 / 2 : ℝ) := by
      have hh := (div_le_iff₀ hc).mp ((le_max_left _ _).trans (hAmax.trans hAA))
      simpa only [mul_comm] using hh
    rw [hpow, ← mul_assoc]
    push_cast [N]
    exact mul_le_mul_of_nonneg_right hk (by positivity)
  have hfinal : E * (N : ℝ) * (M : ℝ) ^ (-(3 / 2) : ℝ) ≤ 1 / 8 := by
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [hpow]
    have hh := (le_max_right _ _).trans (hAmax.trans hAA)
    push_cast [N]
    convert mul_le_mul_of_nonneg_right hh (show 0 ≤ (s : ℝ) ^ 3 / 8 by positivity) using 1
      <;> ring
  have he := (hwalk hm hscale).trans hfinal
  have hctrl := phaseOne_good_probability B N D hn hd (M : ℝ) start
    (hmoment.1.trans (ENNReal.ofReal_le_ofReal h₁))
    (hmoment.2.trans (ENNReal.ofReal_le_ofReal h₂)) he
  simpa only [B, N, D, M, Nat.cast_mul, Nat.cast_pow] using hctrl

end LemmaF
end PlanarMapsGrowthFragmentations
