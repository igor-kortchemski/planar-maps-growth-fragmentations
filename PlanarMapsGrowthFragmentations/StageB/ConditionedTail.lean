/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SumIntegralComparisons
public import PlanarMapsGrowthFragmentations.StageB.EnumerationProbability
public import PlanarMapsGrowthFragmentations.Uipt.CountAsymptotics

/-!
# Uniform tails under volume conditioning

The exact-volume Boltzmann masses have polynomial tails. An integral comparison gives the upper
`−3/2` tail and a finite block gives the matching lower bound needed for conditioning.
-/

@[expose] public section

open MeasureTheory Set Filter Asymptotics
open scoped ENNReal BigOperators Real

namespace PlanarMapsGrowthFragmentations
namespace StageB
namespace ConditionedTail

private noncomputable def exactVolume (n p : ℕ) : Set Triangulation :=
  {T | Finite T.Dart ∧ T.perimeter = p ∧ T.innerVertices = n}

noncomputable def volumeTail (n p : ℕ) : Set Triangulation :=
  {T | Finite T.Dart ∧ T.perimeter = p ∧ n ≤ T.innerVertices}

private lemma tail_eq_iUnion (n p : ℕ) :
    volumeTail n p = ⋃ k : {k // k ∈ Set.Ici n}, exactVolume k p := by
  ext T
  simp only [volumeTail, exactVolume, mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨hfin, hp, hn⟩
    exact ⟨⟨T.innerVertices, hn⟩, hfin, hp, rfl⟩
  · rintro ⟨⟨k, hk⟩, hfin, hp, rfl⟩
    exact ⟨hfin, hp, hk⟩

private lemma exactVolume_disjoint {n p : ℕ} :
    Pairwise (Function.onFun Disjoint (fun k : {k // k ∈ Set.Ici n} => exactVolume (k : ℕ) p)) := by
  intro k l hkl
  apply Set.disjoint_left.mpr
  rintro T ⟨-, -, hk⟩ ⟨-, -, hl⟩
  apply hkl
  apply Subtype.ext
  exact hk.symm.trans hl

private lemma volumeTail_measure (n : ℕ) :
    boltzmann 1 (volumeTail n 1) =
      ∑' k : {k // k ∈ Set.Ici n}, ENNReal.ofReal (volumeProbability k 1) := by
  rw [tail_eq_iUnion, measure_iUnion exactVolume_disjoint
    (fun k => measurableSet_finite_perimeter_innerVertices k 1)]
  apply tsum_congr
  intro k
  exact boltzmann_volume_eq k 1 le_rfl

private lemma volumeProbability_nonneg (n p : ℕ) (hp : 1 ≤ p) : 0 ≤ volumeProbability n p := by
  unfold volumeProbability
  exact div_nonneg (mul_nonneg (pow_nonneg (by unfold criticalWeight; positivity) _)
    (Nat.cast_nonneg _)) (K1Weights.Z_pos partitionFunction hp).le

/-- The fixed-perimeter enumeration asymptotic, written for probability masses. -/
theorem monogon_volumeProbability_isEquivalent :
    IsEquivalent atTop (fun n : ℕ => volumeProbability n 1)
      (fun n : ℕ => cycleWeight 1 * (n : ℝ) ^ (-(5 / 2 : ℝ))) := by
  have hne : ∀ᶠ n : ℕ in atTop,
      C 1 * (12 * Real.sqrt 3) ^ n * (n : ℝ) ^ (-(5 / 2 : ℝ)) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hC := K1Weights.C_pos (p := 1) le_rfl
    have hw : 0 < 12 * Real.sqrt 3 := by positivity
    positivity
  have h := (isEquivalent_iff_tendsto_one (l := atTop (α := ℕ)) hne).mp
    (UIPT.count_isEquivalent 1 le_rfl)
  have hne' : ∀ᶠ n : ℕ in atTop, cycleWeight 1 * (n : ℝ) ^ (-(5 / 2 : ℝ)) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hc : 0 < cycleWeight 1 := by
      exact div_pos (K1Weights.C_pos le_rfl) (K1Weights.Z_pos partitionFunction le_rfl)
    positivity
  apply (isEquivalent_iff_tendsto_one (l := atTop (α := ℕ)) hne').mpr
  convert h using 1
  ext n
  simp only [Pi.div_apply]
  by_cases hn : n = 0
  · subst n
    simp [volumeProbability, cycleWeight, criticalWeight]
  · have hnR : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
    have hZ : 0 < Z 1 := K1Weights.Z_pos partitionFunction le_rfl
    have hC : 0 < C 1 := K1Weights.C_pos le_rfl
    have hw : 0 < 12 * Real.sqrt 3 := by positivity
    unfold volumeProbability cycleWeight criticalWeight
    field_simp
    have hpow : (1 / (12 * Real.sqrt 3)) ^ n * (12 * Real.sqrt 3) ^ n = 1 := by
      rw [← mul_pow, one_div, inv_mul_cancel₀ hw.ne', one_pow]
    calc
      (1 / (12 * Real.sqrt 3)) ^ n * ((triangulations n 1).ncard : ℝ) *
          (12 * Real.sqrt 3) ^ n = ((triangulations n 1).ncard : ℝ) *
            ((1 / (12 * Real.sqrt 3)) ^ n * (12 * Real.sqrt 3) ^ n) := by ring
      _ = ((triangulations n 1).ncard : ℝ) := by rw [hpow, mul_one]

private lemma shifted_tail_upper {n : ℕ} (hn : 1 ≤ n) :
    ∑' k : ℕ, ((n + k : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) ≤ 2 * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hnR : (0 : ℝ) < n := by positivity
  have hs : Summable (fun k : ℕ => ((n + k : ℕ) : ℝ) ^ (-(5 / 2 : ℝ))) := by
    have h := (summable_nat_add_iff n).mpr (Real.summable_nat_rpow.mpr
      (show -(5 / 2 : ℝ) < -1 by norm_num))
    simpa only [Nat.add_comm n] using h
  rw [hs.tsum_eq_zero_add]
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-(5 / 2 : ℝ))) (Set.Ici (n : ℝ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (hnR.trans_le hx) hxy (by norm_num)
  have htest := AntitoneOn.tsum_comp_add_le_integral n hanti
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hnR)
    (fun x hx => Real.rpow_nonneg (hnR.trans hx).le _)
  rw [integral_Ioi_rpow_of_lt (by norm_num) hnR] at htest
  have hpow : (n : ℝ) ^ (-(5 / 2 : ℝ)) ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
  calc
    ((n : ℝ) ^ (-(5 / 2 : ℝ)) + ∑' (k : ℕ), ((n + (k + 1) : ℕ) : ℝ) ^ (-(5 / 2 : ℝ))) =
        (n : ℝ) ^ (-(5 / 2 : ℝ)) + ∑' (k : ℕ), ((k + n + 1 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) := by
      apply congrArg (fun z : ℝ => (n : ℝ) ^ (-(5 / 2 : ℝ)) + z)
      apply tsum_congr
      intro k
      congr 2
      omega
    _ ≤
        (n : ℝ) ^ (-(3 / 2 : ℝ)) + (-(n : ℝ) ^ (-(5 / 2 : ℝ) + 1) / (-(5 / 2 : ℝ) + 1)) := by
      apply add_le_add hpow
      convert htest using 3
    _ ≤ 2 * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have he : -(5 / 2 : ℝ) + 1 = -(3 / 2 : ℝ) := by norm_num
      rw [he]
      have hp : 0 < (n : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hnR _
      field_simp
      nlinarith

private def tailEquiv (n : ℕ) : ℕ ≃ {k // k ∈ Set.Ici n} where
  toFun k := ⟨n + k, by simp⟩
  invFun k := k - n
  left_inv k := by
    change n + k - n = k
    simp
  right_inv k := by
    apply Subtype.ext
    change n + ((k : ℕ) - n) = k
    have hk : n ≤ (k : ℕ) := k.property
    omega

private lemma measurableSet_volumeTail (n : ℕ) : MeasurableSet (volumeTail n 1) := by
  rw [tail_eq_iUnion]
  exact MeasurableSet.iUnion fun k => measurableSet_finite_perimeter_innerVertices k 1

/-- Uniform upper `−3/2` bound for the unconditioned volume tail. -/
theorem tail_upper : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    boltzmann 1 (volumeTail n 1) ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  obtain ⟨K, hK, hupper⟩ := volumeProbability_le
  have hf : 0 < cycleWeight 1 := div_pos (K1Weights.C_pos le_rfl)
    (K1Weights.Z_pos partitionFunction le_rfl)
  refine ⟨2 * K * cycleWeight 1, by positivity, fun n hn => ?_⟩
  have hsR : Summable (fun k : ℕ => ((n + k : ℕ) : ℝ) ^ (-(5 / 2 : ℝ))) := by
    have h := (summable_nat_add_iff n).mpr (Real.summable_nat_rpow.mpr
      (show -(5 / 2 : ℝ) < -1 by norm_num))
    simpa only [Nat.add_comm n] using h
  let B : ℕ → ℝ := fun k => K * cycleWeight 1 * ((n + k : ℕ) : ℝ) ^ (-(5 / 2 : ℝ))
  have hsB : Summable B := hsR.mul_left _
  let A : ℕ → ℝ := fun k => volumeProbability (n + k) 1
  have hA (k : ℕ) : A k ≤ B k := hupper (n + k) 1 (by omega) le_rfl
  have hsA : Summable A := hsB.of_nonneg_of_le (fun k => volumeProbability_nonneg _ _ le_rfl) hA
  rw [volumeTail_measure, ← (tailEquiv n).tsum_eq]
  change (∑' k : ℕ, ENNReal.ofReal (volumeProbability (n + k) 1)) ≤ _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => volumeProbability_nonneg _ _ le_rfl) hsA]
  apply ENNReal.ofReal_le_ofReal
  calc
    ∑' k : ℕ, A k ≤ ∑' k : ℕ, B k := hsA.tsum_le_tsum hA hsB
    _ = K * cycleWeight 1 * ∑' k : ℕ, ((n + k : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) := tsum_mul_left
    _ ≤ K * cycleWeight 1 * (2 * (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_left (shifted_tail_upper hn) (by positivity)
    _ = 2 * K * cycleWeight 1 * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by ring

/-- Uniform positive lower `−3/2` bound for the unconditioned volume tail. -/
theorem tail_lower : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    ENNReal.ofReal (c * (n : ℝ) ^ (-(3 / 2 : ℝ))) ≤ boltzmann 1 (volumeTail n 1) := by
  obtain ⟨c, hc, hlower⟩ := volumeProbability_lower
  have hf : 0 < cycleWeight 1 := div_pos (K1Weights.C_pos le_rfl)
    (K1Weights.Z_pos partitionFunction le_rfl)
  refine ⟨c * cycleWeight 1 * (2 : ℝ) ^ (-(5 / 2 : ℝ)), by positivity, fun n hn => ?_⟩
  let q : ℝ := c * cycleWeight 1 * (2 * (n : ℝ)) ^ (-(5 / 2 : ℝ))
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hterm (k : ℕ) (hk : k ∈ Finset.Ico n (2 * n)) : q ≤ volumeProbability k 1 := by
    have hk' := Finset.mem_Ico.mp hk
    have hkR : (k : ℝ) ≤ 2 * n := by exact_mod_cast hk'.2.le
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 1 ≤ k by omega)
    have hp : (2 * (n : ℝ)) ^ (-(5 / 2 : ℝ)) ≤ (k : ℝ) ^ (-(5 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hkpos (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hkR)
        (by norm_num)
    exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans
      (hlower k 1 le_rfl (by simp only [one_pow]; omega))
  rw [volumeTail_measure, tsum_subtype (Set.Ici n)
    (fun k => ENNReal.ofReal (volumeProbability k 1))]
  calc
    ENNReal.ofReal (c * cycleWeight 1 * (2 : ℝ) ^ (-(5 / 2 : ℝ)) *
        (n : ℝ) ^ (-(3 / 2 : ℝ))) = ENNReal.ofReal (n * q) := by
      congr 1
      dsimp [q]
      rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)]
      have hnR : (0 : ℝ) < n := by positivity
      have hnpow : (n : ℝ) ^ (-(5 / 2 : ℝ)) * n = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_add_one hnR.ne']
        norm_num
      rw [← hnpow]
      ring
    _ = ∑ k ∈ Finset.Ico n (2 * n), ENNReal.ofReal q := by
      have hsum : ∑ k ∈ Finset.Ico n (2 * n), q = n * q := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        have hnn : 2 * n - n = n := by omega
        rw [hnn]
      rw [← hsum, ENNReal.ofReal_sum_of_nonneg (fun k _ => hq)]
    _ ≤ ∑ k ∈ Finset.Ico n (2 * n), ENNReal.ofReal (volumeProbability k 1) := by
      apply Finset.sum_le_sum
      intro k hk
      exact ENNReal.ofReal_le_ofReal (hterm k hk)
    _ = ∑ k ∈ Finset.Ico n (2 * n), (Set.Ici n).indicator
        (fun k => ENNReal.ofReal (volumeProbability k 1)) k := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Set.indicator_of_mem (by exact_mod_cast (Finset.mem_Ico.mp hk).1)]
    _ ≤ (∑' k : ℕ, (Set.Ici n).indicator (fun k => ENNReal.ofReal (volumeProbability k 1)) k) :=
      ENNReal.sum_le_tsum _

/-- Lemma I, in the dyadic threshold form used below. -/
theorem conditioned_tail_bound : ∃ C : ℝ, 0 < C ∧ ∀ n A : ℕ, 1 ≤ n → 1 ≤ A →
    ProbabilityTheory.cond (boltzmann 1) (volumeTail n 1) (volumeTail (A * n) 1) ≤
      ENNReal.ofReal (C * (A : ℝ) ^ (-(3 / 2 : ℝ))) := by
  obtain ⟨U, hU, hu⟩ := tail_upper
  obtain ⟨L, hL, hl⟩ := tail_lower
  refine ⟨U / L, div_pos hU hL, fun n A hn hA => ?_⟩
  have hinter : volumeTail n 1 ∩ volumeTail (A * n) 1 = volumeTail (A * n) 1 := by
    apply Set.inter_eq_right.mpr
    rintro T ⟨hfin, hp, hk⟩
    exact ⟨hfin, hp, (show n ≤ A * n by nlinarith).trans hk⟩
  change ProbabilityTheory.cond (boltzmann 1) (volumeTail n 1) (volumeTail (A * n) 1) ≤ _
  rw [ProbabilityTheory.cond_apply (measurableSet_volumeTail n) (boltzmann 1)
    (volumeTail (A * n) 1), hinter]
  have hden : 0 < L * (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
    mul_pos hL (Real.rpow_pos_of_pos (by positivity) _)
  have hnum : 0 ≤ U * ((A * n : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by positivity
  have hmul : (boltzmann 1 (volumeTail n 1))⁻¹ * boltzmann 1 (volumeTail (A * n) 1) ≤
      ENNReal.ofReal (U * ((A * n : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) /
        (L * (n : ℝ) ^ (-(3 / 2 : ℝ)))) := by
    calc
      _ ≤ (ENNReal.ofReal (L * (n : ℝ) ^ (-(3 / 2 : ℝ))))⁻¹ *
          ENNReal.ofReal (U * ((A * n : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul (ENNReal.inv_le_inv.mpr (hl n hn)) (hu (A * n) (by nlinarith))
          (by positivity) (by positivity)
      _ = ENNReal.ofReal (U * ((A * n : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) /
          (L * (n : ℝ) ^ (-(3 / 2 : ℝ)))) := by
        calc
          (ENNReal.ofReal (L * (n : ℝ) ^ (-(3 / 2 : ℝ))))⁻¹ *
              ENNReal.ofReal (U * ((A * n : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) =
              ENNReal.ofReal (U * ((A * n : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) *
                (ENNReal.ofReal (L * (n : ℝ) ^ (-(3 / 2 : ℝ))))⁻¹ := mul_comm _ _
          _ = ENNReal.ofReal (U * ((A * n : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) /
              ENNReal.ofReal (L * (n : ℝ) ^ (-(3 / 2 : ℝ))) := (div_eq_mul_inv
            (ENNReal.ofReal (U * ((A * n : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))))
            (ENNReal.ofReal (L * (n : ℝ) ^ (-(3 / 2 : ℝ))))).symm
          _ = ENNReal.ofReal (U * ((A * n : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) /
              (L * (n : ℝ) ^ (-(3 / 2 : ℝ)))) := (ENNReal.ofReal_div_of_pos hden).symm
  apply hmul.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  have hnR : (0 : ℝ) < n := by positivity
  have hnp : (n : ℝ) ^ (-(3 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hnR _).ne'
  have hAn : ((A * n : ℕ) : ℝ) = (A : ℝ) * (n : ℝ) := Nat.cast_mul A n
  rw [hAn]
  rw [Real.mul_rpow (Nat.cast_nonneg A) (Nat.cast_nonneg n)]
  field_simp

end ConditionedTail
end StageB
end PlanarMapsGrowthFragmentations
