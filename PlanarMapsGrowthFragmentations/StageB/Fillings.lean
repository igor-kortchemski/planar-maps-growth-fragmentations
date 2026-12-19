/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.EnumerationProbability
public import PlanarMapsGrowthFragmentations.Layers.HeightTailPeeling

/-!
# Large bounded-height fillings

This file proves the positive-probability filling estimate B2. The volume lower bound is obtained
by summing exact-volume masses over a fixed dyadic interval, and the height estimate is subtracted.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators Real

namespace PlanarMapsGrowthFragmentations
namespace StageB
namespace Fillings

private noncomputable def exactVolume (n p : ℕ) : Set Triangulation :=
  {T | Finite T.Dart ∧ T.perimeter = p ∧ T.innerVertices = n}

private noncomputable def volumeInterval (a b p : ℕ) : Set Triangulation :=
  {T | Finite T.Dart ∧ T.perimeter = p ∧ a ≤ T.innerVertices ∧ T.innerVertices ≤ b}

private noncomputable def boundedHeight (p : ℕ) (a : ℕ) (h : ℝ) : Set Triangulation :=
  {T | Finite T.Dart ∧ T.perimeter = p ∧ a ≤ T.innerVertices ∧
    ((⨆ x, T.height x : ℕ) : ℝ) ≤ h}

private lemma volumeProbability_nonneg (n p : ℕ) (hp : 1 ≤ p) : 0 ≤ volumeProbability n p := by
  unfold volumeProbability
  exact div_nonneg (mul_nonneg (pow_nonneg (by unfold criticalWeight; positivity) _)
    (Nat.cast_nonneg _)) (K1Weights.Z_pos partitionFunction hp).le

private lemma volumeInterval_eq_biUnion (a b p : ℕ) :
    volumeInterval a b p = ⋃ n ∈ Finset.Icc a b, exactVolume n p := by
  ext T
  simp only [volumeInterval, exactVolume, mem_ofPred_eq, mem_iUnion, Finset.mem_Icc]
  constructor
  · rintro ⟨hfin, hp, ha, hb⟩
    exact ⟨T.innerVertices, ⟨ha, hb⟩, hfin, hp, rfl⟩
  · rintro ⟨n, ⟨ha, hb⟩, hfin, hp, hn⟩
    exact ⟨hfin, hp, hn ▸ ha, hn ▸ hb⟩

private lemma exactVolume_pairwiseDisjoint (p : ℕ) :
    PairwiseDisjoint (Set.univ : Set ℕ) (fun n => exactVolume n p) := by
  intro m _ n _ hmn
  apply Set.disjoint_left.mpr
  rintro T ⟨-, -, hm⟩ ⟨-, -, hn⟩
  exact hmn (hm.symm.trans hn)

private lemma measure_volumeInterval (a b p : ℕ) (hp : 1 ≤ p) :
    boltzmann p (volumeInterval a b p) =
      ∑ n ∈ Finset.Icc a b, ENNReal.ofReal (volumeProbability n p) := by
  rw [volumeInterval_eq_biUnion]
  rw [measure_biUnion_finset (fun m _ n _ hmn =>
      exactVolume_pairwiseDisjoint p (Set.mem_univ m) (Set.mem_univ n) hmn)
    (fun n _ => measurableSet_finite_perimeter_innerVertices n p)]
  apply Finset.sum_congr rfl
  intro n _
  exact boltzmann_volume_eq n p hp

private lemma measure_volumeInterval_lower {c a₀ : ℝ} (hc : 0 < c) (ha₀ : 0 < a₀)
    (hcycle : ∀ p : ℕ, 1 ≤ p → a₀ * (p : ℝ) ^ 3 ≤ cycleWeight p)
    (hlower : ∀ n p : ℕ, 1 ≤ p → p ^ 2 ≤ n →
      c * cycleWeight p * (n : ℝ) ^ (-(5 / 2 : ℝ)) ≤ volumeProbability n p) :
    ∀ s k : ℕ, 1 ≤ s → s ^ 2 ≤ k → k ≤ 3 * s ^ 2 →
      ENNReal.ofReal (c * (a₀ * (k : ℝ) ^ 3) * (20 * (s : ℝ) ^ 4) ^ (-(5 / 2 : ℝ)) *
        (s : ℝ) ^ 4) ≤ boltzmann k (volumeInterval (10 * s ^ 4) (20 * s ^ 4) k) := by
  intro s k hs hsk hks
  have hk : 1 ≤ k := by nlinarith
  have hsR : (0 : ℝ) < s := by positivity
  have hnlow (n : ℕ) (hn : n ∈ Finset.Icc (10 * s ^ 4) (20 * s ^ 4)) :
      k ^ 2 ≤ n := by
    have hn' := (Finset.mem_Icc.mp hn).1
    have hk4 : k ^ 2 ≤ 9 * s ^ 4 := by nlinarith [sq_nonneg (k : ℕ), sq_nonneg (s : ℕ)]
    omega
  have hterm (n : ℕ) (hn : n ∈ Finset.Icc (10 * s ^ 4) (20 * s ^ 4)) :
      c * (a₀ * (k : ℝ) ^ 3) * (20 * (s : ℝ) ^ 4) ^ (-(5 / 2 : ℝ)) ≤
        volumeProbability n k := by
    have hnle : (n : ℝ) ≤ 20 * (s : ℝ) ^ 4 := by
      exact_mod_cast (Finset.mem_Icc.mp hn).2
    have hnpos : (0 : ℝ) < n := by
      have h := hnlow n hn
      exact_mod_cast lt_of_lt_of_le (pow_pos hk 2) h
    have hpow : (20 * (s : ℝ) ^ 4) ^ (-(5 / 2 : ℝ)) ≤ (n : ℝ) ^ (-(5 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hnpos hnle (by norm_num)
    calc
      _ ≤ c * (a₀ * (k : ℝ) ^ 3) * (n : ℝ) ^ (-(5 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ c * cycleWeight k * (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
        apply mul_le_mul_of_nonneg_left _ hc.le
        exact hcycle k hk
      _ ≤ _ := hlower n k hk (hnlow n hn)
  rw [measure_volumeInterval _ _ _ hk]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => volumeProbability_nonneg n k hk)]
  apply ENNReal.ofReal_le_ofReal
  have hsum := Finset.sum_le_sum hterm
  have hcard : (s : ℝ) ^ 4 ≤ (Finset.Icc (10 * s ^ 4) (20 * s ^ 4)).card := by
    rw [Nat.card_Icc]
    exact_mod_cast (show s ^ 4 ≤ 20 * s ^ 4 + 1 - 10 * s ^ 4 by
      have : 0 < s ^ 4 := pow_pos hs 4
      omega)
  calc
    c * (a₀ * (k : ℝ) ^ 3) * (20 * (s : ℝ) ^ 4) ^ (-(5 / 2 : ℝ)) * (s : ℝ) ^ 4
      ≤ (Finset.Icc (10 * s ^ 4) (20 * s ^ 4)).card *
          (c * (a₀ * (k : ℝ) ^ 3) * (20 * (s : ℝ) ^ 4) ^ (-(5 / 2 : ℝ))) := by
        calc
          _ = (s : ℝ) ^ 4 * (c * (a₀ * (k : ℝ) ^ 3) *
              (20 * (s : ℝ) ^ 4) ^ (-(5 / 2 : ℝ))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ∑ n ∈ Finset.Icc (10 * s ^ 4) (20 * s ^ 4),
          c * (a₀ * (k : ℝ) ^ 3) * (20 * (s : ℝ) ^ 4) ^ (-(5 / 2 : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ Finset.Icc (10 * s ^ 4) (20 * s ^ 4), volumeProbability n k := hsum

private lemma scale_volume_constant {q : ℝ} (hq : 0 < q) :
    ∀ s k : ℕ, 1 ≤ s → s ^ 2 ≤ k →
      q * (20 : ℝ) ^ (-(5 / 2 : ℝ)) ≤
        q * (k : ℝ) ^ 3 * (20 * (s : ℝ) ^ 4) ^ (-(5 / 2 : ℝ)) * (s : ℝ) ^ 4 := by
  intro s k hs hsk
  have hsR : (0 : ℝ) < s := by positivity
  have hkR : (s : ℝ) ^ 2 ≤ k := by exact_mod_cast hsk
  have hkcube : (s : ℝ) ^ 6 ≤ (k : ℝ) ^ 3 := by
    calc
      (s : ℝ) ^ 6 = ((s : ℝ) ^ 2) ^ 3 := by ring
      _ ≤ (k : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hkR 3
  have hscale : (20 * (s : ℝ) ^ 4) ^ (-(5 / 2 : ℝ)) =
      (20 : ℝ) ^ (-(5 / 2 : ℝ)) * (s : ℝ) ^ (-10 : ℝ) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul hsR.le]
    norm_num
  rw [hscale]
  have hspos : 0 < (s : ℝ) ^ 10 := by positivity
  have hsneg : (s : ℝ) ^ (-10 : ℝ) = ((s : ℝ) ^ 10)⁻¹ := by
    rw [show (-10 : ℝ) = -(10 : ℕ) by norm_num, Real.rpow_neg hsR.le, Real.rpow_natCast]
  rw [hsneg]
  have heq : q * (k : ℝ) ^ 3 * ((20 : ℝ) ^ (-(5 / 2 : ℝ)) * ((s : ℝ) ^ 10)⁻¹) *
      (s : ℝ) ^ 4 = q * (20 : ℝ) ^ (-(5 / 2 : ℝ)) * ((k : ℝ) ^ 3 / (s : ℝ) ^ 6) := by
    field_simp [ne_of_gt hspos]
  rw [heq]
  apply le_mul_of_one_le_right (by positivity)
  exact (one_le_div (by positivity)).mpr hkcube

private lemma height_tail_simplified {K A : ℝ} (hK : 0 ≤ K) (hA : 1 ≤ A) :
    ∀ s k : ℕ, 1 ≤ s → k ≤ 3 * s ^ 2 →
      K * (k : ℝ) ^ 2 * √(k : ℝ) / (A * s) ^ 5 ≤ 18 * K / A ^ 5 := by
  intro s k hs hks
  have hsR : (0 : ℝ) < s := by positivity
  have hkR : (k : ℝ) ≤ 3 * (s : ℝ) ^ 2 := by exact_mod_cast hks
  have hsqrt : √(k : ℝ) ≤ 2 * s := by
    calc
      √(k : ℝ) ≤ √(3 * (s : ℝ) ^ 2) := Real.sqrt_le_sqrt hkR
      _ ≤ √(4 * (s : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 * s := by
        rw [show (4 : ℝ) * (s : ℝ) ^ 2 = (2 * s) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hksq : (k : ℝ) ^ 2 ≤ 9 * (s : ℝ) ^ 4 := by nlinarith [sq_nonneg (k : ℝ)]
  have hden : 0 < (A * (s : ℝ)) ^ 5 := by positivity
  apply (div_le_iff₀ hden).mpr
  have hApos : (0 : ℝ) < A := by linarith
  have hA5 : 0 < A ^ 5 := by positivity
  calc
    K * (k : ℝ) ^ 2 * √(k : ℝ) ≤ K * (9 * (s : ℝ) ^ 4) * (2 * s) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hksq hK) hsqrt (by positivity) (by positivity)
    _ ≤ 18 * K / A ^ 5 * (A * (s : ℝ)) ^ 5 := by
      rw [mul_pow]
      field_simp
      nlinarith [pow_nonneg hsR.le 5]

/-- Lemma B2: large bounded-height fillings occur with uniformly positive probability. -/
theorem exists_large_boundedHeight_filling : ∃ a₀ A₀ c₀ : ℝ, 0 < a₀ ∧ 0 < A₀ ∧ 0 < c₀ ∧
    ∀ s k : ℕ, 1 ≤ s → s ^ 2 ≤ k → k ≤ 3 * s ^ 2 →
      ENNReal.ofReal c₀ ≤ boltzmann k
        {T | a₀ * (s : ℝ) ^ 4 ≤ T.innerVertices ∧
          ((⨆ x, T.height x : ℕ) : ℝ) ≤ A₀ * s} := by
  obtain ⟨c, hc, hlower⟩ := volumeProbability_lower
  obtain ⟨K, hK, htail⟩ := HeightTail.T2b.boltzmann_height_tail
  let a₀ : ℝ := √6 / (18 * √Real.pi)
  let q : ℝ := c * a₀
  have ha₀ : 0 < a₀ := by dsimp [a₀]; positivity
  have hq : 0 < q := mul_pos hc ha₀
  let b : ℝ := q * (20 : ℝ) ^ (-(5 / 2 : ℝ))
  have hb : 0 < b := mul_pos hq (Real.rpow_pos_of_pos (by norm_num) _)
  let A₀ : ℝ := 1 + 36 * K / b
  have hA₁ : 1 ≤ A₀ := by
    dsimp [A₀]
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num) hK) hb.le)
  have hA₀ : 0 < A₀ := by linarith
  refine ⟨10, A₀, b / 2, by norm_num, hA₀, by positivity, fun s k hs hsk hks => ?_⟩
  let L : ℝ := c * (a₀ * (k : ℝ) ^ 3) * (20 * (s : ℝ) ^ 4) ^ (-(5 / 2 : ℝ)) *
    (s : ℝ) ^ 4
  have hLb : b ≤ L := by
    have h := scale_volume_constant hq s k hs hsk
    dsimp [q] at h
    dsimp [b, L, q]
    simpa only [mul_assoc] using h
  have hvol := measure_volumeInterval_lower hc ha₀
    (fun p hp => (K1Weights.cycleWeight_comparison partitionFunction hp).1) hlower s k hs hsk hks
  have hvolL : ENNReal.ofReal L ≤ boltzmann k (volumeInterval (10 * s ^ 4) (20 * s ^ 4) k) := hvol
  have ht := htail k (by nlinarith) (A₀ * (s : ℝ)) (by positivity)
  have hts : boltzmann k {T | A₀ * (s : ℝ) ≤ ((⨆ x, T.height x : ℕ) : ℝ)} ≤
      ENNReal.ofReal (18 * K / A₀ ^ 5) :=
    ht.trans (ENNReal.ofReal_le_ofReal (height_tail_simplified hK hA₁ s k hs hks))
  have hsmall : 18 * K / A₀ ^ 5 ≤ b / 2 := by
    have hAA5 : A₀ ≤ A₀ ^ 5 := by
      simpa using pow_le_pow_right₀ hA₁ (show 1 ≤ 5 by norm_num)
    have hfirst : 18 * K / A₀ ^ 5 ≤ 18 * K / A₀ :=
      div_le_div_of_nonneg_left (by positivity) hA₀ (by simpa using hAA5)
    apply hfirst.trans
    have hAb : 36 * K ≤ A₀ * b := by
      dsimp [A₀]
      have hb0 : 0 < b := hb
      field_simp
      nlinarith
    exact (div_le_iff₀ hA₀).mpr (by nlinarith)
  have hdecomp : volumeInterval (10 * s ^ 4) (20 * s ^ 4) k ⊆
      {T | (10 : ℝ) * (s : ℝ) ^ 4 ≤ T.innerVertices ∧
          ((⨆ x, T.height x : ℕ) : ℝ) ≤ A₀ * s} ∪
        {T | A₀ * (s : ℝ) ≤ ((⨆ x, T.height x : ℕ) : ℝ)} := by
    intro T hT
    by_cases hh : ((⨆ x, T.height x : ℕ) : ℝ) ≤ A₀ * s
    · left
      refine ⟨?_, hh⟩
      exact_mod_cast hT.2.2.1
    · exact Or.inr (le_of_not_ge hh)
  have hsum : ENNReal.ofReal L ≤ boltzmann k
      {T | (10 : ℝ) * (s : ℝ) ^ 4 ≤ T.innerVertices ∧
        ((⨆ x, T.height x : ℕ) : ℝ) ≤ A₀ * s} + ENNReal.ofReal (18 * K / A₀ ^ 5) := by
    calc
      _ ≤ boltzmann k (volumeInterval (10 * s ^ 4) (20 * s ^ 4) k) := hvolL
      _ ≤ _ := (measure_mono hdecomp).trans
        ((measure_union_le _ _).trans (add_le_add_right hts _))
  have hsub : ENNReal.ofReal L - ENNReal.ofReal (18 * K / A₀ ^ 5) ≤ boltzmann k
      {T | (10 : ℝ) * (s : ℝ) ^ 4 ≤ T.innerVertices ∧
        ((⨆ x, T.height x : ℕ) : ℝ) ≤ A₀ * s} := tsub_le_iff_right.mpr hsum
  have herr : ENNReal.ofReal (18 * K / A₀ ^ 5) ≤ ENNReal.ofReal (b / 2) :=
    ENNReal.ofReal_le_ofReal hsmall
  have hbL : ENNReal.ofReal (b / 2) + ENNReal.ofReal (b / 2) ≤ ENNReal.ofReal L := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    linarith
  calc
    ENNReal.ofReal (b / 2) = ENNReal.ofReal (b / 2) + ENNReal.ofReal (b / 2) -
        ENNReal.ofReal (b / 2) := by
      rw [ENNReal.add_sub_cancel_right]
      exact ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal L - ENNReal.ofReal (18 * K / A₀ ^ 5) := tsub_le_tsub hbL herr
    _ ≤ _ := hsub

end Fillings
end StageB
end PlanarMapsGrowthFragmentations
