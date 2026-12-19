/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.Amplification
public import PlanarMapsGrowthFragmentations.StageB.Lemma24
public import PlanarMapsGrowthFragmentations.Results.Proposition23

/-!
# Proof module for Lemma 24
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real

namespace PlanarMapsGrowthFragmentations

/-- **Lemma 24**, from Proposition 23 and the uniform conditioned volume tail. -/
theorem lemma24_of_proposition23 (h23 : Proposition23) : Lemma24 := by
  obtain ⟨C, hC, htail⟩ := StageB.ConditionedTail.conditioned_tail_bound
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  by_cases htop : e = ∞
  · subst e
    simp
  have hepos : 0 < e.toReal := ENNReal.toReal_pos he.ne' htop
  let r : ℝ := e.toReal / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hpow : Tendsto (fun A : ℕ => C * (A : ℝ) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (y := 3 / 2) (by norm_num)).const_mul C
    have hc := h.comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, mul_zero] using hc
  have hev := hpow.eventually (Iio_mem_nhds hr)
  obtain ⟨A, hAr, hA⟩ := hev.and (eventually_ge_atTop 1) |>.exists
  have hεA : 0 < ε * (A + 1 : ℕ) ^ (-(1 / 4 : ℝ)) := by positivity
  have hU := h23 _ hεA
  filter_upwards [(ENNReal.tendsto_nhds_zero.mp hU) (ENNReal.ofReal r)
      (ENNReal.ofReal_pos.mpr hr),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ hUδ hnδ
  have hδnonneg : 0 ≤ δ := hnδ.1.le
  have hsmall : ∀ n : ℕ, boltzmannMonogonAtLeast n
      (smallBallEvent (ε * (n : ℝ) ^ (1 / 4 : ℝ)) (δ * n)) ≤
        ENNReal.ofReal (C * (A : ℝ) ^ (-(3 / 2 : ℝ))) +
          ⨆ (N : ℕ) (_ : 3 ≤ N), uniformLaw (N - 1) 1
            (smallBallEvent (ε * (A + 1 : ℕ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (1 / 4 : ℝ))
              (δ * N)) := by
    intro n
    by_cases hn : n < 2
    · have hv : δ * n < 1 := by
        have hn' : (n : ℝ) < 2 := by exact_mod_cast hn
        have hnon : (n : ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
        calc
          δ * n ≤ δ * 1 := mul_le_mul_of_nonneg_left hnon hδnonneg
          _ = δ := by ring
          _ < 1 := hnδ.2
      rw [StageB.Lemma24.smallBallEvent_empty_of_lt_one hv]
      simp
    · exact StageB.Lemma24.smallBall_bound hC (fun n A hn hA => by simpa using htail n A hn hA)
        hε (show 2 ≤ n by omega) hA δ hδnonneg
  calc
    (⨆ n : ℕ, boltzmannMonogonAtLeast n
      (smallBallEvent (ε * (n : ℝ) ^ (1 / 4 : ℝ)) (δ * n))) ≤
        ENNReal.ofReal (C * (A : ℝ) ^ (-(3 / 2 : ℝ))) +
          ⨆ (N : ℕ) (_ : 3 ≤ N), uniformLaw (N - 1) 1
            (smallBallEvent (ε * (A + 1 : ℕ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (1 / 4 : ℝ)) (δ * N)) :=
      iSup_le hsmall
    _ ≤ ENNReal.ofReal r + ENNReal.ofReal r := add_le_add (ENNReal.ofReal_le_ofReal hAr.le) hUδ
    _ = e := by
      rw [← ENNReal.ofReal_add hr.le hr.le]
      dsimp [r]
      rw [show e.toReal / 2 + e.toReal / 2 = e.toReal by ring,
        ENNReal.ofReal_toReal htop]


end PlanarMapsGrowthFragmentations
