/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFStopping

/-!
# Displacement of the independent perimeter walk

The drift of the truncated walk, its centered exit estimate and the mass of
omitted jumps give the maximal estimate on the (3/2)-power time scale.
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

/-- At cutoff `m`, the full walk has exit probability at most a constant times
`n * m^(-3/2)`, for horizons at most a fixed fraction of `m^(3/2)`. -/
theorem idealExit_perimeter_bound :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ {n : ℕ},
      (n : ℝ) ≤ c * (m : ℝ) ^ (3 / 2 : ℝ) →
      idealExit (fun e => (jumpIncrement e : ℝ)) m n 0 ≤
        C * n * (m : ℝ) ^ (-(3 / 2) : ℝ) := by
  obtain ⟨D, hD, hdrift⟩ := truncatedIncrement_drift_bound
  obtain ⟨V, hV, hvar⟩ := idealExit_centeredTruncated
  obtain ⟨_, U, _, _, hU, _, htail⟩ := orientedJumpWeight_tail_bounds
  let c := 1 / (2 * D)
  refine ⟨c, 4 * V + 2 * U, by dsimp [c]; positivity, by positivity, ?_⟩
  intro m hm n hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hl : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
  have hdr : |jumpMean (truncatedIncrement m)| ≤ D * (m : ℝ) ^ (-(1 / 2) : ℝ) := by
    rw [abs_of_nonneg (hdrift hm).1]
    exact (hdrift hm).2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hm' hl (by norm_num : -(1 / 2 : ℝ) ≤ 0)) hD.le)
  have ht := (htail m hm).2.1
  rw [(orientedJumpWeight_tail hm).tsum_eq] at ht
  have ht' : tailMass m ≤ U * (m : ℝ) ^ (-(3 / 2) : ℝ) :=
    ht.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hm' hl (by norm_num : -(3 / 2 : ℝ) ≤ 0)) hU.le)
  have hprod : (m : ℝ) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (-(1 / 2) : ℝ) = m := by
    rw [← Real.rpow_add hm', show (3 / 2 : ℝ) + -(1 / 2) = 1 by norm_num, Real.rpow_one]
  have hmargin : (m : ℝ) / 2 + n * |jumpMean (truncatedIncrement m)| ≤ m := by
    have hh := mul_le_mul hn hdr (abs_nonneg _) (by positivity : 0 ≤ c * (m : ℝ) ^ (3 / 2 : ℝ))
    have he : c * (m : ℝ) ^ (3 / 2 : ℝ) * (D * (m : ℝ) ^ (-(1 / 2) : ℝ)) = m / 2 := by
      calc
        _ = c * D * ((m : ℝ) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (-(1 / 2) : ℝ)) := by ring
        _ = _ := by rw [hprod]; dsimp [c]; field_simp
    linarith
  refine (idealExit_truncation_compare hm n hmargin).trans ?_
  have hexit := hvar hm (show 0 < (m : ℝ) / 2 by positivity) n
  have hv : (n : ℝ) * (V * Real.sqrt m) / ((m : ℝ) / 2) ^ 2 =
      4 * V * n * (m : ℝ) ^ (-(3 / 2) : ℝ) := by
    have hpow : Real.sqrt m = (m : ℝ) ^ (-(3 / 2) : ℝ) * (m : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_add hm', Real.sqrt_eq_rpow]
      congr 1
      norm_num
    rw [hpow]
    field_simp
    ring
  rw [hv] at hexit
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht'
    (by norm_num : (0 : ℝ) ≤ 2)) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  linarith
end LemmaF
end PlanarMapsGrowthFragmentations
