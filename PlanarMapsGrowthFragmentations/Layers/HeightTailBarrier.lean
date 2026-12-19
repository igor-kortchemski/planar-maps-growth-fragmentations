/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.HeightTail
public import PlanarMapsGrowthFragmentations.Weights.Drift
public import PlanarMapsGrowthFragmentations.Results.PartitionFunction

/-!
# Weight and barrier estimates for the height tail
-/

@[expose] public section

open scoped BigOperators Real

namespace PlanarMapsGrowthFragmentations
namespace HeightTail
namespace T2b

open PeelingAlgorithm PeelingD2

/-- The peeling kernel and the partition-function estimates supply the height-tail weights. -/
noncomputable def weights : WeightAssumptions := Classical.choice (by
  obtain ⟨c, hc, hd⟩ := K1Weights.weight_drift partitionFunction
  obtain ⟨c₀, hc₀, C₀, hC₀, hb⟩ := K1Weights.weight_bounds
  obtain ⟨C₂, hC₂, hs⟩ := K1Weights.split_bound partitionFunction
  exact ⟨{
    c := c
    c₀ := c₀
    C₀ := C₀
    C₂ := C₂
    c_pos := hc
    c₀_pos := hc₀
    C₀_pos := hC₀
    C₂_pos := hC₂
    bNew_nonneg := fun {_} hm => K1Weights.bNew_nonneg partitionFunction hm
    bSplit_nonneg := fun {_ _} hm hk => K1Weights.bSplit_nonneg partitionFunction hm hk
    bClose_nonneg := (K1Weights.bClose_pos partitionFunction).le
    mean_one := fun {_} hm => by
      simpa [stepMean] using K1Weights.peeling_probabilities partitionFunction hm
    weight_bounds := fun {_} hm => hb _ hm
    weight_drift := fun {_} hm => by
      simpa [stepMean, K1Weights.offspringMean, weight, K1Weights.driftWeight] using hd _ hm
    split_bound := fun {_ _} hm hk => by
      simpa only [neg_div, Nat.cast_min, Nat.cast_add, Nat.cast_one, Nat.cast_sub hk.le]
        using hs _ hm _ hk
  }⟩)

private theorem reciprocal_fifth {u d : ℝ} (hu : 0 < u) (hd : 0 ≤ d) (h : 2 * d ≤ u) :
    1 / (u - d) ^ 5 ≤ (1 + 160 * d / u) / u ^ 5 := by
  let v := u - d
  have hv : 0 < v := by dsimp [v]; linarith
  have hvu : v ≤ u := sub_le_self _ hd
  have huv : u ≤ 2 * v := by dsimp [v]; linarith
  change 1 / v ^ 5 ≤ (1 + 160 * d / u) / u ^ 5
  rw [div_le_div_iff₀ (pow_pos hv 5) (pow_pos hu 5), one_mul]
  have hterm : u ^ 4 + u ^ 3 * v + u ^ 2 * v ^ 2 + u * v ^ 3 + v ^ 4 ≤
      5 * u ^ 4 := by
    calc
      _ ≤ u ^ 4 + u ^ 3 * u + u ^ 2 * u ^ 2 + u * u ^ 3 + u ^ 4 := by gcongr
      _ = _ := by ring
  have hdiff : u ^ 5 - v ^ 5 ≤ 5 * d * u ^ 4 := by
    calc
      _ = d * (u ^ 4 + u ^ 3 * v + u ^ 2 * v ^ 2 + u * v ^ 3 + v ^ 4) := by
        dsimp [v]
        ring
      _ ≤ d * (5 * u ^ 4) := mul_le_mul_of_nonneg_left hterm hd
      _ = _ := by ring
  have hpow : u ^ 5 ≤ 32 * v ^ 5 := by
    calc
      _ ≤ (2 * v) ^ 5 := pow_le_pow_left₀ hu.le huv _
      _ = _ := by ring
  have hlast := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 5 * d from by positivity)
  have hdiff' := mul_le_mul_of_nonneg_right hdiff hu.le
  apply (le_of_mul_le_mul_right ?_ hu)
  calc
    u ^ 5 * u ≤ v ^ 5 * u + 160 * d * v ^ 5 := by nlinarith only [hlast, hdiff']
    _ = _ := by field_simp

private theorem stepMean_linear (m : ℕ) (s t : ℝ) (Φ Ψ : List ℕ → ℝ) :
    stepMean m (fun l => s * Φ l + t * Ψ l) = s * stepMean m Φ + t * stepMean m Ψ := by
  have hs : (∑ k ∈ Finset.range m, bSplit m k *
      (s * Φ [k + 1, m - k] + t * Ψ [k + 1, m - k])) =
      s * (∑ k ∈ Finset.range m, bSplit m k * Φ [k + 1, m - k]) +
        t * (∑ k ∈ Finset.range m, bSplit m k * Ψ [k + 1, m - k]) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  unfold stepMean
  rw [hs]
  ring

/-- A sufficiently large coefficient makes the truncated barrier valid for the product of
the children's survival factors. -/
theorem exists_barrierStep (w : WeightAssumptions) : ∃ A : ℝ, 0 ≤ A ∧ BarrierStep A := by
  obtain ⟨C, hC⟩ := exists_weightedCostBound w
  let B := max 0 C
  have hB : 0 ≤ B := le_max_left _ _
  let R := max 2 (160 * B / w.c)
  have hR : 2 ≤ R := le_max_left _ _
  have hR0 : 0 < R := by linarith
  have hRc : 160 * B ≤ w.c * R := by
    rw [mul_comm w.c, ← div_le_iff₀ w.c_pos]
    exact le_max_right _ _
  let A := R ^ 5 / w.c₀
  have hA : 0 ≤ A := div_nonneg (pow_nonneg hR0.le _) w.c₀_pos.le
  refine ⟨A, hA, ?_⟩
  intro m hm a y _ hy
  let G (n : ℕ) := barrier A a n (y + stepCost m n)
  have hG (n : ℕ) : 1 - G n ∈ Set.Icc (0 : ℝ) 1 :=
    one_sub_barrier_mem_Icc (a := a) (m := n) hA (weight_nonneg_of_assumptions w)
      (add_nonneg hy (stepCost_nonneg m n))
  by_cases hfull : barrier A a m y = 1
  · rw [hfull, sub_self]
    apply stepMean_nonneg w hm
    intro l
    exact List.prod_nonneg fun z hz => by
      obtain ⟨n, _, rfl⟩ := List.mem_map.mp hz
      exact (hG n).1
  let u := a - y
  have hay : y < a := by
    by_contra! h
    exact hfull (by simp [barrier, h])
  have hu : 0 < u := sub_pos.mpr hay
  have hmin : A * weight m / u ^ 5 < 1 := by
    by_contra! h
    exact hfull (by simp [barrier, hay.not_ge, u, min_eq_left h])
  have hbar : barrier A a m y = A * weight m / u ^ 5 := by
    simp [barrier, hay.not_ge, u, min_eq_right hmin.le]
  have hms : 1 ≤ √(m : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hm)
  have hms5 : √(m : ℝ) ^ 5 = (m : ℝ) ^ 2 * √(m : ℝ) := by
    linear_combination (√(m : ℝ) ^ 2 + (m : ℝ)) * √(m : ℝ) *
      Real.sq_sqrt (Nat.cast_nonneg m)
  have hRu : R * √(m : ℝ) ≤ u := by
    have hl := mul_le_mul_of_nonneg_left (w.weight_bounds hm).1 hA
    have he : A * (w.c₀ * (m : ℝ) ^ 2 * √(m : ℝ)) =
        (R * √(m : ℝ)) ^ 5 := by
      rw [mul_pow, hms5]
      dsimp [A]
      field_simp [w.c₀_pos.ne']
    rw [he] at hl
    have ht : A * weight m < u ^ 5 := by
      simpa using (div_lt_iff₀ (pow_pos hu 5)).mp hmin
    exact le_of_not_gt fun h =>
      (not_lt_of_ge (pow_le_pow_left₀ hu.le h.le 5)) (hl.trans_lt ht)
  let s := A / u ^ 5
  let t := s * (160 / u)
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hchild (n : ℕ) : G n ≤ s * weight n + t * (stepCost m n * weight n) := by
    let d := stepCost m n
    have hd := stepCost_nonneg m n
    have hd' := stepCost_le_one m n
    have hdu : 2 * d ≤ u := by
      calc
        _ ≤ 2 := by dsimp [d]; linarith
        _ ≤ R := hR
        _ ≤ R * √(m : ℝ) := le_mul_of_one_le_right hR0.le hms
        _ ≤ u := hRu
    have hya : ¬ a ≤ y + stepCost m n := by dsimp [u, d] at *; linarith
    calc
      G n ≤ A * weight n / (u - d) ^ 5 := by
        have he : a - (y + stepCost m n) = u - d := by dsimp [u, d]; ring
        dsimp only [G]
        rw [barrier, ite_eq_right hya, he]
        exact min_le_right _ _
      _ ≤ A * weight n * ((1 + 160 * d / u) / u ^ 5) := by
        rw [div_eq_mul_inv, ← one_div]
        exact mul_le_mul_of_nonneg_left (reciprocal_fifth hu hd hdu)
          (mul_nonneg hA (weight_nonneg_of_assumptions w n))
      _ = _ := by dsimp [s, t, d]; ring
  have hl (l : List ℕ) : 1 - (l.map fun n => 1 - G n).prod ≤
      s * childWeight l + t * childCostWeight m l := by
    apply (one_sub_prod_le_sum (fun n => 1 - G n) hG l).trans
    simp only [sub_sub_cancel]
    induction l with
    | nil => simp [childCostWeight]
    | cons n l ih =>
      change G n + (l.map G).sum ≤
        s * (weight n + childWeight l) +
          t * (stepCost m n * weight n + childCostWeight m l)
      linarith [hchild n]
  have hcost : stepMean m (childCostWeight m) ≤ B * m * √(m : ℝ) :=
    (hC hm).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg m))
      (Real.sqrt_nonneg _))
  have hratio : (160 / u) * (B * m * √(m : ℝ)) ≤ w.c * m := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hu]
    calc
      _ = (160 * B) * √(m : ℝ) * m := by ring
      _ ≤ (w.c * R) * √(m : ℝ) * m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRc (Real.sqrt_nonneg _))
          (Nat.cast_nonneg m)
      _ = w.c * m * (R * √(m : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hRu (mul_nonneg w.c_pos.le (Nat.cast_nonneg m))
  have hmean := stepMean_mono w hm hl
  rw [stepMean_one_sub w hm, stepMean_linear] at hmean
  have hdrift := mul_le_mul_of_nonneg_left (w.weight_drift hm) hs
  have hcost' := mul_le_mul_of_nonneg_left hcost ht
  have hratio' := mul_le_mul_of_nonneg_left hratio hs
  change 1 - barrier A a m y ≤ stepMean m (fun l => (l.map fun n => 1 - G n).prod)
  rw [hbar, show A * weight m / u ^ 5 = s * weight m by dsimp [s]; ring]
  dsimp only [t] at hmean hcost'
  linarith only [hmean, hdrift, hcost', hratio']

end T2b
end HeightTail
end PlanarMapsGrowthFragmentations
