/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.PSeries
public import PlanarMapsGrowthFragmentations.Layers.CostPotential

/-!
# Analytic input for the height tail of a Boltzmann triangulation

For a list `l` of child perimeters, `stepMean m Φ` is the expectation of `Φ l` after peeling a
hole of perimeter `m`. The file also records the weight and drift estimates used by the fifth-moment
argument for Theorem 2. They are hypotheses here, and are established separately from the peeling
partition functions.
-/

@[expose] public section

open scoped BigOperators Classical

namespace PlanarMapsGrowthFragmentations

namespace HeightTail

open PeelingD2 PeelingAlgorithm

/-- The one-step mean `E_m Φ`, where `Φ` is a real function of the list of child perimeters. -/
noncomputable def stepMean (m : ℕ) (Φ : List ℕ → ℝ) : ℝ :=
  bNew m * Φ [m + 1] + (∑ k ∈ Finset.range m, bSplit m k * Φ [k + 1, m - k]) +
    (if m = 2 then bClose else 0) * Φ []

/-- The total weight attached to a list of child perimeters. -/
noncomputable def childWeight (l : List ℕ) : ℝ :=
  (l.map fun (n : ℕ) => √(n : ℝ) * volumeWeight n).sum

/-- The weight `W(m) = √m · g(m)` used in the fifth-moment argument. -/
noncomputable def weight (m : ℕ) : ℝ := √(m : ℝ) * volumeWeight m

@[simp] theorem childWeight_nil : childWeight [] = 0 := by simp [childWeight]

@[simp] theorem childWeight_singleton (m : ℕ) : childWeight [m] = weight m := by
  simp [childWeight, weight]

@[simp] theorem childWeight_pair (m n : ℕ) : childWeight [m, n] = weight m + weight n := by
  simp [childWeight, weight]

/-- The weight inequality `c₀m^(5/2) ≤ W(m) ≤ C₀m^(5/2)` is written with the square root and the
square, rather than with real powers. -/
def weightBounds (c₀ C₀ : ℝ) : Prop :=
  ∀ ⦃m : ℕ⦄, 1 ≤ m → c₀ * (m : ℝ) ^ 2 * √(m : ℝ) ≤ weight m ∧
    weight m ≤ C₀ * (m : ℝ) ^ 2 * √(m : ℝ)

/-- Hypotheses on the one-step peeling weights entering the fifth-moment proof of Theorem 2. -/
structure WeightAssumptions where
  c : ℝ
  c₀ : ℝ
  C₀ : ℝ
  C₂ : ℝ
  c_pos : 0 < c
  c₀_pos : 0 < c₀
  C₀_pos : 0 < C₀
  C₂_pos : 0 < C₂
  bNew_nonneg : ∀ ⦃m : ℕ⦄, 1 ≤ m → 0 ≤ bNew m
  bSplit_nonneg : ∀ ⦃m k : ℕ⦄, 1 ≤ m → k < m → 0 ≤ bSplit m k
  bClose_nonneg : 0 ≤ bClose
  mean_one : ∀ ⦃m : ℕ⦄, 1 ≤ m → stepMean m (fun _ => 1) = 1
  weight_bounds : weightBounds c₀ C₀
  weight_drift : ∀ ⦃m : ℕ⦄, 1 ≤ m → stepMean m childWeight ≤ weight m - c * m
  split_bound : ∀ ⦃m k : ℕ⦄, 1 ≤ m → k < m →
    bSplit m k ≤ C₂ * (min (k + 1) (m - k) : ℝ) ^ (-5 / 2 : ℝ)

/-- A multiplicative barrier for the tail of accumulated peeling costs. The truncation at one is
essential near a finite horizon, and the power five gives the tail exponent in Theorem 2. -/
noncomputable def barrier (A a : ℝ) (m : ℕ) (y : ℝ) : ℝ :=
  if a ≤ y then 1 else min 1 (A * weight m / (a - y) ^ 5)

@[simp] theorem barrier_le_one (A a : ℝ) (m : ℕ) (y : ℝ) : barrier A a m y ≤ 1 := by
  unfold barrier
  split
  · exact le_rfl
  · exact min_le_left _ _

/-- The property required of the barrier at one peeling step and horizon `a`. -/
def BarrierStep (A : ℝ) : Prop :=
  ∀ ⦃m : ℕ⦄, 1 ≤ m → ∀ {a y : ℝ}, 0 < a → 0 ≤ y →
    stepMean m (fun l => (l.map fun n => 1 - barrier A a n (y + stepCost m n)).prod) ≥
      1 - barrier A a m y

/-- The two elementary bounds used to turn a barrier inequality into a probability estimate. -/
theorem barrier_nonneg {A : ℝ} (hA : 0 ≤ A) (hW : ∀ m, 0 ≤ weight m) {a : ℝ} {m : ℕ} {y : ℝ}
    (_hy : 0 ≤ y) : 0 ≤ barrier A a m y := by
  unfold barrier
  split
  · exact zero_le_one
  · rename_i hay
    have : 0 ≤ a - y := sub_nonneg.mpr (le_of_not_ge hay)
    exact le_min zero_le_one (div_nonneg (mul_nonneg hA (hW m)) (by positivity))

theorem one_sub_barrier_mem_Icc {A : ℝ} (hA : 0 ≤ A) (hW : ∀ m, 0 ≤ weight m) {a : ℝ}
    {m : ℕ} {y : ℝ} (hy : 0 ≤ y) : 1 - barrier A a m y ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · linarith [barrier_le_one A a m y]
  · linarith [barrier_nonneg (a := a) (m := m) hA hW hy]


/-- The weighted total cost of a list of children, as in Lemma 6 of the R1 argument with
exponent `5/2`. -/
noncomputable def childCostWeight (m : ℕ) (l : List ℕ) : ℝ :=
  (l.map fun n => stepCost m n * weight n).sum

/-- The expected weighted-edge estimate needed by the fifth-moment recursion. -/
def WeightedCostBound (C₁ : ℝ) : Prop :=
  ∀ ⦃m : ℕ⦄, 1 ≤ m → stepMean m (childCostWeight m) ≤ C₁ * m * √m

/-- Nonnegativity of the weight follows from its lower bound, including at perimeter zero. -/
theorem weight_nonneg_of_assumptions (w : WeightAssumptions) (m : ℕ) : 0 ≤ weight m := by
  by_cases hm : m = 0
  · simp [weight, hm]
  · have hlow := (w.weight_bounds (Nat.one_le_iff_ne_zero.mpr hm)).1
    have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hpos : 0 < w.c₀ * (m : ℝ) ^ 2 * √m :=
      mul_pos (mul_pos w.c₀_pos (pow_pos hmpos 2)) (Real.sqrt_pos.mpr hmpos)
    exact hpos.le.trans hlow


/-- The creation contribution to the weighted cost is bounded directly from the weight drift. -/
theorem creation_weightedCost_le (w : WeightAssumptions) {m : ℕ} (hm : 1 ≤ m) :
    bNew m * (stepCost m (m + 1) * weight (m + 1)) ≤ w.C₀ * m * √m := by
  have hdrift := w.weight_drift hm
  simp only [stepMean, childWeight_singleton, childWeight_pair, childWeight_nil, mul_zero,
    add_zero] at hdrift
  have hsum : 0 ≤ ∑ k ∈ Finset.range m, bSplit m k * (weight (k + 1) + weight (m - k)) :=
    Finset.sum_nonneg fun k hk => mul_nonneg (w.bSplit_nonneg hm (Finset.mem_range.mp hk))
      (add_nonneg (weight_nonneg_of_assumptions w _) (weight_nonneg_of_assumptions w _))
  have hb : bNew m * weight (m + 1) ≤ weight m := by
    have hc : 0 ≤ w.c * m := mul_nonneg w.c_pos.le (Nat.cast_nonneg _)
    linarith
  rw [stepCost_succ]
  have hpos : 0 < (m : ℝ) + 1 := by positivity
  calc
    bNew m * (1 / ((m : ℝ) + 1) * weight (m + 1)) =
        bNew m * weight (m + 1) / ((m : ℝ) + 1) := by ring
    _ ≤ weight m / ((m : ℝ) + 1) := div_le_div_of_nonneg_right hb hpos.le
    _ ≤ (w.C₀ * (m : ℝ) ^ 2 * √m) / ((m : ℝ) + 1) :=
      div_le_div_of_nonneg_right (w.weight_bounds hm).2 hpos.le
    _ ≤ w.C₀ * m * √m := by
      rw [div_le_iff₀ hpos]
      have hn : 0 ≤ w.C₀ * (m : ℝ) * √m :=
        mul_nonneg (mul_nonneg w.C₀_pos.le (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
      have hm' : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      nlinarith


private def splitOrientation (m k : ℕ) : ℕ × Bool :=
  (min (k + 1) (m - k), decide (k + 1 ≤ m - k))

private theorem splitOrientation_injOn {m : ℕ} : Set.InjOn (splitOrientation m) (Set.Iio m) := by
  intro i hi j hj h
  change i < m at hi
  change j < m at hj
  have hm := congrArg Prod.fst h
  have hb := congrArg Prod.snd h
  by_cases h_i : i + 1 ≤ m - i
  · by_cases h_j : j + 1 ≤ m - j
    · simp [splitOrientation, min_eq_left h_i, min_eq_left h_j] at hm
      omega
    · simp [splitOrientation, h_i, h_j] at hb
  · by_cases h_j : j + 1 ≤ m - j
    · simp [splitOrientation, h_i, h_j] at hb
    · simp [splitOrientation, min_eq_right (le_of_not_ge h_i),
        min_eq_right (le_of_not_ge h_j)] at hm
      omega

/-- The two orientations of a split contribute at most two copies of the summable smaller-perimeter
series. -/
theorem sum_min_rpow_le_two_tsum {r : ℝ} (hr : r < -1) (m : ℕ) :
    (∑ k ∈ Finset.range m, (min (k + 1) (m - k) : ℝ) ^ r) ≤
      2 * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ r := by
  let f : ℕ × Bool → ℝ := fun x => (x.1 : ℝ) ^ r
  let t : Finset (ℕ × Bool) := Finset.range (m + 1) ×ˢ Finset.univ
  have horient : Set.InjOn (splitOrientation m) (Finset.range m) := by
    intro i hi j hj h
    exact splitOrientation_injOn (by simpa using hi) (by simpa using hj) h
  have hsub : (Finset.range m).image (splitOrientation m) ⊆ t := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    have hkm : k < m := Finset.mem_range.mp hk
    have hmin : min (k + 1) (m - k) < m + 1 := by omega
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hmin, Finset.mem_univ _⟩
  have h0 : ∀ x ∈ t, x ∉ (Finset.range m).image (splitOrientation m) → 0 ≤ f x := by
    intro x hx hnx
    exact Real.rpow_nonneg (Nat.cast_nonneg _) r
  calc
    (∑ k ∈ Finset.range m, (min (k + 1) (m - k) : ℝ) ^ r) =
        ∑ x ∈ (Finset.range m).image (splitOrientation m), f x := by
      rw [Finset.sum_image horient]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [f, splitOrientation, Nat.cast_min, Nat.cast_add, Nat.cast_one]
      rw [Nat.cast_sub (Nat.le_of_lt (Finset.mem_range.mp hk))]
    _ ≤ ∑ x ∈ t, f x := Finset.sum_le_sum_of_subset_of_nonneg hsub h0
    _ = 2 * ∑ k ∈ Finset.range (m + 1), (k : ℝ) ^ r := by
      simp [t, f, Finset.sum_product, ← Finset.mul_sum]
    _ = 2 * ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) ^ r := by
      rw [Finset.sum_range_succ']
      simp [Real.zero_rpow (by linarith : r ≠ 0)]
    _ ≤ 2 * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ r := by
      gcongr
      have hs : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ r) := by
        have h := Real.summable_nat_rpow.mpr hr
        exact h.comp_injective (add_left_injective 1)
      exact hs.sum_le_tsum (Finset.range m) (fun k _ => Real.rpow_nonneg (Nat.cast_nonneg _) r)


/-- The weighted cost of one child of a split, bounded by the smaller perimeter, the parent
perimeter, and the absolute constants of the weight estimates. -/
theorem splitChild_weightedCost_le (w : WeightAssumptions) {m n : ℕ} (hm : 1 ≤ m) (hn : n ≤ m) :
    stepCost m n * weight n ≤
      w.C₀ * (min n (m + 1 - n) : ℝ) * m * √m := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hother : ((m + 1 - n : ℕ) : ℝ) = (m : ℝ) + 1 - n := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  by_cases hn0 : n = 0
  · subst n
    simp [weight]
    rw [min_eq_left (show (0 : ℝ) ≤ (m : ℝ) + 1 by positivity)]
    simp
  have hnpos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  by_cases hsmall : n ≤ m + 1 - n
  · have hmin : (n : ℝ) ≤ (m : ℝ) + 1 - n := by
      rw [← hother]
      exact_mod_cast hsmall
    have hnm : (n : ℝ) ≤ m := by exact_mod_cast hn
    have hmono : (n : ℝ) ^ 2 * √n ≤ n * (m * √m) := by
      have h1 : (n : ℝ) * √n ≤ m * √m :=
        mul_le_mul hnm (Real.sqrt_le_sqrt hnm) (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
      calc (n : ℝ) ^ 2 * √n = n * (n * √n) := by ring
        _ ≤ n * (m * √m) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    rw [min_eq_left hmin]
    calc stepCost m n * weight n ≤ 1 * weight n :=
          mul_le_mul_of_nonneg_right (stepCost_le_one m n) (weight_nonneg_of_assumptions w n)
      _ ≤ 1 * (w.C₀ * (n : ℝ) ^ 2 * √n) := by
        rw [one_mul, one_mul]
        exact (w.weight_bounds hnpos).2
      _ ≤ w.C₀ * n * m * √m := by
        rw [one_mul]
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmono w.C₀_pos.le
  · have hlarge : m + 1 - n ≤ n := Nat.le_of_not_ge hsmall
    have hmin : (m : ℝ) + 1 - n ≤ n := by
      rw [← hother]
      exact_mod_cast hlarge
    rw [min_eq_right hmin]
    have hcost : stepCost m n = ((m - n : ℕ) : ℝ) / m := by
      simp [stepCost, hn]
    rw [hcost]
    have hWn : weight n ≤ w.C₀ * (m : ℝ) ^ 2 * √m := by
      have hnm : (n : ℝ) ≤ m := by exact_mod_cast hn
      have hmono : (n : ℝ) ^ 2 * √n ≤ (m : ℝ) ^ 2 * √m := by
        have h1 : (n : ℝ) * √n ≤ m * √m :=
          mul_le_mul hnm (Real.sqrt_le_sqrt hnm) (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
        calc
          (n : ℝ) ^ 2 * √n = n * (n * √n) := by ring
          _ ≤ n * (m * √m) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
          _ ≤ m * (m * √m) := mul_le_mul_of_nonneg_right hnm
            (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
          _ = (m : ℝ) ^ 2 * √m := by ring
      have hwn := (w.weight_bounds hnpos).2
      exact hwn.trans (by simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hmono w.C₀_pos.le)
    have hsnon : 0 ≤ ((m - n : ℕ) : ℝ) / m :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hineq := mul_le_mul_of_nonneg_left hWn hsnon
    have heq : ((m - n : ℕ) : ℝ) / m * (w.C₀ * (m : ℝ) ^ 2 * √m) =
        w.C₀ * ((m - n : ℕ) : ℝ) * m * √m := by
      field_simp
    apply (hineq.trans_eq heq).trans
    have hs : ((m - n : ℕ) : ℝ) ≤ ((m + 1 - n : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le_sub_right (Nat.le_succ m) n
    have hc : 0 ≤ w.C₀ * (m : ℝ) * √m :=
      mul_nonneg (mul_nonneg w.C₀_pos.le (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
    have hh := mul_le_mul_of_nonneg_right hs hc
    rw [← hother]
    nlinarith


/-- One split event, including both children and its probability. -/
theorem split_weightedCost_le (w : WeightAssumptions) {m k : ℕ} (hm : 1 ≤ m) (hk : k < m) :
    bSplit m k * (stepCost m (k + 1) * weight (k + 1) +
        stepCost m (m - k) * weight (m - k)) ≤
      2 * w.C₀ * w.C₂ * m * √m * (min (k + 1) (m - k) : ℝ) ^ (-3 / 2 : ℝ) := by
  have h1 := splitChild_weightedCost_le w (n := k + 1) hm (by omega)
  have h2 := splitChild_weightedCost_le w (n := m - k) hm (by omega)
  have he1 : m + 1 - (k + 1) = m - k := by omega
  have he2 : m + 1 - (m - k) = k + 1 := by omega
  have hnk : ((m - k : ℕ) : ℝ) = (m : ℝ) - k := Nat.cast_sub (by omega)
  have he1R : (m : ℝ) + 1 - (k + 1 : ℝ) = (m : ℝ) - k := by ring
  have he2R : (m : ℝ) + 1 - ((m - k : ℕ) : ℝ) = (k : ℝ) + 1 := by
    rw [hnk]
    ring
  simp only [Nat.cast_add, Nat.cast_one] at h1 h2
  rw [he1R] at h1
  rw [he2R, hnk, min_comm] at h2
  have hs : 0 < (min (k + 1) (m - k) : ℝ) := by
    apply lt_min
    · positivity
    · have hkm : (k : ℝ) < m := by exact_mod_cast hk
      linarith
  have hsum : stepCost m (k + 1) * weight (k + 1) +
      stepCost m (m - k) * weight (m - k) ≤
        2 * w.C₀ * (min (k + 1) (m - k) : ℝ) * m * √m := by
    linarith
  have hbig : 0 ≤ 2 * w.C₀ * (min (k + 1) (m - k) : ℝ) * m * √m :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) w.C₀_pos.le) hs.le)
      (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
  have hpow : (min (k + 1) (m - k) : ℝ) ^ (-5 / 2 : ℝ) *
      (min (k + 1) (m - k) : ℝ) = (min (k + 1) (m - k) : ℝ) ^ (-3 / 2 : ℝ) := by
    calc
      _ = (min (k + 1) (m - k) : ℝ) ^ (-5 / 2 : ℝ) *
          (min (k + 1) (m - k) : ℝ) ^ (1 : ℝ) :=
        congrArg ((min (k + 1) (m - k) : ℝ) ^ (-5 / 2 : ℝ) * ·)
          (Real.rpow_one _).symm
      _ = (min (k + 1) (m - k) : ℝ) ^ ((-5 / 2 : ℝ) + 1) :=
        (Real.rpow_add hs _ _).symm
      _ = _ := by congr 1; ring
  calc
    bSplit m k * (stepCost m (k + 1) * weight (k + 1) +
        stepCost m (m - k) * weight (m - k)) ≤
        bSplit m k * (2 * w.C₀ * (min (k + 1) (m - k) : ℝ) * m * √m) :=
      mul_le_mul_of_nonneg_left hsum (w.bSplit_nonneg hm hk)
    _ ≤ (w.C₂ * (min (k + 1) (m - k) : ℝ) ^ (-5 / 2 : ℝ)) *
        (2 * w.C₀ * (min (k + 1) (m - k) : ℝ) * m * √m) :=
      mul_le_mul_of_nonneg_right (w.split_bound hm hk) hbig
    _ = 2 * w.C₀ * w.C₂ * m * √m * (min (k + 1) (m - k) : ℝ) ^ (-3 / 2 : ℝ) := by
      rw [← hpow]
      ring

/-- **Lemma 6 with exponent `5/2`.** The explicit constant is the creation constant plus four
times the product of the split constants and the shifted `(-3/2)`-series. -/
theorem exists_weightedCostBound (w : WeightAssumptions) : ∃ C₁ : ℝ, WeightedCostBound C₁ := by
  let S : ℝ := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ)
  refine ⟨w.C₀ + 4 * w.C₀ * w.C₂ * S, ?_⟩
  intro m hm
  have hexpand : stepMean m (childCostWeight m) =
      bNew m * (stepCost m (m + 1) * weight (m + 1)) +
        ∑ k ∈ Finset.range m, bSplit m k *
          (stepCost m (k + 1) * weight (k + 1) + stepCost m (m - k) * weight (m - k)) := by
    simp [stepMean, childCostWeight]
  rw [hexpand]
  have hsplit : (∑ k ∈ Finset.range m, bSplit m k *
      (stepCost m (k + 1) * weight (k + 1) + stepCost m (m - k) * weight (m - k))) ≤
        4 * w.C₀ * w.C₂ * S * (m * √m) := by
    calc
      _ ≤ ∑ k ∈ Finset.range m, 2 * w.C₀ * w.C₂ * m * √m *
          (min (k + 1) (m - k) : ℝ) ^ (-3 / 2 : ℝ) := by
        apply Finset.sum_le_sum
        intro k hk
        exact split_weightedCost_le w hm (Finset.mem_range.mp hk)
      _ = 2 * w.C₀ * w.C₂ * m * √m *
          ∑ k ∈ Finset.range m, (min (k + 1) (m - k) : ℝ) ^ (-3 / 2 : ℝ) := by
        rw [Finset.mul_sum]
      _ ≤ 2 * w.C₀ * w.C₂ * m * √m * (2 * S) := by
        have hF : 0 ≤ 2 * w.C₀ * w.C₂ * (m : ℝ) * √m :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) w.C₀_pos.le)
            w.C₂_pos.le) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
        exact mul_le_mul_of_nonneg_left (sum_min_rpow_le_two_tsum (by norm_num) m) hF
      _ = 4 * w.C₀ * w.C₂ * S * (m * √m) := by ring
  have hcreate := creation_weightedCost_le w hm
  calc
    _ ≤ w.C₀ * m * √m + 4 * w.C₀ * w.C₂ * S * (m * √m) := add_le_add hcreate hsplit
    _ = (w.C₀ + 4 * w.C₀ * w.C₂ * S) * m * √m := by ring

/-- Monotonicity of one-step means, using only the nonnegativity and normalization of the
weights. -/
theorem stepMean_mono (w : WeightAssumptions) {m : ℕ} (hm : 1 ≤ m) {Φ Ψ : List ℕ → ℝ}
    (h : ∀ l, Φ l ≤ Ψ l) : stepMean m Φ ≤ stepMean m Ψ := by
  unfold stepMean
  apply add_le_add
  · apply add_le_add
    · exact mul_le_mul_of_nonneg_left (h _) (w.bNew_nonneg hm)
    · exact Finset.sum_le_sum fun k hk =>
        mul_le_mul_of_nonneg_left (h _) (w.bSplit_nonneg hm (Finset.mem_range.mp hk))
  · exact mul_le_mul_of_nonneg_left (h _) (by
      split
      · exact w.bClose_nonneg
      · exact le_rfl)

/-- Subtracting from the constant one commutes with the normalized one-step mean. -/
theorem stepMean_one_sub (w : WeightAssumptions) {m : ℕ} (hm : 1 ≤ m) (Φ : List ℕ → ℝ) :
    stepMean m (fun l => 1 - Φ l) = 1 - stepMean m Φ := by
  have h := w.mean_one hm
  unfold stepMean at h ⊢
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib] at h ⊢
  linear_combination h

/-- Nonnegative one-step means of nonnegative functionals. -/
theorem stepMean_nonneg (w : WeightAssumptions) {m : ℕ} (hm : 1 ≤ m) {Φ : List ℕ → ℝ}
    (h : ∀ l, 0 ≤ Φ l) : 0 ≤ stepMean m Φ := by
  have h0 : stepMean m (fun _ => 0) = 0 := by simp [stepMean]
  rw [← h0]
  exact stepMean_mono w hm h

/-- A product of numbers in `[0,1]` is at most one. -/
private theorem prod_le_one_of_mem_Icc {ι : Type*} (G : ι → ℝ)
    (hG : ∀ x, G x ∈ Set.Icc (0 : ℝ) 1) (l : List ι) : (l.map G).prod ≤ 1 := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [List.map_cons, List.prod_cons]
    have ht0 : 0 ≤ (l.map G).prod :=
      List.prod_nonneg fun z hz => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
        exact (hG u).1
    simpa using mul_le_mul (hG y).2 ih ht0 zero_le_one

/-- The elementary product-to-sum comparison for factors in `[0,1]`. -/
theorem one_sub_prod_le_sum {ι : Type*} (G : ι → ℝ) (hG : ∀ x, G x ∈ Set.Icc (0 : ℝ) 1)
    (l : List ι) : 1 - (l.map G).prod ≤ (l.map fun x => 1 - G x).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have hx := hG x
    have hp0 : 0 ≤ (l.map G).prod :=
      List.prod_nonneg fun z hz => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
        exact (hG y).1
    have hp1 : (l.map G).prod ≤ 1 := prod_le_one_of_mem_Icc G hG l
    have hmul := mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hp1)
    linarith

end HeightTail
end PlanarMapsGrowthFragmentations
