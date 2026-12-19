/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.Lemma25TrialsBounds

/-!
# A quantitative horizon for the daughter-producing walk trial
-/

@[expose] public section

open scoped BigOperators Classical Real

namespace PlanarMapsGrowthFragmentations
namespace LemmaH2

open Lemma25Node

private theorem daughter_success_le_one {p : ℕ} (hp : 1 ≤ p) (n z : ℕ) :
    (daughterTrial p).success n z ≤ 1 := by
  let R := daughterTrial p
  have hjump (z : ℕ) : R.jumpSuccess z ≤ walkTail p := by
    have hsplit := Finset.sum_range_add_sum_Ico spineDown (show p ≤ 2 * p + 1 by omega)
    have hleft := walkTail_mass hp
    have hright := walkTail_mass (show 1 ≤ 2 * p + 1 by omega)
    change 2 * ∑ k ∈ Finset.Ico p (2 * p + 1), spineDown k ≤ walkTail p
    have hnon := (walkTail_pos (2 * p + 1)).le
    linarith
  change R.success n z ≤ 1
  induction n generalizing z with
  | zero =>
    simp only [WalkTrial.success]
    change (if R.live z then (0 : ℝ) else 0) ≤ 1
    simp
  | succ n ih =>
    by_cases hz : R.live z
    · simp only [WalkTrial.success, ite_eq_left hz]
      have h := R.continuation_mono ih z
      rw [R.continuation_const (z := z) hp] at h
      change _ ≤ 1 - walkTail p at h
      linarith [hjump z]
    · simp only [WalkTrial.success, ite_eq_right hz]
      exact zero_le_one

private theorem daughter_truncate {p : ℕ} (hp : 1 ≤ p) (m n z : ℕ) :
    (daughterTrial p).success m z ≤
      (daughterTrial p).success n z + (1 - walkTail p) ^ n := by
  let R := daughterTrial p
  have hθ : 0 ≤ 1 - walkTail p := sub_nonneg.mpr (walkTail_le_one hp)
  have hnon (n z : ℕ) : 0 ≤ R.success n z := by
    induction n generalizing z with
    | zero =>
      simp only [WalkTrial.success]
      change 0 ≤ if R.live z then (0 : ℝ) else 0
      simp
    | succ n ih =>
      change 0 ≤ if R.live z then R.jumpSuccess z + R.continuation (R.success n) z else 0
      split
      · exact add_nonneg
          (mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => spineDown_nonneg k))
          (by
            have h := R.continuation_mono ih z
            simpa [WalkTrial.continuation] using h)
      · exact le_rfl
  change R.success m z ≤ R.success n z + (1 - walkTail p) ^ n
  induction n generalizing m z with
  | zero => simpa only [pow_zero] using
      (daughter_success_le_one hp m z).trans (le_add_of_nonneg_left (hnon 0 z))
  | succ n ih =>
    cases m with
    | zero =>
      have hzero : R.success 0 z = 0 := by
        simp only [WalkTrial.success]
        change (if R.live z then (0 : ℝ) else 0) = 0
        simp
      rw [hzero]
      exact add_nonneg (hnon _ _) (pow_nonneg hθ _)
    | succ m =>
      by_cases hz : R.live z
      · simp only [WalkTrial.success, ite_eq_left hz]
        have h := R.continuation_mono (ih m) z
        rw [R.continuation_add_const, R.continuation_const (z := z) hp] at h
        change _ ≤ _ + (1 - walkTail p) * (1 - walkTail p) ^ n at h
        rw [pow_succ']
        linarith
      · simp only [WalkTrial.success, ite_eq_right hz]
        exact le_add_of_nonneg_right (pow_nonneg hθ _)

private theorem power_le_one_sixteenth {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) :
    (1 - q) ^ (⌈16 / q⌉₊ : ℕ) ≤ 1 / 16 := by
  let n : ℕ := ⌈16 / q⌉₊
  have hn : 16 ≤ q * n := by
    rw [mul_comm, ← div_le_iff₀ hq]
    exact Nat.le_ceil _
  calc
    _ ≤ Real.exp (-q) ^ n := pow_le_pow_left₀ (sub_nonneg.mpr hq₁)
      (Real.one_sub_le_exp_neg q) _
    _ = Real.exp (-(q * n)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ 1 / 16 := by
      rw [Real.exp_neg, inv_eq_one_div]
      apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 16)
      linarith [Real.add_one_le_exp (q * n)]

/-- A fixed power of the missing continuation mass controls the required walk horizon. -/
theorem daughter_walk_horizon {p : ℕ} (hp : 1 ≤ p) :
    (1 / 16 : ℝ) ≤ (daughterTrial p).success ⌈16 / walkTail p⌉₊ (32 * p) := by
  obtain ⟨m, hm⟩ := daughterTrial_success hp
  have h := daughter_truncate hp m ⌈16 / walkTail p⌉₊ (32 * p)
  linarith [power_le_one_sixteenth (walkTail_pos p) (walkTail_le_one hp)]

/-- The quantitative horizon in the daughter walk trial is of order `p ^ (3 / 2)`. -/
theorem daughter_walk_horizon_le :
    ∃ K : ℝ, 0 < K ∧ ∀ p : ℕ, 1 ≤ p →
      (⌈16 / walkTail p⌉₊ : ℝ) ≤ K * (p : ℝ) ^ (3 / 2 : ℝ) := by
  obtain ⟨c, hc, _, _, hZ⟩ := K1Weights.Z_bounds partitionFunction
  let A : ℝ := (2 : ℝ) ^ (3 / 2 : ℝ) / c
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A + 1, by positivity, fun p hp => ?_⟩
  let x : ℝ := (p : ℝ) + 1
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hx : 0 < x := by dsimp [x]; positivity
  have htail : 16 * c / x ^ (3 / 2 : ℝ) ≤ walkTail p := by
    have hl := (hZ (p + 1) (Nat.succ_pos p)).1
    have he : x * x ^ (-(5 / 2) : ℝ) = (x ^ (3 / 2 : ℝ))⁻¹ := by
      conv_lhs => arg 1; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx, ← Real.rpow_neg hx.le]
      norm_num
    have hdiv : c * 12 * x ^ (-(5 / 2) : ℝ) ≤ Z (p + 1) / 12 ^ p := by
      apply (le_div_iff₀ (by positivity)).mpr
      rw [pow_succ] at hl
      push_cast at hl
      exact (le_of_eq (by dsimp [x]; ring)).trans hl
    calc
      _ = (4 / 3) * x * (c * 12 * x ^ (-(5 / 2) : ℝ)) := by
        calc
          _ = 16 * c * (x * x ^ (-(5 / 2) : ℝ)) := by rw [he, div_eq_mul_inv]
          _ = _ := by ring
      _ ≤ walkTail p := mul_le_mul_of_nonneg_left hdiv (by positivity)
  have ht : 16 / walkTail p ≤ A * (p : ℝ) ^ (3 / 2 : ℝ) := by
    calc
      _ ≤ 16 / (16 * c / x ^ (3 / 2 : ℝ)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) htail
      _ = x ^ (3 / 2 : ℝ) / c := by field_simp
      _ ≤ (2 * (p : ℝ)) ^ (3 / 2 : ℝ) / c := by
        gcongr
        dsimp [x]
        linarith
      _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity), div_mul_eq_mul_div]
  refine (Nat.ceil_lt_add_one (div_nonneg (by norm_num) (walkTail_pos p).le)).le.trans ?_
  have hpow : 1 ≤ (p : ℝ) ^ (3 / 2 : ℝ) := Real.one_le_rpow hp' (by norm_num)
  rw [add_mul, one_mul]
  exact add_le_add ht hpow

/-- The daughter walk with its successful endpoints weighted by the spine harmonic function.
A reference perimeter `z` denotes actual perimeter `b + z`. -/
noncomputable def daughterEndpointMass (p b : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, z =>
    if (daughterTrial p).live z then
      2 * ∑ k ∈ Finset.Ico p (2 * p + 1), spineDown k * spineWeight (b + (z - k))
      + (daughterTrial p).continuation (daughterEndpointMass p b n) z
    else 0

/-- Dividing the endpoint-weighted walk mass by the current harmonic function gives the
trial mass in the transformed chain. -/
noncomputable def daughterSpineSuccess (p b n z : ℕ) : ℝ :=
  daughterEndpointMass p b n z / spineWeight (b + z)

/-- In a live state, the normalized mass recurs with the transformed creation and split
weights. The sum over winning jumps counts both orientations. -/
theorem daughterSpineSuccess_succ {p b n z : ℕ} (hz : (daughterTrial p).live z)
    (hstart : 1 ≤ b + z)
    (hcontinue : ∀ k < p, 1 ≤ b + (z - k)) :
    daughterSpineSuccess p b (n + 1) z =
      (2 * ∑ k ∈ Finset.Ico p (2 * p + 1),
        spineDown k * (spineWeight (b + (z - k)) / spineWeight (b + z))) +
      ((1 / √3) * (spineWeight (b + (z + 1)) / spineWeight (b + z)) *
          daughterSpineSuccess p b n (z + 1) +
        2 * ∑ k ∈ Finset.range p,
          spineDown k * (spineWeight (b + (z - k)) / spineWeight (b + z)) *
            daughterSpineSuccess p b n (z - k)) := by
  have hn := (spineWeight_pos hstart).ne'
  simp only [daughterSpineSuccess]
  rw [daughterEndpointMass, ite_eq_left hz]
  change (_ + ((1 / √3) * daughterEndpointMass p b n (z + 1) +
    2 * ∑ k ∈ Finset.range p, spineDown k * daughterEndpointMass p b n (z - k))) /
      spineWeight (b + z) = _
  rw [add_div, add_div]
  congr 1
  · rw [mul_div_assoc, Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_div_assoc]
  · congr 1
    · have hpos : 1 ≤ b + (z + 1) := by omega
      field_simp [hn, (spineWeight_pos hpos).ne']
    · rw [mul_div_assoc, Finset.sum_div]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      field_simp [hn, (spineWeight_pos (hcontinue k (Finset.mem_range.mp hk))).ne']

private theorem daughter_endpoint_mass_ge {p b : ℕ} {a : ℝ}
    (hweight : ∀ z, (daughterTrial p).live z → ∀ k ∈ Finset.Ico p (2 * p + 1),
      a ≤ spineWeight (b + (z - k))) (n z : ℕ) :
    a * (daughterTrial p).success n z ≤ daughterEndpointMass p b n z := by
  let R := daughterTrial p
  change a * R.success n z ≤ _
  induction n generalizing z with
  | zero =>
    simp only [WalkTrial.success, daughterEndpointMass]
    change a * (if R.live z then (0 : ℝ) else 0) ≤ 0
    simp
  | succ n ih =>
    by_cases hd : (daughterTrial p).live z
    · have hz : R.live z := hd
      simp only [WalkTrial.success, daughterEndpointMass, ite_eq_left hz, ite_eq_left hd,
        mul_add]
      apply add_le_add
      · change a * (2 * ∑ k ∈ Finset.Ico p (2 * p + 1), spineDown k) ≤ _
        rw [mul_left_comm a 2, Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum
        intro k hk
        rw [mul_comm a]
        exact mul_le_mul_of_nonneg_left (hweight z hz k hk) (spineDown_nonneg k)
      · rw [mul_comm a, ← R.continuation_scale]
        exact R.continuation_mono (fun j => by simpa only [mul_comm a] using ih j) z
    · have hz : ¬R.live z := hd
      simp only [WalkTrial.success, daughterEndpointMass, ite_eq_right hz, ite_eq_right hd]
      change a * 0 ≤ 0
      simp

/-- On the translated live band, the exact change of weights preserves a uniform positive
daughter-trial mass within order `p ^ (3 / 2)` steps, for every offset. -/
theorem daughter_spine_horizon :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ p : ℕ, 1 ≤ p → ∃ n : ℕ,
      (n : ℝ) ≤ K * (p : ℝ) ^ (3 / 2 : ℝ) ∧
        ∀ b : ℕ, ε ≤ daughterSpineSuccess p b n (32 * p) := by
  obtain ⟨K, hK, hhorizon⟩ := daughter_walk_horizon_le
  obtain ⟨c, C, hc, hC, hW⟩ := spineWeight_comparison
  refine ⟨c / (32 * C), K, by positivity, hK, fun p hp => ?_⟩
  let n : ℕ := ⌈16 / walkTail p⌉₊
  refine ⟨n, hhorizon p hp, fun b => ?_⟩
  let u := b + 32 * p
  let a := c * √(u : ℝ) / 2
  have hu : 1 ≤ u := by dsimp [u]; omega
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hw z (hz : (daughterTrial p).live z) k (hk : k ∈ Finset.Ico p (2 * p + 1)) :
      a ≤ spineWeight (b + (z - k)) := by
    change 18 * p < z ∧ z < 46 * p at hz
    obtain ⟨_, hk⟩ := Finset.mem_Ico.mp hk
    have hpos : 1 ≤ b + (z - k) := by omega
    have hle : u ≤ 4 * (b + (z - k)) := by dsimp [u]; omega
    have hlarge := Real.sqrt_le_sqrt (show (u : ℝ) ≤ 4 * (↑(b + (z - k)) : ℝ) by
      exact_mod_cast hle)
    have hsqrt : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt] at hlarge
    refine le_trans ?_ (hW _ hpos).1
    dsimp [a]
    nlinarith [mul_le_mul_of_nonneg_left hlarge hc.le]
  have hmass := (mul_le_mul_of_nonneg_left (daughter_walk_horizon hp) ha).trans
    (daughter_endpoint_mass_ge hw n (32 * p))
  change c / (32 * C) ≤ daughterEndpointMass p b n (32 * p) / spineWeight u
  apply (le_div_iff₀ (spineWeight_pos hu)).mpr
  calc
    _ ≤ (c / (32 * C)) * (C * √(u : ℝ)) :=
      mul_le_mul_of_nonneg_left (hW u hu).2 (by positivity)
    _ = a * (1 / 16) := by dsimp [a]; field_simp; norm_num
    _ ≤ _ := hmass

end LemmaH2
end PlanarMapsGrowthFragmentations
