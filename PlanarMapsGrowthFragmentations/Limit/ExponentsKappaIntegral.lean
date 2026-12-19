/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.ExponentsKappaBounds

/-!
# Integration by parts for the `κ` integral

The two improper integrations by parts that evaluate the symmetric integral.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology intervalIntegral
open scoped ENNReal NNReal Topology

namespace PlanarMapsGrowthFragmentations.K2

lemma continuousOn_kappaC2 (q : ℝ) : ContinuousOn (fun x =>
    4 * q / 3 * (kappaT0 x * kappaT' q x / √(kappaZ x))) (Ioo (0 : ℝ) 1) := by
  apply continuousOn_of_forall_continuousAt
  intro x hx
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have hz := kappaZ_pos hx0 hx.2
  have hs : √(kappaZ x) ≠ 0 := (Real.sqrt_pos.2 hz).ne'
  have hzc : ContinuousAt kappaZ x := kappaZ_continuous.continuousAt
  have h1p : x ≠ 0 ∨ 0 ≤ q - 1 := Or.inl hx0.ne'
  have h2p : 1 - x ≠ 0 ∨ 0 ≤ q - 1 := Or.inl hx1.ne'
  have h3p : x ≠ 0 ∨ 0 ≤ q - 2 := Or.inl hx0.ne'
  have h4p : 1 - x ≠ 0 ∨ 0 ≤ q - 2 := Or.inl hx1.ne'
  unfold kappaT' kappaH kappaH' kappaT0 kappaN
  fun_prop

lemma kappaC2_bound {q x : ℝ} (hq : 3 / 2 < q) (hx : 0 < x)
    (hx1 : x ≤ 1 / 2) (hxq : x ≤ 1 / (2 * (q - 1))) :
    ‖4 * q / 3 * (kappaT0 x * kappaT' q x / √(kappaZ x))‖ ≤
      (8 * q / 3 * (14 * (1 + (4 * (q - 1) + 2)) + 3 * (q - 1) +
        3 * ((q - 1) * (1 + (1 / 2 : ℝ) ^ (q - 2)) + 2))) *
        (x ^ (q - 5 / 2) + x ^ (-1 / 2 : ℝ)) := by
  have hq1 : 1 < q := by linarith
  have hH := abs_kappaH_le hq1 hx hx1 hxq
  have hH' := kappaH'_abs_le hq1 hx hx1
  have ht := kappaT0_abs_le hx.le (by linarith)
  have hn := kappaN_bounds hx.le hx1
  have hN : 0 ≤ kappaN x := by linarith [hn.1]
  have h1 : |kappaT0 x * kappaH q x * kappaN x| ≤
      3 * (x ^ (q - 1) + (4 * (q - 1) + 2) * x) := kappaT_abs_est hq1 hx hx1 hxq
  have h2 : |(kappaT0 x) ^ 2 * kappaH' q x * kappaN x| ≤
      3 * ((q - 1) * x ^ (q - 2) + ((q - 1) * (1 + (1 / 2 : ℝ) ^ (q - 2)) + 2)) := by
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hN]
    have ht2 : |(kappaT0 x)| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (kappaT0 x)]
    have hmul := mul_le_mul ht2 hH' (by positivity) (by positivity)
    calc
      |(kappaT0 x)| ^ 2 * |kappaH' q x| * kappaN x ≤
          (1 * ((q - 1) * x ^ (q - 2) + ((q - 1) * (1 + (1 / 2 : ℝ) ^ (q - 2)) + 2))) * 3 :=
        mul_le_mul hmul hn.2 (by positivity) (by positivity)
      _ = 3 * ((q - 1) * x ^ (q - 2) + ((q - 1) * (1 + (1 / 2 : ℝ) ^ (q - 2)) + 2)) := by ring
  have h3 : |8 * (kappaT0 x) ^ 3 * kappaH q x| ≤
      8 * (x ^ (q - 1) + (4 * (q - 1) + 2) * x) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_pow]
    have ht3 : |(kappaT0 x)| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) ht
    have hm := mul_le_mul ht3 hH (by positivity) (by positivity)
    calc
      8 * |(kappaT0 x)| ^ 3 * |kappaH q x| ≤ 8 * (1 * (x ^ (q - 1) + (4 * (q - 1) + 2) * x)) := by
        convert mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 8) using 1 ; ring
      _ = 8 * (x ^ (q - 1) + (4 * (q - 1) + 2) * x) := by ring
  have hnum : |kappaT0 x * kappaT' q x| ≤
      14 * (x ^ (q - 1) + (4 * (q - 1) + 2) * x) +
        3 * ((q - 1) * x ^ (q - 2) + ((q - 1) * (1 + (1 / 2 : ℝ) ^ (q - 2)) + 2)) := by
    unfold kappaT'
    rw [show kappaT0 x * (2 * kappaH q x * kappaN x + kappaT0 x * kappaH' q x * kappaN x -
        8 * kappaT0 x ^ 2 * kappaH q x) =
      2 * (kappaT0 x * kappaH q x * kappaN x) +
        (kappaT0 x) ^ 2 * kappaH' q x * kappaN x - 8 * (kappaT0 x) ^ 3 * kappaH q x by ring]
    calc
      |2 * (kappaT0 x * kappaH q x * kappaN x) + (kappaT0 x) ^ 2 * kappaH' q x * kappaN x -
          8 * (kappaT0 x) ^ 3 * kappaH q x| ≤
          |2 * (kappaT0 x * kappaH q x * kappaN x)| +
          |(kappaT0 x) ^ 2 * kappaH' q x * kappaN x| + |8 * (kappaT0 x) ^ 3 * kappaH q x| := by
        exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ 2 * (3 * (x ^ (q - 1) + (4 * (q - 1) + 2) * x)) +
          3 * ((q - 1) * x ^ (q - 2) + ((q - 1) * (1 + (1 / 2 : ℝ) ^ (q - 2)) + 2)) +
          8 * (x ^ (q - 1) + (4 * (q - 1) + 2) * x) := by
        have h1' : |2 * (kappaT0 x * kappaH q x * kappaN x)| ≤
            2 * (3 * (x ^ (q - 1) + (4 * (q - 1) + 2) * x)) := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact mul_le_mul_of_nonneg_left h1 (by norm_num)
        exact add_le_add (add_le_add h1' h2) h3
      _ = 14 * (x ^ (q - 1) + (4 * (q - 1) + 2) * x) +
          3 * ((q - 1) * x ^ (q - 2) + ((q - 1) * (1 + (1 / 2 : ℝ) ^ (q - 2)) + 2)) := by ring
  have hz := kappaZ_pos hx (by linarith)
  have hi := inv_sqrt_kappaZ_le hx hx1
  simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 4 * q / 3),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    4 * q / 3 * (|kappaT0 x| * |kappaT' q x| / √(kappaZ x)) =
        4 * q / 3 * (|kappaT0 x * kappaT' q x| * (√(kappaZ x))⁻¹) := by
      simp only [abs_mul, div_eq_mul_inv]
    _ ≤
        4 * q / 3 * (14 * (x ^ (q - 1) + (4 * (q - 1) + 2) * x) +
          3 * ((q - 1) * x ^ (q - 2) + ((q - 1) * (1 + (1 / 2 : ℝ) ^ (q - 2)) + 2))) *
          (2 * x ^ (-1 / 2 : ℝ)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul hnum hi (by positivity) (by positivity))
        (by positivity) |>.trans_eq (by ring)
    _ = 8 * q / 3 * (14 * (x ^ (q - 3 / 2) + (4 * (q - 1) + 2) * x ^ (1 / 2 : ℝ)) +
          3 * ((q - 1) * x ^ (q - 5 / 2) +
            ((q - 1) * (1 + (1 / 2 : ℝ) ^ (q - 2)) + 2) * x ^ (-1 / 2 : ℝ))) := by
      have hpow := rpow_mul_neg_half (r := -1 + q) hx
      have hpow2 := rpow_mul_neg_half (r := q - 2) hx
      have hone := rpow_one_mul_neg_half hx
      ring_nf at hpow hpow2 hone ⊢
      linear_combination (112 * q / 3) * hpow +
        (112 * q / 3 * (4 * (q - 1) + 2)) * hone + (8 * q * (q - 1)) * hpow2
    _ ≤ (8 * q / 3) * (14 * ((1 + (4 * (q - 1) + 2)) *
          (x ^ (q - 5 / 2) + x ^ (-1 / 2 : ℝ))) +
          (3 * (q - 1) + 3 * ((q - 1) * (1 + (1 / 2 : ℝ) ^ (q - 2)) + 2)) *
          (x ^ (q - 5 / 2) + x ^ (-1 / 2 : ℝ))) := by
      have he1 : x ^ (q - 3 / 2) ≤ x ^ (q - 5 / 2) :=
        Real.rpow_le_rpow_of_exponent_ge hx (by linarith) (by linarith)
      have he2 : x ^ (1 / 2 : ℝ) ≤ x ^ (-1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hx (by linarith) (by norm_num)
      have hX : 0 ≤ x ^ (q - 5 / 2) := Real.rpow_nonneg hx.le _
      have hY : 0 ≤ x ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hx.le _
      have hC : 0 ≤ 4 * (q - 1) + 2 := by linarith
      have hfirst : x ^ (q - 3 / 2) + (4 * (q - 1) + 2) * x ^ (1 / 2 : ℝ) ≤
          (1 + (4 * (q - 1) + 2)) * (x ^ (q - 5 / 2) + x ^ (-1 / 2 : ℝ)) := by
        nlinarith [he1, he2, mul_nonneg hC hX, mul_nonneg hC hY]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hfirst (by norm_num)
      · have hr : 0 ≤ q - 1 := by linarith
        have hD : 0 ≤ (q - 1) * (1 + (1 / 2 : ℝ) ^ (q - 2)) + 2 := by positivity
        have hsecond : (q - 1) * x ^ (q - 5 / 2) +
            ((q - 1) * (1 + (1 / 2 : ℝ) ^ (q - 2)) + 2) * x ^ (-1 / 2 : ℝ) ≤
            ((q - 1) + ((q - 1) * (1 + (1 / 2 : ℝ) ^ (q - 2)) + 2)) *
              (x ^ (q - 5 / 2) + x ^ (-1 / 2 : ℝ)) := by
          nlinarith [mul_nonneg hr hY, mul_nonneg hD hX]
        convert mul_le_mul_of_nonneg_left hsecond (show 0 ≤ (3 : ℝ) by norm_num) using 1 ; ring
    _ = (8 * q / 3 * (14 * (1 + (4 * (q - 1) + 2)) + 3 * (q - 1) +
          3 * ((q - 1) * (1 + (1 / 2 : ℝ) ^ (q - 2)) + 2))) *
          (x ^ (q - 5 / 2) + x ^ (-1 / 2 : ℝ)) := by ring

lemma intervalIntegrable_kappaC2 {q : ℝ} (hq : 3 / 2 < q) :
    IntervalIntegrable (fun x => 4 * q / 3 * (kappaT0 x * kappaT' q x / √(kappaZ x)))
      volume 0 1 := by
  let a := min (1 / 2 : ℝ) (1 / (2 * (q - 1)))
  have hq1 : 1 < q := by linarith
  have ha : 0 < a := by apply lt_min (by norm_num); positivity
  have ha12 : a ≤ 1 / 2 := min_le_left _ _
  apply intervalIntegrable_of_symm_local ha ha12 (continuousOn_kappaC2 q) (kappaC2_symm q)
  apply intervalIntegrable_left_of_bound hq ha (by positivity : 0 ≤
    8 * q / 3 * (14 * (1 + (4 * (q - 1) + 2)) + 3 * (q - 1) +
      3 * ((q - 1) * (1 + (1 / 2 : ℝ) ^ (q - 2)) + 2)))
  · apply (continuousOn_kappaC2 q).mono
    intro x hx
    exact ⟨hx.1, lt_of_le_of_lt (hx.2.trans ha12) (by norm_num)⟩
  · intro x hx
    apply kappaC2_bound hq hx.1 (hx.2.trans ha12)
    exact hx.2.trans (min_le_right _ _)

lemma intervalIntegrable_kappaTW1' {q : ℝ} (hq : 3 / 2 < q) :
    IntervalIntegrable (fun x => kappaT q x * kappaZ x ^ (-3 / 2 : ℝ)) volume 0 1 := by
  have h := (intervalIntegrable_kappaC1 hq).const_mul (3 / (2 * q))
  apply h.congr_ae
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  field_simp

lemma integral_kappaSym_add_C1 {q : ℝ} (hq : 3 / 2 < q) :
    ∫ x in (0 : ℝ)..1, kappaSym q x +
      2 * q / 3 * (kappaT q x * kappaZ x ^ (-3 / 2 : ℝ)) = 0 := by
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun x => kappaNum q x * kappaW0 x)
      (kappaSym q x + 2 * q / 3 * (kappaT q x * kappaZ x ^ (-3 / 2 : ℝ))) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have h := (hasDerivAt_kappaNum (q := q) hx0 hx.2).mul (hasDerivAt_kappaW0 hx0 hx.2)
    convert h using 1
    change kappaNum q x * kappaZ x ^ (-5 / 2 : ℝ) +
      2 * q / 3 * (kappaT q x * kappaZ x ^ (-3 / 2 : ℝ)) =
      q * kappaH q x * kappaW0 x + kappaNum q x * kappaZ x ^ (-5 / 2 : ℝ)
    rw [first_correction_identity q x (kappaZ_pos hx0 hx.2)]
    ring
  have hint := (intervalIntegrable_kappaSym hq).add (intervalIntegrable_kappaC1 hq)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (a := (0 : ℝ)) (b := 1)
    (f := fun x => kappaNum q x * kappaW0 x)
    (f' := fun x => kappaSym q x + 2 * q / 3 * (kappaT q x * kappaZ x ^ (-3 / 2 : ℝ)))
    (fa := 0) (fb := 0) (by norm_num) hderiv hint (tendsto_kappaNum_W0_left (by linarith))
    (tendsto_kappaNum_W0_right (by linarith)) |>.trans (by norm_num : (0 : ℝ) - 0 = 0)

lemma integral_kappaC2_add_TW1' {q : ℝ} (hq : 3 / 2 < q) :
    3 / (2 * q) * (∫ x in (0 : ℝ)..1, (4 * q / 3 *
      (kappaT0 x * kappaT' q x / √(kappaZ x)))) +
      ∫ x in (0 : ℝ)..1, (kappaT q x * kappaZ x ^ (-3 / 2 : ℝ)) = 0 := by
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun x => kappaT q x * kappaW1 x)
      (3 / (2 * q) * (4 * q / 3 * (kappaT0 x * kappaT' q x / √(kappaZ x))) +
        kappaT q x * kappaZ x ^ (-3 / 2 : ℝ)) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have h := (hasDerivAt_kappaT (q := q) hx0 hx.2).mul (hasDerivAt_kappaW1 hx0 hx.2)
    convert h using 1
    unfold kappaW1
    field_simp
    ring
  have hint := (intervalIntegrable_kappaC2 hq).const_mul (3 / (2 * q)) |>.add
    (intervalIntegrable_kappaTW1' hq)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (a := (0 : ℝ)) (b := 1) (f := fun x => kappaT q x * kappaW1 x)
    (f' := fun x => 3 / (2 * q) * (4 * q / 3 * (kappaT0 x * kappaT' q x / √(kappaZ x))) +
      kappaT q x * kappaZ x ^ (-3 / 2 : ℝ))
    (fa := 0) (fb := 0) (by norm_num) hderiv hint (tendsto_kappaT_W1_left (by linarith))
    (tendsto_kappaT_W1_right (by linarith)) |>.trans (by norm_num : (0 : ℝ) - 0 = 0)
  rw [intervalIntegral.integral_add ((intervalIntegrable_kappaC2 hq).const_mul _)
    (intervalIntegrable_kappaTW1' hq), intervalIntegral.integral_const_mul] at h
  exact h

lemma integral_kappaSym_eq_C2 {q : ℝ} (hq : 3 / 2 < q) :
    ∫ x in (0 : ℝ)..1, kappaSym q x =
      ∫ x in (0 : ℝ)..1, (4 * q / 3 * (kappaT0 x * kappaT' q x / √(kappaZ x))) := by
  have h1 := integral_kappaSym_add_C1 hq
  have h2 := integral_kappaC2_add_TW1' hq
  rw [intervalIntegral.integral_add (intervalIntegrable_kappaSym hq)
    (intervalIntegrable_kappaC1 hq), intervalIntegral.integral_const_mul] at h1
  let A := ∫ x in (0 : ℝ)..1, (4 * q / 3 * (kappaT0 x * kappaT' q x / √(kappaZ x)))
  let B := ∫ x in (0 : ℝ)..1, (kappaT q x * kappaZ x ^ (-3 / 2 : ℝ))
  have hq0 : q ≠ 0 := by linarith
  have h2' : A + 2 * q / 3 * B = 0 := by
    calc
      A + 2 * q / 3 * B = 2 * q / 3 * (3 / (2 * q) * A + B) := by
        field_simp [hq0]
      _ = 0 := by simpa only [mul_zero, A, B] using congrArg (fun r : ℝ => 2 * q / 3 * r) h2
  dsimp only [B] at h2'
  change (∫ x in (0 : ℝ)..1, kappaSym q x) = A
  apply sub_eq_zero.mp
  linear_combination h1 - h2'

end PlanarMapsGrowthFragmentations.K2
