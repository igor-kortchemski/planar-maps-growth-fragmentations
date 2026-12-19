/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PlanarMapsGrowthFragmentations.Limit.Exponents

/-!
# Evaluation of the drift integral

An explicit rational–arctangent primitive evaluates the logarithmic integral against `nu`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology intervalIntegral
open scoped ENNReal NNReal Topology

namespace PlanarMapsGrowthFragmentations.K2
noncomputable def driftF (u : ℝ) : ℝ := u ^ 2 / (1 + u ^ 2) - Real.log (1 + u ^ 2)
noncomputable def driftV (u : ℝ) : ℝ := 2 * (-1 / (3 * u ^ 3) - 3 / u + 3 * u + u ^ 3 / 3)
noncomputable def driftG (u : ℝ) : ℝ :=
  4 / 3 * (u ^ 3 / 3 + 7 * u - 16 * Real.arctan u + 8 * u / (1 + u ^ 2))
noncomputable def driftT (u : ℝ) : ℝ := driftF u * driftV u + driftG u

lemma hasDerivAt_driftF (u : ℝ) :
    HasDerivAt driftF (-2 * u ^ 3 / (1 + u ^ 2) ^ 2) u := by
  have hu : (1 : ℝ) + u ^ 2 ≠ 0 := by positivity
  have h₁ := ((hasDerivAt_id u).pow 2).div ((hasDerivAt_const u 1).add
    ((hasDerivAt_id u).pow 2)) hu
  have h₂ := ((hasDerivAt_const u 1).add ((hasDerivAt_id u).pow 2)).log hu
  unfold driftF
  convert h₁.sub h₂ using 1
  · funext y
    simp [id_eq]
  · simp only [id_eq, Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub,
      mul_one, zero_add]
    field_simp
    ring

lemma hasDerivAt_driftV {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt driftV (2 * (1 + u ^ 2) ^ 3 / u ^ 4) u := by
  have hu3 : (3 : ℝ) * u ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hu)
  have h₁ := ((hasDerivAt_const u (-1)).div
    ((hasDerivAt_const u 3).mul ((hasDerivAt_id u).pow 3)) hu3)
  have h₂ := ((hasDerivAt_const u 3).div (hasDerivAt_id u) hu)
  have h₃ := (hasDerivAt_const u 3).mul (hasDerivAt_id u)
  have h₄ := ((hasDerivAt_id u).pow 3).div_const 3
  unfold driftV
  convert ((h₁.sub h₂).add h₃ |>.add h₄).const_mul 2 using 1 <;>
    simp only [id_eq, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply,
    Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, mul_one, zero_mul, zero_add] ;
    field_simp ; ring

lemma hasDerivAt_driftG (u : ℝ) :
    HasDerivAt driftG (4 / 3 * (u ^ 2 + 7 - 16 / (1 + u ^ 2) +
      8 * (1 - u ^ 2) / (1 + u ^ 2) ^ 2)) u := by
  have hu : (1 : ℝ) + u ^ 2 ≠ 0 := by positivity
  have h₁ := ((hasDerivAt_id u).pow 3).div_const 3
  have h₂ := (hasDerivAt_const u 7).mul (hasDerivAt_id u)
  have h₃ := (hasDerivAt_const u 16).mul (Real.hasDerivAt_arctan u)
  have h₄ := (hasDerivAt_const u 8).mul ((hasDerivAt_id u).div
    ((hasDerivAt_const u 1).add ((hasDerivAt_id u).pow 2)) hu)
  unfold driftG
  convert (h₁.add h₂ |>.sub h₃ |>.add h₄).const_mul (4 / 3) using 1 <;>
    simp only [id_eq, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply,
    Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, one_mul, mul_one,
    zero_mul, zero_add] <;> field_simp <;> ring

lemma hasDerivAt_driftT {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt driftT (2 * driftF u * (1 + u ^ 2) ^ 3 / u ^ 4) u := by
  have h := (hasDerivAt_driftF u).mul (hasDerivAt_driftV hu) |>.add (hasDerivAt_driftG u)
  unfold driftT
  convert h using 1
  unfold driftF driftV
  field_simp [hu]
  ring

lemma driftT_one : driftT 1 = 8 / 9 * (17 - 6 * Real.pi) := by
  unfold driftT driftF driftV driftG
  rw [Real.arctan_one]
  ring


end PlanarMapsGrowthFragmentations.K2

namespace PlanarMapsGrowthFragmentations.K2

noncomputable def uCoord (x : ℝ) : ℝ := √((1 - x) / x)

lemma uCoord_pos {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : 0 < uCoord x := by
  unfold uCoord
  exact Real.sqrt_pos.2 (div_pos (by linarith) hx)

lemma uCoord_sq {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    (uCoord x) ^ 2 = (1 - x) / x := by
  unfold uCoord
  exact Real.sq_sqrt (div_nonneg (by linarith) hx.le)

lemma hasDerivAt_uCoord {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    HasDerivAt uCoord ((-1 / x ^ 2) / (2 * uCoord x)) x := by
  have hratio : HasDerivAt (fun x : ℝ => (1 - x) / x) (-1 / x ^ 2) x := by
    convert ((hasDerivAt_const x 1).sub (hasDerivAt_id x)).div (hasDerivAt_id x) hx.ne' using 1
    · funext y
      rfl
    · simp only [id_eq, Pi.sub_apply]
      field_simp
      ring
  unfold uCoord
  convert hratio.sqrt (by positivity : (1 - x) / x ≠ 0) using 1

lemma one_add_uCoord_sq {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    1 + (uCoord x) ^ 2 = 1 / x := by
  rw [uCoord_sq hx hx1]
  field_simp
  ring

lemma one_sub_eq_uCoord {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    1 - x = (uCoord x) ^ 2 / (1 + (uCoord x) ^ 2) := by
  rw [one_add_uCoord_sq hx hx1, uCoord_sq hx hx1]
  field_simp

lemma driftF_uCoord {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    driftF (uCoord x) = 1 - x + Real.log x := by
  unfold driftF
  rw [show (uCoord x) ^ 2 / (1 + (uCoord x) ^ 2) = 1 - x by
    rw [← one_sub_eq_uCoord hx hx1]]
  rw [one_add_uCoord_sq hx hx1, Real.log_div (by norm_num) hx.ne', Real.log_one, zero_sub]
  ring

lemma rpow_neg_five_halves {z : ℝ} (hz : 0 < z) :
    z ^ (-5 / 2 : ℝ) = (z ^ 2 * √z)⁻¹ := by
  rw [show -5 / 2 = -(2 + 1 / 2 : ℝ) by norm_num, Real.rpow_neg hz.le,
    Real.rpow_add hz]
  simp only [Real.rpow_two, Real.sqrt_eq_rpow]

lemma weight_uCoord {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    (x * (1 - x)) ^ (-5 / 2 : ℝ) =
      (1 + (uCoord x) ^ 2) ^ 5 / (uCoord x) ^ 5 := by
  have hu : 0 < uCoord x := uCoord_pos hx hx1
  have hz : 0 < x * (1 - x) := mul_pos hx (by linarith)
  rw [rpow_neg_five_halves hz]
  have hs : x * (1 - x) = ((uCoord x) / (1 + (uCoord x) ^ 2)) ^ 2 := by
    rw [one_sub_eq_uCoord hx hx1.le, one_add_uCoord_sq hx hx1.le]
    field_simp
  rw [hs, Real.sqrt_sq (by positivity)]
  field_simp

lemma hasDerivAt_negDriftT_uCoord {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun x => -driftT (uCoord x))
      ((x * (1 - x)) ^ (-5 / 2 : ℝ) * (1 - x + Real.log x)) x := by
  have hu : 0 < uCoord x := uCoord_pos hx hx1
  have h := ((hasDerivAt_driftT hu.ne').comp x (hasDerivAt_uCoord hx hx1)).neg
  convert h using 1
  · funext y
    rfl
  rw [weight_uCoord hx hx1, driftF_uCoord hx hx1.le, one_add_uCoord_sq hx hx1.le]
  have hu2 := uCoord_sq hx hx1.le
  have hu4 : (uCoord x) ^ 4 = ((1 - x) / x) ^ 2 := by
    calc
      (uCoord x) ^ 4 = ((uCoord x) ^ 2) ^ 2 := by ring
      _ = ((1 - x) / x) ^ 2 := by rw [hu2]
  have hu5 : (uCoord x) ^ 5 = ((1 - x) / x) ^ 2 * uCoord x := by
    calc
      (uCoord x) ^ 5 = ((uCoord x) ^ 2) ^ 2 * uCoord x := by ring
      _ = ((1 - x) / x) ^ 2 * uCoord x := by rw [hu2]
  rw [hu4, hu5]
  field_simp [hu.ne', hx.ne']

end PlanarMapsGrowthFragmentations.K2

namespace PlanarMapsGrowthFragmentations.K2

lemma abs_driftF_le {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    |driftF u| ≤ 2 * u ^ 4 := by
  let x := (1 + u ^ 2)⁻¹
  have hden : 0 < (1 : ℝ) + u ^ 2 := by positivity
  have hx0 : 0 < x := inv_pos.2 hden
  have hx : 1 / 2 ≤ x := by
    dsimp [x]
    simpa only [one_div] using one_div_le_one_div_of_le hden
      (show 1 + u ^ 2 ≤ 2 by nlinarith [sq_nonneg u])
  have hx1 : x ≤ 1 := by
    dsimp [x]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg u])
  have hsub : 1 - x = u ^ 2 / (1 + u ^ 2) := by
    dsimp [x]
    field_simp
    ring
  have hF : driftF u = 1 - x + Real.log x := by
    unfold driftF
    rw [← hsub]
    dsimp [x]
    rw [Real.log_inv]
    ring
  rw [hF]
  apply (abs_one_sub_add_log_le hx hx1).trans
  rw [hsub]
  have hle : u ^ 2 / (1 + u ^ 2) ≤ u ^ 2 := by
    apply (div_le_iff₀ hden).2
    nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]
  have hnonneg : 0 ≤ u ^ 2 / (1 + u ^ 2) := by positivity
  calc
    2 * (u ^ 2 / (1 + u ^ 2)) ^ 2 ≤ 2 * (u ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left ((sq_le_sq₀ hnonneg (sq_nonneg u)).2 hle) (by norm_num)
    _ = 2 * u ^ 4 := by ring

lemma tendsto_of_abs_le_zero {f g : ℝ → ℝ} {l : Filter ℝ}
    (h : ∀ᶠ u in l, |f u| ≤ g u) (hg : Tendsto g l (𝓝 0)) : Tendsto f l (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero f).2
  change Tendsto (fun u => |f u|) l (𝓝 0)
  exact squeeze_zero' (Eventually.of_forall fun u => abs_nonneg (f u)) h hg

lemma tendsto_driftF_div_pow {n : ℕ} (hn : n ≤ 3) :
    Tendsto (fun u : ℝ => driftF u / u ^ n) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_of_abs_le_zero (g := fun u => 2 * u ^ (4 - n))
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with u hu hu1
    have hu0 : 0 < u := hu
    have hu1' : u ≤ 1 := le_of_lt hu1
    rw [abs_div, abs_of_pos (pow_pos hu0 _)]
    apply (div_le_iff₀ (pow_pos hu0 _)).2
    have hpow : u ^ 4 ≤ u ^ (4 - n) * u ^ n := by
      have hnm : 4 - n + n = 4 := Nat.sub_add_cancel (by omega)
      rw [← pow_add, hnm]
    calc
      |driftF u| ≤ 2 * u ^ 4 := abs_driftF_le hu0.le hu1'
      _ ≤ 2 * (u ^ (4 - n) * u ^ n) := mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ = 2 * u ^ (4 - n) * u ^ n := by ring
  · have hc : ContinuousAt (fun u : ℝ => u ^ (4 - n)) 0 := by fun_prop
    have hp : Tendsto (fun u : ℝ => u ^ (4 - n)) (𝓝 0) (𝓝 0) := by
      have hc' : Tendsto (fun u : ℝ => u ^ (4 - n)) (𝓝 0)
          (𝓝 ((0 : ℝ) ^ (4 - n))) := hc
      simpa only [zero_pow (show 4 - n ≠ 0 by omega)] using hc'
    simpa only [nhdsWithin, mul_zero] using (hp.mono_left inf_le_left).const_mul 2

lemma tendsto_driftF_mul_pow (n : ℕ) :
    Tendsto (fun u : ℝ => driftF u * u ^ n) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_of_abs_le_zero (g := fun u => 2 * u ^ (4 + n))
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with u hu hu1
    have hu0 : 0 < u := hu
    rw [abs_mul, abs_of_pos (pow_pos hu0 _)]
    calc
      |driftF u| * u ^ n ≤ (2 * u ^ 4) * u ^ n :=
        mul_le_mul_of_nonneg_right (abs_driftF_le hu0.le (le_of_lt hu1)) (pow_nonneg hu0.le _)
      _ = 2 * u ^ (4 + n) := by rw [pow_add]; ring
  · have hc : ContinuousAt (fun u : ℝ => u ^ (4 + n)) 0 := by fun_prop
    have hp : Tendsto (fun u : ℝ => u ^ (4 + n)) (𝓝 0) (𝓝 0) := by
      have hc' : Tendsto (fun u : ℝ => u ^ (4 + n)) (𝓝 0)
          (𝓝 ((0 : ℝ) ^ (4 + n))) := hc
      simpa only [zero_pow (show 4 + n ≠ 0 by omega)] using hc'
    simpa only [nhdsWithin, mul_zero] using (hp.mono_left inf_le_left).const_mul 2

lemma tendsto_driftF_mul_driftV :
    Tendsto (fun u : ℝ => driftF u * driftV u) (𝓝[>] 0) (𝓝 0) := by
  have h₁ := (tendsto_driftF_div_pow (n := 3) (by omega)).const_mul (-2 / 3 : ℝ)
  have h₂ := (tendsto_driftF_div_pow (n := 1) (by omega)).const_mul (-6 : ℝ)
  have h₃ := (tendsto_driftF_mul_pow 1).const_mul (6 : ℝ)
  have h₄ := (tendsto_driftF_mul_pow 3).const_mul (2 / 3 : ℝ)
  have h := ((h₁.add h₂).add h₃).add h₄
  simp only [pow_one] at h
  have heq : (fun u : ℝ => -2 / 3 * (driftF u / u ^ 3) + -6 * (driftF u / u) +
      6 * (driftF u * u) + 2 / 3 * (driftF u * u ^ 3)) =ᶠ[𝓝[>] 0]
      (fun u => driftF u * driftV u) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    unfold driftV
    have hu0 : u ≠ 0 := ne_of_gt hu
    field_simp [hu0]
    ring
  simpa using h.congr' heq

end PlanarMapsGrowthFragmentations.K2

namespace PlanarMapsGrowthFragmentations.K2

lemma tendsto_driftG : Tendsto driftG (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt driftG 0 := (hasDerivAt_driftG 0).continuousAt
  have hc' : Tendsto driftG (𝓝 0) (𝓝 (driftG 0)) := hc
  have hz : driftG 0 = 0 := by simp [driftG]
  rw [hz] at hc'
  exact hc'.mono_left inf_le_left

lemma tendsto_driftT : Tendsto driftT (𝓝[>] 0) (𝓝 0) := by
  change Tendsto (fun u => driftF u * driftV u + driftG u) (𝓝[>] 0) (𝓝 0)
  simpa using tendsto_driftF_mul_driftV.add tendsto_driftG

lemma tendsto_uCoord_left_one : Tendsto uCoord (𝓝[<] 1) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hratio : ContinuousAt (fun x : ℝ => (1 - x) / x) 1 := by
      fun_prop (disch := norm_num)
    have hc : ContinuousAt (fun x : ℝ => √((1 - x) / x)) 1 :=
      Real.continuous_sqrt.continuousAt.comp' hratio
    have hc' : Tendsto (fun x : ℝ => √((1 - x) / x)) (𝓝 1)
        (𝓝 (√((1 - 1) / 1))) := hc
    change Tendsto (fun x : ℝ => √((1 - x) / x)) (𝓝[<] 1) (𝓝 0)
    simpa only [nhdsWithin, sub_self, zero_div, Real.sqrt_zero] using hc'.mono_left inf_le_left
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))] with x hx hx0
    change x < 1 at hx
    change 1 / 2 < x at hx0
    exact uCoord_pos (by linarith) hx

lemma tendsto_negDriftT_uCoord_left_one :
    Tendsto (fun x => -driftT (uCoord x)) (𝓝[<] 1) (𝓝 0) := by
  have h := (tendsto_driftT.comp tendsto_uCoord_left_one).neg
  simpa only [neg_zero, Function.comp_apply] using h

lemma intervalIntegrable_weighted_drift :
    IntervalIntegrable
      (fun x => (x * (1 - x)) ^ (-5 / 2 : ℝ) * (1 - x + Real.log x)) volume
      (1 / 2) 1 := by
  have hbase := (integrable_nu_iff (fun x => (1 - x) ^ 2)).1 integrable_sq_nu |>.const_mul 2
  apply hbase.mono_fun
  · fun_prop
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  rw [uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
  have hx0 : 0 < x := by linarith [hx.1]
  have hw : 0 ≤ (x * (1 - x)) ^ (-5 / 2 : ℝ) := by
    apply Real.rpow_nonneg
    exact mul_nonneg hx0.le (by linarith [hx.2])
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hw]
  calc
    (x * (1 - x)) ^ (-5 / 2 : ℝ) * |1 - x + Real.log x| ≤
        (x * (1 - x)) ^ (-5 / 2 : ℝ) * (2 * (1 - x) ^ 2) :=
      mul_le_mul_of_nonneg_left (abs_one_sub_add_log_le hx.1.le hx.2) hw
    _ = |2 * ((x * (1 - x)) ^ (-5 / 2 : ℝ) * (1 - x) ^ 2)| := by
      rw [abs_of_nonneg (by positivity)]
      ring

lemma integral_weighted_drift :
    ∫ x in (1 / 2 : ℝ)..1, (x * (1 - x)) ^ (-5 / 2 : ℝ) *
      (1 - x + Real.log x) = 8 / 9 * (17 - 6 * Real.pi) := by
  have ha : Tendsto (fun x => -driftT (uCoord x)) (𝓝[>] (1 / 2 : ℝ))
      (𝓝 (-driftT (uCoord (1 / 2)))) := by
    have hc : Tendsto (fun x => -driftT (uCoord x)) (𝓝 (1 / 2 : ℝ))
        (𝓝 (-driftT (uCoord (1 / 2)))) :=
      (hasDerivAt_negDriftT_uCoord (x := 1 / 2) (by norm_num) (by norm_num)).continuousAt
    exact hc.mono_left inf_le_left
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (a := (1 / 2 : ℝ)) (b := 1) (f := fun x => -driftT (uCoord x))
    (f' := fun x => (x * (1 - x)) ^ (-5 / 2 : ℝ) * (1 - x + Real.log x))
    (fa := -driftT (uCoord (1 / 2))) (fb := 0) (by norm_num)
    (fun x hx => hasDerivAt_negDriftT_uCoord (by linarith [hx.1]) hx.2)
    intervalIntegrable_weighted_drift
    ha tendsto_negDriftT_uCoord_left_one
  have hu : uCoord (1 / 2 : ℝ) = 1 := by
    unfold uCoord
    norm_num
  rw [hu, driftT_one] at h
  simpa using h

lemma integral_drift_nu :
    ∫ x, (1 - x + Real.log x) ∂nu = 8 / 9 * (17 - 6 * Real.pi) := by
  rw [nu_integral]
  exact integral_weighted_drift

end PlanarMapsGrowthFragmentations.K2
