/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.Moments.MGFAnalytic
public import PlanarMapsGrowthFragmentations.Limit.TwigLimitPoisson
public import PlanarMapsGrowthFragmentations.Paths.ClockFloor

/-!
# Interpolation and the strong law for twig holding times
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

open BGW.Probability

/-- The probability law of a sequence of independent rate-one exponential gaps. -/
noncomputable def twigGapLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ => expMeasure 1

local instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

instance : IsProbabilityMeasure twigGapLaw := by
  unfold twigGapLaw
  infer_instance

private theorem unitExp_integrable : Integrable (fun x : ℝ => x) (expMeasure 1) := by
  have h₁ := (integral_exp_mul_expMeasure (r := 1) (c := 1 / 2) one_pos (by norm_num)).1
  have h₂ := (integral_exp_mul_expMeasure (r := 1) (c := -(1 / 2)) one_pos (by norm_num)).1
  simpa using integrable_pow_of_integrable_exp_mul (X := (id : ℝ → ℝ))
    (t := 1 / 2) (by norm_num) h₁ h₂ 1

private theorem unitExp_mean : (∫ x, x ∂expMeasure 1) = 1 := by
  have hmem : (0 : ℝ) ∈ interior (integrableExpSet (id : ℝ → ℝ) (expMeasure 1)) := by
    refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Iio_mem_nhds zero_lt_one) ?_)
    exact fun c hc => (integral_exp_mul_expMeasure one_pos hc).1
  have he : mgf (id : ℝ → ℝ) (expMeasure 1) =ᶠ[𝓝 0] fun t => 1 / (1 - t) := by
    filter_upwards [Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact (integral_exp_mul_expMeasure one_pos ht).2
  change (∫ x, id x ∂expMeasure 1) = 1
  rw [← deriv_mgf_zero hmem, he.deriv_eq]
  have hd := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))
  have hd' := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div hd (by norm_num)
  change deriv (fun t : ℝ => (1 : ℝ) / (1 - t)) 0 = 1
  have hform : ((fun _ : ℝ => (1 : ℝ)) / ((fun _ : ℝ => (1 : ℝ)) - id)) =
      (fun t : ℝ => 1 / (1 - t)) := rfl
  rw [← hform, hd'.deriv]
  norm_num

/-- The arrival ages of one clock satisfy the strong law, with positive gaps. -/
theorem twigArrival_strongLaw :
    ∀ᵐ e ∂twigGapLaw, (∀ k, 0 < e k) ∧
      Tendsto (fun k : ℕ => twigArrival e k / k) atTop (𝓝 1) := by
  let E (k : ℕ) (e : ℕ → ℝ) := e k
  have hm (k : ℕ) : Measurable (E k) := measurable_pi_apply k
  have hlaw (k : ℕ) : twigGapLaw.map (E k) = expMeasure 1 :=
    Measure.infinitePi_map_eval _ k
  have hi : iIndepFun E twigGapLaw :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) => x) (fun _ => measurable_id)
  have he := ae_forall_pos_of_exponential twigGapLaw E (fun _ => 1) hm hlaw
  have hint : Integrable (E 0) twigGapLaw := by
    have hh := unitExp_integrable
    rw [← hlaw 0] at hh
    exact hh.comp_aemeasurable (hm 0).aemeasurable
  have hid (k : ℕ) : IdentDistrib (E k) (E 0) twigGapLaw twigGapLaw :=
    ⟨(hm k).aemeasurable, (hm 0).aemeasurable, (hlaw k).trans (hlaw 0).symm⟩
  have h := strong_law_ae_real E hint (fun _ _ h => hi.indepFun h) hid
  have hmean : (∫ e, E 0 e ∂twigGapLaw) = 1 := by
    change (∫ e, id (E 0 e) ∂twigGapLaw) = 1
    rw [← integral_map (hm 0).aemeasurable
      (measurable_id.aestronglyMeasurable : AEStronglyMeasurable id _), hlaw 0]
    exact unitExp_mean
  filter_upwards [he, h] with e hpos hlim
  exact ⟨hpos, hmean ▸ hlim⟩

/-- Piecewise linear interpolation of the arrival ages between the integer indices. -/
noncomputable def linearArrival (e : ℕ → ℝ) (x : ℝ≥0) : ℝ :=
  let k := ⌊(x : ℝ)⌋₊
  twigArrival e k + ((x : ℝ) - k) * e k

theorem linearArrival_interval {e : ℕ → ℝ} (he : ∀ k, 0 < e k) (x : ℝ≥0) :
    twigArrival e ⌊(x : ℝ)⌋₊ ≤ linearArrival e x ∧
      linearArrival e x < twigArrival e (⌊(x : ℝ)⌋₊ + 1) := by
  have h₁ := Nat.floor_le x.2
  have h₂ := Nat.lt_floor_add_one (x : ℝ)
  have hk := he ⌊(x : ℝ)⌋₊
  simp only [linearArrival, twigArrival, Finset.sum_range_succ]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h₁) hk.le)
  · apply add_lt_add_right
    exact (mul_lt_mul_of_pos_right (show (x : ℝ) - ⌊(x : ℝ)⌋₊ < 1 by linarith) hk).trans_eq
      (one_mul _)

/-- The interpolating clock is strictly increasing on positive gap sequences. -/
theorem strictMono_linearArrival {e : ℕ → ℝ} (he : ∀ k, 0 < e k) :
    StrictMono (linearArrival e) := by
  intro x y hxy
  have hf : ⌊(x : ℝ)⌋₊ ≤ ⌊(y : ℝ)⌋₊ := Nat.floor_mono hxy.le
  rcases eq_or_lt_of_le hf with h | h
  · simp only [linearArrival, h, add_lt_add_iff_left]
    exact mul_lt_mul_of_pos_right (sub_lt_sub_right (show (x : ℝ) < y from hxy) _) (he _)
  · have hm : Monotone (twigArrival e) := by
      apply monotone_nat_of_le_succ
      intro k
      simp only [twigArrival, Finset.sum_range_succ]
      exact le_add_of_nonneg_right (he k).le
    exact (linearArrival_interval he x).2.trans_le
      ((hm (Nat.succ_le_of_lt h)).trans (linearArrival_interval he y).1)

theorem linearArrival_nonneg {e : ℕ → ℝ} (he : ∀ k, 0 < e k) (x : ℝ≥0) :
    0 ≤ linearArrival e x :=
  (Finset.sum_nonneg fun k _ => (he k).le).trans (linearArrival_interval he x).1

/-- Positive divergent arrivals give an order-isomorphism of the half-line. -/
noncomputable def twigArrivalClock (e : ℕ → ℝ) (he : ∀ k, 0 < e k)
    (hdiv : Tendsto (twigArrival e) atTop atTop) : ℝ≥0 ≃o ℝ≥0 := by
  let F (x : ℝ≥0) : ℝ≥0 := ⟨linearArrival e x, linearArrival_nonneg he x⟩
  refine OrderIso.ofSurjective (OrderEmbedding.ofStrictMono F (strictMono_linearArrival he)) ?_
  intro t
  obtain ⟨k, hk, -⟩ := existsUnique_twigArrivalIndex he hdiv t.2
  let r := ((t : ℝ) - twigArrival e k) / e k
  have hr₀ : 0 ≤ r := div_nonneg (sub_nonneg.mpr hk.1) (he k).le
  have hr₁ : r < 1 := by
    apply (div_lt_iff₀ (he k)).mpr
    change (t : ℝ) - twigArrival e k < 1 * e k
    rw [one_mul, sub_lt_iff_lt_add]
    have hh : twigArrival e (k + 1) = twigArrival e k + e k := Finset.sum_range_succ ..
    rw [add_comm, ← hh]
    exact hk.2
  let x : ℝ≥0 := ⟨k + r, add_nonneg (by positivity) hr₀⟩
  have hx : ⌊(x : ℝ)⌋₊ = k := (Nat.floor_eq_iff x.2).mpr ⟨by
    change (k : ℝ) ≤ k + r
    linarith, by change (k : ℝ) + r < k + 1; linarith⟩
  refine ⟨x, NNReal.eq ?_⟩
  change linearArrival e x = t
  simp only [linearArrival, hx]
  change twigArrival e k + ((k : ℝ) + r - k) * e k = _
  rw [show (k : ℝ) + r - k = r by ring]
  dsimp [r]
  field_simp [ne_of_gt (he k)]
  ring

@[simp] theorem twigArrivalClock_coe (e : ℕ → ℝ) (he : ∀ k, 0 < e k)
    (hdiv : Tendsto (twigArrival e) atTop atTop) (x : ℝ≥0) :
    ((twigArrivalClock e he hdiv x : ℝ≥0) : ℝ) = linearArrival e x := by
  erw [twigArrivalClock, OrderIso.ofSurjective_apply]
  rfl

/-- Division of the mesh and the holding times by the same rate. -/
noncomputable def scaledTwigClock (e : ℕ → ℝ) (he : ∀ k, 0 < e k)
    (hdiv : Tendsto (twigArrival e) atTop atTop) {v : ℝ≥0} (hv : 0 < v) :
    ℝ≥0 ≃o ℝ≥0 :=
  ((OrderIso.mulLeft₀ v hv).trans (twigArrivalClock e he hdiv)).trans
    (OrderIso.mulLeft₀ v hv).symm

theorem scaledTwigClock_coe (e : ℕ → ℝ) (he : ∀ k, 0 < e k)
    (hdiv : Tendsto (twigArrival e) atTop atTop) {v : ℝ≥0} (hv : 0 < v) (t : ℝ≥0) :
    (scaledTwigClock e he hdiv hv t : ℝ) = linearArrival e (v * t) / v := by
  rw [scaledTwigClock, OrderIso.trans_apply, OrderIso.trans_apply, OrderIso.mulLeft₀_symm,
    OrderIso.mulLeft₀_apply, OrderIso.mulLeft₀_apply, NNReal.coe_mul,
    twigArrivalClock_coe, NNReal.coe_inv, div_eq_mul_inv, mul_comm]

private theorem arrival_error_bound {e : ℕ → ℝ}
    (h : Tendsto (fun k : ℕ => twigArrival e k / k) atTop (𝓝 1)) {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, |twigArrival e k - k| ≤ η * k + B := by
  have he := (Metric.tendsto_nhds.mp h) η hη
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  let B := ∑ k ∈ Finset.range (N + 1), |twigArrival e k - k|
  refine ⟨B, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun k => ?_⟩
  by_cases hk : k ≤ N
  · have hb : |twigArrival e k - k| ≤ B :=
      Finset.single_le_sum (fun j _ => abs_nonneg (twigArrival e j - j))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    exact hb.trans (le_add_of_nonneg_left (mul_nonneg hη.le (Nat.cast_nonneg _)))
  · have hkp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hnear := hN k (by omega)
    rw [Real.dist_eq, show twigArrival e k / (k : ℝ) - 1 =
      (twigArrival e k - k) / k by field_simp, abs_div, abs_of_pos hkp] at hnear
    exact ((div_lt_iff₀ hkp).mp hnear).le.trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))

/-- A bound at the adjacent arrival indices bounds the interpolation error between them. -/
theorem linearArrival_error_of_neighbors (e : ℕ → ℝ) (x : ℝ≥0) (B : ℝ)
    (h₀ : |twigArrival e ⌊(x : ℝ)⌋₊ - (⌊(x : ℝ)⌋₊ : ℕ)| ≤ B)
    (h₁ : |twigArrival e (⌊(x : ℝ)⌋₊ + 1) - (↑(⌊(x : ℝ)⌋₊ + 1) : ℝ)| ≤ B) :
    |linearArrival e x - x| ≤ B := by
  let k := ⌊(x : ℝ)⌋₊
  let r : ℝ := x - (k : ℝ)
  have hr₀ : 0 ≤ r := sub_nonneg.mpr (Nat.floor_le x.2)
  have hr₁ : r ≤ 1 := by
    have := Nat.lt_floor_add_one (x : ℝ)
    dsimp [r, k]
    linarith
  have he : linearArrival e x - x =
      (1 - r) * (twigArrival e k - k) + r * (twigArrival e (k + 1) - (↑(k + 1) : ℝ)) := by
    have hk : twigArrival e (k + 1) = twigArrival e k + e k := Finset.sum_range_succ ..
    rw [hk, Nat.cast_add, Nat.cast_one]
    dsimp [linearArrival, r, k]
    ring
  rw [he]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hr₁), abs_of_nonneg hr₀]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hr₁))
    (mul_le_mul_of_nonneg_left h₁ hr₀)).trans_eq ?_
  ring

/-- On a compact time interval, the scaled arrival times at all grid vertices are close
to the deterministic grid under the strong law. -/
theorem eventually_scaledArrival_le {e : ℕ → ℝ}
    (h : Tendsto (fun k : ℕ => twigArrival e k / k) atTop (𝓝 1))
    {v : ℕ → ℝ≥0} (hvtop : Tendsto v atTop atTop)
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ k ≤ ⌊((v n * T : ℝ≥0) : ℝ)⌋₊ + 1,
      |twigArrival e k - (k : ℝ)| ≤ ε * (v n : ℝ) := by
  let η : ℝ := ε / (2 * ((T : ℝ) + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨B, hB, hbound⟩ := arrival_error_bound h hη
  have hvreal : Tendsto (fun n => (v n : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr hvtop
  filter_upwards [hvreal.eventually_ge_atTop ((η + B) / (ε / 2))] with n hn k hk
  have hk' : (k : ℝ) ≤ (v n : ℝ) * T + 1 := by
    have hj : (k : ℝ) ≤ (⌊((v n * T : ℝ≥0) : ℝ)⌋₊ : ℝ) + 1 := by exact_mod_cast hk
    simpa only [NNReal.coe_mul] using hj.trans
      (add_le_add_left (Nat.floor_le (NNReal.coe_nonneg (v n * T))) 1)
  have hηT : η * T ≤ ε / 2 := by
    dsimp [η]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hn' := (div_le_iff₀ (show 0 < ε / 2 by positivity)).mp hn
  calc
    _ ≤ η * k + B := hbound k
    _ ≤ η * ((v n : ℝ) * T + 1) + B :=
      add_le_add_left (mul_le_mul_of_nonneg_left hk' hη.le) _
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right hηT (NNReal.coe_nonneg (v n))
      nlinarith


end Lemma17Node
end PlanarMapsGrowthFragmentations
