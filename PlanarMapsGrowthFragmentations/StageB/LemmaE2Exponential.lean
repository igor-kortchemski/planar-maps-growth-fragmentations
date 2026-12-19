/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaE2Marked

/-!
# An exponential potential for small peeling perimeters

On the ordinary kernel the exponential of the potential increment has mean at most one.
On the size-biased kernel a bounded correction at the marked perimeter offsets the additional
drift. This allows the correction to be summed over all candidate marked holes.
-/

@[expose] public section

open scoped Real

namespace PlanarMapsGrowthFragmentations
namespace StageB
namespace LemmaE2

open Lemma25Node HeightTail

/-- Bounded perimeter correction for the cycle-size-biased kernel. -/
noncomputable def perimeterFactor (m z : ℕ) : ℝ := max 1 (2 - (z : ℝ) / m)

theorem one_le_perimeterFactor (m z : ℕ) : 1 ≤ perimeterFactor m z := le_max_left _ _

theorem perimeterFactor_le_two (m z : ℕ) : perimeterFactor m z ≤ 2 :=
  max_le (by norm_num) (sub_le_self _ (by positivity))

private theorem perimeterFactor_eq {m z : ℕ} (hm : 1 ≤ m) (hz : z ≤ m) :
    perimeterFactor m z = 2 - (z : ℝ) / m := by
  apply max_eq_right
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast hm
  have h := (div_le_one hm₀).mpr (show (z : ℝ) ≤ m by exact_mod_cast hz)
  linarith

private lemma exp_remainder {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 ∧ |Real.exp x - 1| ≤ 2 * |x| := by
  have h := Real.norm_exp_sub_one_sub_id_le (by simpa only [Real.norm_eq_abs] using hx)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h
  have h₁ := (abs_le.mp h).2
  have h₂ : x ^ 2 ≤ |x| := by
    rw [← sq_abs]
    simpa [pow_two] using mul_le_mul_of_nonneg_left hx (abs_nonneg x)
  refine ⟨by linarith, ?_⟩
  have hh := abs_add_le (Real.exp x - 1 - x) x
  rw [sub_add_cancel] at hh
  linarith

private lemma increment_abs_le_const {m z : ℕ} (hz : 1 ≤ z) (hzm : z ≤ m) {l : List ℕ}
    (hl : Possible z l) : |increment m z l| ≤ 120 := by
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast hz.trans hzm
  have hm : (z : ℝ) ≤ m := by exact_mod_cast hzm
  have hd : (smallerChild l : ℝ) ≤ z := by exact_mod_cast (smallerChild_bounds hz hl).2
  calc
    _ ≤ 120 * z / (m : ℝ) ^ 2 * smallerChild l := increment_abs_le hz hzm hl
    _ ≤ 120 * m / (m : ℝ) ^ 2 * m := by
      gcongr
      exact_mod_cast hd.trans hm
    _ = _ := by field_simp

private lemma exp_with_factor {x y η V : ℝ} (hη : 0 ≤ η) (hV : 0 ≤ V) (hV' : V ≤ 2)
    (hx : |η * x| ≤ 1) :
    Real.exp (η * x) * (V - y) ≤
      V + (V * η) * x + (2 * η ^ 2 + η) * x ^ 2 - y + η * y ^ 2 := by
  obtain ⟨he, he'⟩ := exp_remainder hx
  have hterm : -y * (Real.exp (η * x) - 1) ≤ η * (x ^ 2 + y ^ 2) := by
    calc
      _ ≤ |y| * |Real.exp (η * x) - 1| := by
        rw [← abs_neg y, ← abs_mul]
        exact le_abs_self _
      _ ≤ |y| * (2 * |η * x|) := mul_le_mul_of_nonneg_left he' (abs_nonneg _)
      _ ≤ _ := by
        rw [abs_mul, abs_of_nonneg hη]
        have hsq := sq_nonneg (|x| - |y|)
        have hx2 := sq_abs x
        have hy2 := sq_abs y
        have hh : 2 * |x| * |y| ≤ x ^ 2 + y ^ 2 := by nlinarith only [hsq, hx2, hy2]
        nlinarith only [mul_le_mul_of_nonneg_left hh hη]
  have hmul := mul_le_mul_of_nonneg_left he hV
  have hquad := mul_le_mul_of_nonneg_right hV' (sq_nonneg (η * x))
  nlinarith only [hterm, hmul, hquad]

/-- A common positive exponential parameter makes the ordinary and corrected size-biased
one-step potentials superharmonic below the cutoff. -/
theorem exponential_step :
    ∃ η : ℝ, 0 < η ∧ ∀ m z : ℕ, 1 ≤ z → z < m →
      stepMean z (fun l => Real.exp (η * increment m z l)) ≤ 1 ∧
      markedMean z (fun l q => Real.exp (η * increment m z l) * perimeterFactor m q) ≤
        perimeterFactor m z := by
  obtain ⟨a, B, ha, hB, hmom⟩ := potential_moments
  obtain ⟨d, C, hd, hC, hsp⟩ := spine_displacement_moments
  let η := min (1 / 120 : ℝ) (min (a / B) (d / (5 * B + C)))
  have hη : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hη₁₂₀ : η ≤ 1 / 120 := min_le_left _ _
  have hη₁ : η ≤ 1 := by linarith
  have hηB : η * B ≤ a := (le_div_iff₀ hB).mp
    ((min_le_right _ _).trans (min_le_left _ _))
  have hηd : η * (5 * B + C) ≤ d := (le_div_iff₀ (by positivity)).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨η, hη, fun m z hz hzm => ?_⟩
  have hm : 1 ≤ m := by omega
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast hm
  have hz₀ : 0 < (z : ℝ) := by exact_mod_cast hz
  have hzm' : (z : ℝ) ≤ m := by exact_mod_cast hzm.le
  obtain ⟨hmean, hsq, hmmean, hmsq⟩ := hmom m z hz hzm.le
  obtain ⟨hspmean, hspsq⟩ := hsp z hz
  have hx (l : List ℕ) (hl : Possible z l) : |η * increment m z l| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hη.le]
    calc
      _ ≤ (1 / 120 : ℝ) * 120 :=
        mul_le_mul hη₁₂₀ (increment_abs_le_const hz hzm.le hl) (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  constructor
  · have hb := stepMean_mono_possible hz (fun l hl => (exp_remainder (hx l hl)).1)
    have hfun : (fun l => 1 + η * increment m z l + (η * increment m z l) ^ 2) =
        (fun l => 1 + η * increment m z l + η ^ 2 * increment m z l ^ 2) := by
      funext l
      ring
    rw [hfun, stepMean_add, stepMean_add, stepMean_const hz, stepMean_smul, stepMean_smul] at hb
    have hh := mul_le_mul_of_nonneg_left hmean hη.le
    have hh' := mul_le_mul_of_nonneg_left hsq (sq_nonneg η)
    have hneg : η * (-a * z / ((m : ℝ) ^ 2 * √(m : ℝ))) +
        η ^ 2 * (B * z / ((m : ℝ) ^ 2 * √(m : ℝ))) ≤ 0 := by
      have hh'' := mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ η * z / ((m : ℝ) ^ 2 * √(m : ℝ)) by positivity) (sub_nonpos.mpr hηB)
      exact le_of_eq_of_le (by ring) hh''
    linarith only [hb, hh, hh', hneg]
  · let V := perimeterFactor m z
    let x := increment m z
    let y (q : ℕ) : ℝ := ((q : ℝ) - z) / m
    have hV : 0 ≤ V := zero_le_one.trans (one_le_perimeterFactor m z)
    have hV₂ : V ≤ 2 := perimeterFactor_le_two m z
    have hF (l : List ℕ) (hl : Possible z l) (q : ℕ) (hq : q ∈ l) :
        Real.exp (η * x l) * perimeterFactor m q ≤
          V + (V * η) * x l + (2 * η ^ 2 + η) * x l ^ 2 - y q + η * y q ^ 2 := by
      have hq' := (possible_child_bounds hl hq).2
      have he : perimeterFactor m q = V - y q := by
        unfold V y
        rw [perimeterFactor_eq hm (by omega : q ≤ m), perimeterFactor_eq hm hzm.le]
        ring
      rw [he]
      exact exp_with_factor hη.le hV hV₂ (hx l hl)
    have hh := markedMean_mono hz hF
    rw [markedMean_add, markedMean_sub, markedMean_add, markedMean_add, markedMean_const hz,
      markedMean_smul, markedMean_smul, markedMean_smul] at hh
    have hy : markedMean z (fun _ q => y q) =
        (m : ℝ)⁻¹ * spineStep (fun q => (q : ℝ) - z) z := by
      have he (q : ℕ) : y q = (m : ℝ)⁻¹ * ((q : ℝ) - z) := by dsimp [y]; ring
      rw [show (fun (_ : List ℕ) q => y q) =
        (fun (_ : List ℕ) (q : ℕ) => (m : ℝ)⁻¹ * ((q : ℝ) - z)) by funext l q; exact he q]
      rw [markedMean_smul, markedMean_marginal hz]
    have hy' : markedMean z (fun _ q => y q ^ 2) =
        ((m : ℝ) ^ 2)⁻¹ * spineStep (fun q => ((q : ℝ) - z) ^ 2) z := by
      have he (q : ℕ) : y q ^ 2 = ((m : ℝ) ^ 2)⁻¹ * ((q : ℝ) - z) ^ 2 := by dsimp [y]; ring
      rw [show (fun (_ : List ℕ) q => y q ^ 2) =
        (fun (_ : List ℕ) (q : ℕ) => ((m : ℝ) ^ 2)⁻¹ * ((q : ℝ) - z) ^ 2) by funext l q; exact he q]
      rw [markedMean_smul, markedMean_marginal hz]
    have hyl : d / ((m : ℝ) * √(z : ℝ)) ≤ markedMean z (fun _ q => y q) := by
      rw [hy, ← div_eq_inv_mul]
      calc
        _ = (d / √(z : ℝ)) / m := by ring
        _ ≤ _ := div_le_div_of_nonneg_right hspmean hm₀.le
    have hyu : markedMean z (fun _ q => y q ^ 2) ≤ C * √(z : ℝ) / (m : ℝ) ^ 2 := by
      rw [hy', ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right hspsq (by positivity)
    have hvmean := mul_le_mul_of_nonneg_left hmmean (show 0 ≤ V * η by positivity)
    have hvsq := mul_le_mul_of_nonneg_left hmsq (show 0 ≤ 2 * η ^ 2 + η by positivity)
    have hysq := mul_le_mul_of_nonneg_left hyu hη.le
    have hVη : V * η ≤ 2 * η := by gcongr
    have hηsq : 2 * η ^ 2 + η ≤ 3 * η := by nlinarith [mul_le_mul_of_nonneg_left hη₁ hη.le]
    have hnon : 0 ≤ B * √(z : ℝ) / (m : ℝ) ^ 2 := by positivity
    have hcoef₁ := mul_le_mul_of_nonneg_right hVη hnon
    have hcoef₂ := mul_le_mul_of_nonneg_right hηsq hnon
    have hzratio : √(z : ℝ) / (m : ℝ) ^ 2 ≤ 1 / ((m : ℝ) * √(z : ℝ)) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      calc
        _ = (m : ℝ) * z := by
          rw [mul_left_comm, ← pow_two, Real.sq_sqrt hz₀.le]
        _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hzm' hm₀.le]
    have hcomp : η * (5 * B + C) * (√(z : ℝ) / (m : ℝ) ^ 2) ≤
        d / ((m : ℝ) * √(z : ℝ)) := by
      rw [show d / ((m : ℝ) * √(z : ℝ)) = d * (1 / ((m : ℝ) * √(z : ℝ))) by ring]
      exact mul_le_mul hηd hzratio (by positivity) hd.le
    have hcomp' : 2 * η * (B * √(z : ℝ) / (m : ℝ) ^ 2) +
        3 * η * (B * √(z : ℝ) / (m : ℝ) ^ 2) + η * (C * √(z : ℝ) / (m : ℝ) ^ 2) ≤
          d / ((m : ℝ) * √(z : ℝ)) := by
      exact le_of_eq_of_le (by ring) hcomp
    dsimp only [x] at hh
    exact hh.trans (by linarith only [hyl, hvmean, hvsq, hysq, hcoef₁, hcoef₂, hcomp'])

end LemmaE2
end StageB
end PlanarMapsGrowthFragmentations
