/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.LawMapping

/-!
# Continuous approximations to the last time with positive perimeter
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal

namespace PlanarMapsGrowthFragmentations
namespace Corollary27Proof

def timeWeight (M : ℝ≥0) (t : ℝ≥0) : ℝ := max 0 (min t (2 * (M : ℝ) - t))

private theorem timeWeight_nonneg (M t : ℝ≥0) : 0 ≤ timeWeight M t := le_max_left _ _

private theorem timeWeight_le (M t : ℝ≥0) : timeWeight M t ≤ M := by
  refine max_le M.2 ?_
  by_cases ht : t ≤ M
  · exact (min_le_left _ _).trans ht
  · have hm : (M : ℝ) < t := by exact_mod_cast lt_of_not_ge ht
    exact (min_le_right _ _).trans (by linarith)

private theorem timeWeight_le_time (M t : ℝ≥0) : timeWeight M t ≤ t :=
  max_le t.2 (min_le_left _ _)

private theorem timeWeight_eq {M t : ℝ≥0} (ht : t ≤ M) : timeWeight M t = t := by
  have ht' : (t : ℝ) ≤ M := ht
  simp [timeWeight, min_eq_left (show (t : ℝ) ≤ 2 * (M : ℝ) - t by linarith)]

private theorem timeWeight_zero {M t : ℝ≥0} (ht : 2 * (M : ℝ) ≤ t) :
    timeWeight M t = 0 := by
  apply max_eq_left
  exact (min_le_right _ _).trans (sub_nonpos.mpr ht)

private theorem timeWeight_lipschitz (M : ℝ≥0) : LipschitzWith 1 (timeWeight M) := by
  unfold timeWeight
  have h : LipschitzWith 1 (fun t : ℝ≥0 => 2 * (M : ℝ) - t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one, one_mul, NNReal.dist_eq, Real.dist_eq]
    rw [show 2 * (M : ℝ) - x - (2 * (M : ℝ) - y) = -((x : ℝ) - y) by ring, abs_neg]
  simpa only [max_self] using
    (LipschitzWith.const' (K := 1) (0 : ℝ)).max (NNReal.isometry_coe.lipschitzWith.min h)

noncomputable def massWeight (η x : ℝ) : ℝ := max 0 (min 1 (x / η))

private theorem massWeight_nonneg (η x : ℝ) : 0 ≤ massWeight η x := le_max_left _ _

private theorem massWeight_le_one (η x : ℝ) : massWeight η x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private theorem massWeight_lipschitz {η : ℝ} (hη : 0 < η) :
    LipschitzWith η⁻¹.toNNReal (massWeight η) := by
  have h : LipschitzWith η⁻¹.toNNReal (fun x : ℝ => x / η) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hη,
      Real.coe_toNNReal _ (inv_nonneg.mpr hη.le)]
    exact le_of_eq (by ring)
  unfold massWeight
  simpa only [max_self] using
    (LipschitzWith.const' (K := η⁻¹.toNNReal) (0 : ℝ)).max
      ((LipschitzWith.const' (K := η⁻¹.toNNReal) (1 : ℝ)).min h)

/-- A continuous height approximation that detects perimeters above `η` at times up to `M`. -/
noncomputable def approxHeight (M : ℝ≥0) (η : ℝ) (f : ℝ≥0 → Ell3Dec) : ℝ :=
  ⨆ t : ℝ≥0, timeWeight M t * massWeight η (f t 0)

private theorem approxHeight_bdd (M : ℝ≥0) (η : ℝ) (f : ℝ≥0 → Ell3Dec) :
    BddAbove (range fun t => timeWeight M t * massWeight η (f t 0)) :=
  ⟨M, by
    rintro _ ⟨t, rfl⟩
    exact (mul_le_of_le_one_right (timeWeight_nonneg M t) (massWeight_le_one _ _)).trans
      (timeWeight_le M t)⟩

theorem approxHeight_nonneg (M : ℝ≥0) (η : ℝ) (f : ℝ≥0 → Ell3Dec) :
    0 ≤ approxHeight M η f :=
  (mul_nonneg (timeWeight_nonneg M 0) (massWeight_nonneg η _)).trans
    (le_ciSup (approxHeight_bdd M η f) 0)

/-- If positive perimeters occur only before `H`, the approximation is at most `H`. -/
theorem approxHeight_le {M : ℝ≥0} {η H : ℝ} (hH : 0 ≤ H) {f : ℝ≥0 → Ell3Dec}
    (hf : ∀ t : ℝ≥0, H < t → f t 0 = 0) : approxHeight M η f ≤ H := by
  apply ciSup_le
  intro t
  by_cases ht : H < t
  · simp [hf t ht, massWeight, hH]
  · exact (mul_le_of_le_one_right (timeWeight_nonneg M t) (massWeight_le_one _ _)).trans
      ((timeWeight_le_time M t).trans (le_of_not_gt ht))

/-- Perimeter at least `η` forces the approximation to reach the given time. -/
theorem le_approxHeight {M t : ℝ≥0} (ht : t ≤ M) {η : ℝ} (hη : 0 < η)
    {f : ℝ≥0 → Ell3Dec} (hf : η ≤ f t 0) : (t : ℝ) ≤ approxHeight M η f := by
  have H := le_ciSup (approxHeight_bdd M η f) t
  have hdiv : 1 ≤ f t 0 / η := (le_div_iff₀ hη).2 (by simpa only [one_mul] using hf)
  simpa [approxHeight, timeWeight_eq ht, massWeight, min_eq_left hdiv] using H

private theorem approxHeight_le_add {M : ℝ≥0} {η e : ℝ} (hη : 0 < η) (he : 0 ≤ e)
    {f g : ℝ≥0 → Ell3Dec} (hn : J1Near (2 * M + 1) e f g) (he1 : e ≤ 1) :
    approxHeight M η f ≤ approxHeight M η g + (1 + (M : ℝ) / η) * e := by
  obtain ⟨c, hc, hfg⟩ := hn
  apply ciSup_le
  intro t
  by_cases ht : 2 * (M : ℝ) ≤ t
  · rw [timeWeight_zero ht, zero_mul]
    exact add_nonneg (approxHeight_nonneg M η g) (by positivity)
  let s := c.symm t
  have hct : c s = t := c.apply_symm_apply t
  have hcs := hc s
  rw [hct] at hcs
  have hs : s ≤ 2 * M + 1 := by
    change (s : ℝ) ≤ ((2 * M + 1 : ℝ≥0) : ℝ)
    push_cast
    rw [NNReal.dist_eq, abs_le] at hcs
    linarith
  have hw := (timeWeight_lipschitz M).dist_le_mul t s
  rw [NNReal.coe_one, one_mul, Real.dist_eq] at hw
  have hwt := (abs_le.mp (hw.trans hcs)).2
  have hm := (massWeight_lipschitz hη).dist_le_mul (f t 0) (g s 0)
  have heval := (NodeB2.lipschitz_eval 0).dist_le_mul (f t) (g s)
  have hfgs := hfg s hs
  rw [hct] at hfgs
  simp only [NNReal.coe_one, one_mul] at heval
  rw [Real.dist_eq] at hm
  have hme := abs_le.mp (le_trans hm
    (mul_le_mul_of_nonneg_left (heval.trans hfgs) (NNReal.coe_nonneg _)))
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hη.le)] at hme
  calc
    _ = timeWeight M t * (massWeight η (f t 0) - massWeight η (g s 0)) +
          (timeWeight M t - timeWeight M s) * massWeight η (g s 0) +
            timeWeight M s * massWeight η (g s 0) := by ring
    _ ≤ (M : ℝ) * (η⁻¹ * e) + e * 1 + approxHeight M η g := by
      refine add_le_add (add_le_add ?_ ?_) ?_
      · exact le_trans (mul_le_mul_of_nonneg_left hme.2 (timeWeight_nonneg M t))
          (mul_le_mul_of_nonneg_right (timeWeight_le M t) (by positivity))
      · exact le_trans (mul_le_mul_of_nonneg_right hwt (massWeight_nonneg η _))
          (mul_le_mul_of_nonneg_left (massWeight_le_one η _) he)
      · exact le_ciSup (approxHeight_bdd M η g) s
    _ = _ := by ring

/-- The soft height approximation is continuous in the Skorokhod topology. -/
theorem continuous_approxHeight (M : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    Continuous (fun f : CadlagPath Ell3Dec => approxHeight M η f) := by
  apply continuous_iff_seqContinuous.mpr
  intro f g h
  have hj := CadlagPath.tendsto_nhds_iff_j1Tendsto.mp h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let e := min 1 (ε / (2 * (1 + (M : ℝ) / η)))
  have he : 0 < e := by dsimp [e]; positivity
  filter_upwards [j1Tendsto_iff_j1Near.mp hj (2 * M + 1 + 1) e he] with n hn
  have he1 : e ≤ 1 := min_le_left _ _
  have h1 := approxHeight_le_add hη he.le (hn.mono le_self_add le_rfl) he1
  have h2 := approxHeight_le_add hη he.le (hn.symm (δ := 1) (by simpa using he1)) he1
  have he2 : (1 + (M : ℝ) / η) * e ≤ ε / 2 := by
    have H : 0 < 1 + (M : ℝ) / η := by positivity
    calc
      _ ≤ (1 + (M : ℝ) / η) * (ε / (2 * (1 + (M : ℝ) / η))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) H.le
      _ = ε / 2 := by field_simp
  change dist (approxHeight M η (f n)) (approxHeight M η g) < ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Corollary27Proof
end PlanarMapsGrowthFragmentations
