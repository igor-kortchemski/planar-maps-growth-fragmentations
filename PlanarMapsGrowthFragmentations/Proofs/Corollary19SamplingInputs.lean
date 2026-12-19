/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary19LiveCoupling
public import PlanarMapsGrowthFragmentations.Proofs.Corollary19CommonJumps

/-!
# Limit and tail conditions for absolute-height inverse sampling
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.Corollary19Node

open K4InverseSampling Corollary18Node Proposition12Node LampertiPath

/-- The factor multiplying height time in the Lamperti transform is positive. -/
theorem height_speed_pos : 0 < 2 * tTri / aTri :=
  div_pos peelingSpeed_pos (by unfold aTri; positivity)

/-- A late tail and local Skorokhod convergence control all subsequent sizes after the
discrete career first becomes small. -/
theorem smallAfterEntrance_of_late_tail {a : ℕ → ℝ≥0} (ha : ∀ n, 0 < a n)
    {w : ℕ → ℕ → ℝ} {x : ℝ≥0 → ℝ} {ζ : ℝ≥0∞}
    (hj : J1Tendsto (fun n => meshPath (a n) (w n)) x)
    (hpos : ∀ V ∈ beforeAbsorption ζ, ∃ d > 0, ∀ t ≤ V, d ≤ x t)
    (hsmall : SmallBeforeAbsorption ζ x)
    (htail : ∀ δ > (0 : ℝ), ∃ V : ℝ≥0, ∀ᶠ n in atTop, ∀ t ≥ V,
      |meshPath (a n) (w n) t| ≤ δ) : SmallAfterEntrance w := by
  intro δ hδ
  obtain ⟨V, hV, _, hs⟩ := hsmall (δ / 2) (half_pos hδ)
  obtain ⟨d, hd, hp⟩ := hpos V hV
  obtain ⟨R, hR⟩ := htail δ hδ
  obtain ⟨c, hc, hvalues⟩ := hj
  let e := min (δ / 2) (d / 3)
  have he : 0 < e := lt_min (half_pos hδ) (by positivity)
  refine ⟨d / 3, by positivity, ?_⟩
  filter_upwards [hR, Metric.tendstoUniformly_iff.mp
    (K4Clocks.tendstoUniformly_orderIso_symm hc) 1 zero_lt_one,
    Metric.tendstoUniformlyOn_iff.mp (hvalues (R + 1)) e he] with n hn ht hval i j hij hi
  let r (k : ℕ) := (k : ℝ≥0) / a n
  let s (k : ℕ) := (c n).symm (r k)
  have hr : Monotone r := fun i j h =>
    div_le_div_of_nonneg_right (by exact_mod_cast h) zero_le
  have hsmono : Monotone s := (c n).symm.monotone.comp hr
  by_cases hh : R ≤ r j
  · simpa only [r, meshPath_index (ha n)] using hn (r j) hh
  have hsR : s j ≤ R + 1 := by
    have hh' := ht (r j)
    rw [id_eq, NNReal.dist_eq] at hh'
    have hlt : (r j : ℝ) < R := NNReal.coe_lt_coe.mpr (lt_of_not_ge hh)
    exact_mod_cast (show (s j : ℝ) ≤ (R : ℝ) + 1 by linarith [(abs_lt.mp hh').1])
  have herr (k : ℕ) (hk : k ≤ j) : |x (s k) - w n k| < e := by
    have h := hval (s k) ((hsmono hk).trans hsR)
    change dist (x (s k)) (meshPath (a n) (w n) (c n (s k))) < e at h
    rw [show c n (s k) = (k : ℝ≥0) / a n from (c n).apply_symm_apply _,
      meshPath_index (ha n), Real.dist_eq] at h
    exact h
  have hsV : V < s i := by
    by_contra! h
    have hlow := hp _ h
    have hnear := (abs_lt.mp (herr i hij)).2
    have he' : e ≤ d / 3 := min_le_right _ _
    linarith
  have hsmall' := hs _ (hsV.le.trans (hsmono hij))
  have hnear := herr j le_rfl
  have he' : e ≤ δ / 2 := min_le_left _ _
  have hdist := abs_sub_le (w n j) (x (s j)) 0
  rw [sub_zero, sub_zero, abs_sub_comm (w n j)] at hdist
  linarith

private theorem before_twigLifetime_rescale {z : ℝ≥0} (hz : 0 < z)
    {y : ℝ≥0 → ℝ} {s : ℝ≥0} :
    s ∈ beforeAbsorption (twigLifetime z y) ↔
      s / z ^ (3 / 2 : ℝ) ∈ beforeAbsorption (rootLifetime y) := by
  have hd : 0 < z ^ (3 / 2 : ℝ) := NNReal.rpow_pos hz
  change _ ↔ ((s / z ^ (3 / 2 : ℝ) : ℝ≥0) : ℝ≥0∞) < _
  rw [ENNReal.coe_div hd.ne',
    ENNReal.div_lt_iff (Or.inl (by exact_mod_cast hd.ne')) (Or.inl ENNReal.coe_ne_top)]
  rfl

/-- The rescaled peeling cell becomes small at the end of its live interval. -/
theorem smallBeforeAbsorption_scaled_twig {z : ℝ≥0} (hz : 0 < z)
    {y : ℝ≥0 → ℝ} (hy : IsCadlag y) (hd : Tendsto y atTop atBot) :
    SmallBeforeAbsorption (twigLifetime z y) (scaled (3 / 2) y z (2 * tTri)) := by
  intro ε hε
  let a := z ^ (3 / 2 : ℝ)
  have ha : 0 < a := NNReal.rpow_pos hz
  have hzR : (0 : ℝ) < z := NNReal.coe_pos.mpr hz
  obtain ⟨V, hV, hV₀, hVsmall⟩ :=
    smallBeforeAbsorption_cellXTilde hy hd (ε / z) (div_pos hε hzR)
  refine ⟨V * a, (before_twigLifetime_rescale hz).2
    (by change V * a / a ∈ beforeAbsorption (rootLifetime y)
        rwa [mul_div_cancel_right₀ _ ha.ne']), mul_pos hV₀ ha, ?_⟩
  intro t ht
  have he : scaled (3 / 2) y z (2 * tTri) t = (z : ℝ) * cellXTilde y (2 * tTri * (t / a)) := by
    have harg : z ^ (-(3 / 2 : ℝ)) * (2 * tTri) * t = (2 * tTri) * (t / a) := by
      simp only [a, NNReal.rpow_neg, div_eq_mul_inv]
      ac_rfl
    rw [scaled, harg]
    rfl
  rw [he, abs_mul, abs_of_pos hzR]
  exact (mul_lt_mul_of_pos_left (hVsmall _ ((le_div_iff₀ ha).mpr ht)) hzR).trans_eq
    (mul_div_cancel₀ _ hzR.ne')

/-- A ranked peeling jump has positive age strictly before the live clock ends. -/
theorem rankedJump_before_twigLifetime {z : ℝ≥0} (hz : 0 < z) {y : ℝ≥0 → ℝ}
    (hy : IsCadlag y) (hlife : lifetime (3 / 2) y ≠ ⊤)
    {x : ℝ≥0 → ℝ} (hx : x = scaled (3 / 2) y z (2 * tTri))
    (hreg : CellPathRegularity x) {j : ℕ} {s : ℝ≥0} (hs : IsRankedJump x j s) :
    0 < s ∧ s ∈ beforeAbsorption (twigLifetime z y) := by
  have hs₀ : 0 < s := pos_of_ne_zero (by
    rintro rfl
    have he := hs.1
    simp [drop, leftLim_eq_of_isBot isBot_zero] at he)
  obtain ⟨V, hV, hpos, hzero, hdrop⟩ := hreg.2.2.2.1
  have he : CellScale.absorptionTime x = V := by
    have hset : {t | x t = 0} = Ici V := by
      ext t
      exact ⟨fun h => le_of_not_gt fun ht => (hpos t ht).ne' h, hzero t⟩
    rw [CellScale.absorptionTime, hset, csInf_Ici]
  have hζ : twigLifetime z y = (V : ℝ≥0∞) := by
    rw [hx, CellScale.absorptionTime_scaled' hy hlife hz peelingSpeed_pos] at he
    rw [← he, twigLifetime, rootLifetime]
    conv_rhs =>
      rw [ENNReal.coe_mul, ENNReal.coe_div peelingSpeed_pos.ne', ENNReal.coe_toNNReal hlife]
    simp only [div_eq_mul_inv]
    ac_rfl
  refine ⟨hs₀, ?_⟩
  change (s : ℝ≥0∞) < twigLifetime z y
  rw [hζ, ENNReal.coe_lt_coe]
  by_contra! h
  rcases h.eq_or_lt with rfl | h
  · exact hs.1.ne' hdrop
  · exact hs.1.ne' (drop_eq_zero_of_absorbed hzero h)

/-- The scaled size is determined by the value at age zero, so the common-height
identification applies to any scaled representation provided by the coupling. -/
theorem inverseClockPath_cell_and_birthAge {y : Ulam → ℝ≥0 → ℝ}
    (hy : CellLaw.Measurable.RegularCellDrivers (3 / 2) y)
    (hy' : CellLaw.Measurable.RegularCellDrivers (1 / 2) y) {u : Ulam} {z : ℝ≥0}
    (hx : cell (3 / 2) (2 * tTri) y u = scaled (3 / 2) (y u) z (2 * tTri)) :
    inverseClockPath (twigLifetime z (y u)) (twigLimitHeight z (y u))
      (cell (3 / 2) (2 * tTri) y u) = cell (1 / 2) (2 * tTri / aTri) y u ∧
    ∀ j, birthAge (1 / 2) (2 * tTri / aTri) y (j :: u) =
      (twigLimitHeight z (y u) (birthAge (3 / 2) (2 * tTri) y (j :: u)).toNNReal : ℝ≥0∞) := by
  obtain ⟨z', _, hx', hi, hb⟩ := cell_heightClock_matches hy hy' u
  have he := congrFun (hx.symm.trans hx') 0
  simp only [scaled, mul_zero, lamperti_zero (hy.cadlag u) (hy.zero u), mul_one] at he
  have hzz : z = z' := NNReal.coe_injective he
  subst z'
  exact ⟨hi, hb⟩

end PlanarMapsGrowthFragmentations.Corollary19Node
