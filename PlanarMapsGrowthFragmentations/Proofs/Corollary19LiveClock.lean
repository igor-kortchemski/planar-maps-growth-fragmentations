/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary19StoppedClocks
public import PlanarMapsGrowthFragmentations.Proofs.Corollary19ClockErrors
public import PlanarMapsGrowthFragmentations.Layers.AbsoluteClock
public import PlanarMapsGrowthFragmentations.Paths.InverseSamplingClock

/-!
# Local convergence of the centered absolute peeling clock
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.Corollary19Node

open K4InverseSampling Corollary18Node

/-- A common peeling coupling and the stopped-error bounds at positive rational
parameters give the centered absolute-height clock throughout the live interval. -/
theorem tendstoUniformlyOn_centered_twig_height
    {A : PeelingAlgorithm} (hA : A.IsLayers) {T : ℕ → Triangulation} {u : Ulam}
    {p : ℕ → ℕ} (hp : ∀ n, 0 < p n) (htop : Tendsto p atTop atTop)
    {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {ζ : ℝ≥0∞}
    (hpos : ∀ V ∈ beforeAbsorption ζ, ∃ d > 0, ∀ t ≤ V, d ≤ x t)
    (hpath : J1Tendsto (fun n => meshPath ((p n : ℝ≥0) ^ (3 / 2 : ℝ))
      (fun i => ((A.cycle (T n) u i).length : ℝ) / p n)) x)
    (hbad : ∀ (ε δ b B : ℚ) (L : ℕ), 0 < ε → 0 < δ → 0 < b → b ≤ B →
      ∀ᶠ n in atTop, T n ∉ badStoppedClock A (p n) u ε L δ b B) :
    ∀ R ∈ beforeAbsorption ζ, TendstoUniformlyOn (fun n (t : ℝ≥0) =>
      ((absoluteHeight A (T n) u ⌊(p n : ℝ) ^ (3 / 2 : ℝ) * t⌋₊ : ℝ) -
        absoluteHeight A (T n) u 0) / √(p n : ℝ))
      (fun t => (aTri : ℝ) * ∫ v in (0 : ℝ)..(t : ℝ), 1 / x v.toNNReal) atTop (Iic R) := by
  intro R hR
  obtain ⟨V, hRV, hV⟩ := exists_between (show (R : ℝ≥0∞) < ζ from hR)
  have hVfin : V ≠ ⊤ := (hV.trans_le le_top).ne
  let V₀ := V.toNNReal
  have hRV₀ : R < V₀ := ENNReal.coe_lt_coe.mp
    (by simpa only [V₀, ENNReal.coe_toNNReal hVfin] using hRV)
  have hV₀ : V₀ ∈ beforeAbsorption ζ := by
    simpa only [V₀, beforeAbsorption, mem_ofPred_eq, ENNReal.coe_toNNReal hVfin] using hV
  obtain ⟨d, hd, hdx⟩ := hpos V₀ hV₀
  obtain ⟨ε, hε, hεd⟩ := exists_rat_btwn (show (0 : ℝ) < d / 2 by positivity)
  have hεQ : 0 < ε := by exact_mod_cast hε
  let a (n : ℕ) : ℝ≥0 := (p n : ℝ≥0) ^ (3 / 2 : ℝ)
  let P (n i : ℕ) := (A.cycle (T n) u i).length
  let H (n i : ℕ) := (Twigs.minOn (T n).toRootedMap (A.cycle (T n) u i)).toNat
  have ha (n : ℕ) : 0 < a n := NNReal.rpow_pos (by exact_mod_cast hp n)
  have hpath' := hpath
  obtain ⟨c, hc, hcomp⟩ := hpath
  have hread :
      ∀ᶠ n in atTop, ∀ i ≤ ⌊(p n : ℝ) ^ (3 / 2 : ℝ) * R⌋₊, (ε : ℝ) < (P n i : ℝ) / p n := by
    have hgap : 0 < (V₀ : ℝ) - R := sub_pos.mpr (NNReal.coe_lt_coe.mpr hRV₀)
    filter_upwards [Metric.tendstoUniformly_iff.mp
      (K4Clocks.tendstoUniformly_orderIso_symm hc) ((V₀ : ℝ) - R) hgap,
      Metric.tendstoUniformlyOn_iff.mp (hcomp V₀) (d / 2) (half_pos hd)] with n hc hx i hi
    let r : ℝ≥0 := (i : ℝ≥0) / a n
    have hr : r ≤ R := by
      have hh := (Nat.le_floor_iff (by positivity)).mp hi
      apply (div_le_iff₀ (ha n)).mpr
      exact NNReal.coe_le_coe.mp (by simpa only [a, NNReal.coe_rpow, NNReal.coe_natCast,
        NNReal.coe_mul, mul_comm] using hh)
    let s := (c n).symm r
    have hs : s ≤ V₀ := by
      have hh := hc r
      rw [id_eq, NNReal.dist_eq] at hh
      exact NNReal.coe_le_coe.mp (by
        linarith [(abs_lt.mp hh).1, NNReal.coe_le_coe.mpr hr])
    have hv := hx s hs
    rw [show c n s = r from (c n).apply_symm_apply _, meshPath_index (ha n), Real.dist_eq] at hv
    exact (hεd.trans (by linarith [(abs_lt.mp hv).2, hdx s hs] : d / 2 < (P n i : ℝ) / p n))
  have hstart : Tendsto (fun n => (P n 0 : ℝ) / p n) atTop (𝓝 (x 0)) := by
    rw [Metric.tendsto_nhds]
    intro e he
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hcomp 0) e he] with n hn
    have hc0 : c n 0 = 0 := by simpa only [bot_eq_zero] using (c n).map_bot
    simpa only [dist_comm, hc0, meshPath, mul_zero, Nat.floor_zero, P] using hn 0 le_rfl
  have hstartpos := hd.trans_le (hdx 0 zero_le)
  obtain ⟨b, hb, hbx⟩ := exists_rat_btwn hstartpos
  obtain ⟨B, hxB⟩ := exists_rat_gt (x 0)
  have hbQ : 0 < b := by exact_mod_cast hb
  have hBQ : b ≤ B := by exact_mod_cast (hbx.trans hxB).le
  obtain ⟨L, hL⟩ := exists_nat_ge R
  have herr (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ n in atTop, ∀ i ≤ ⌊(p n : ℝ) ^ (3 / 2 : ℝ) * R⌋₊,
        let j := stoppedIndex (P n) (ε * p n) i
        |(H n j : ℝ) - H n 0 - (aTri : ℝ) * (∑ k ∈ Finset.range j, 1 / (P n k : ℝ))| ≤
          δ * √(p n : ℝ) := by
    obtain ⟨q, hq, hqδ⟩ := exists_rat_btwn hδ
    have hqQ : 0 < q := by exact_mod_cast hq
    filter_upwards [hbad ε q b B L hεQ hqQ hbQ hBQ, hstart.eventually_const_lt hbx,
      hstart.eventually_lt_const hxB] with n hn hlo hhi i hi
    have hpn : (0 : ℝ) < p n := by exact_mod_cast hp n
    have hbirth : BirthPerimeterIn A u (p n) b B (T n) :=
      ⟨((lt_div_iff₀ hpn).mp hlo).le, ((div_lt_iff₀ hpn).mp hhi).le⟩
    have hiL : i ≤ ⌊(p n : ℝ) ^ (3 / 2 : ℝ) * (L : ℝ≥0)⌋₊ :=
      hi.trans (Nat.floor_mono
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hL) (by positivity)))
    apply le_trans ?_ (mul_le_mul_of_nonneg_right hqδ.le (Real.sqrt_nonneg _))
    exact le_of_not_gt fun hj => hn ⟨hbirth, i, hiL, hj⟩
  have hfin : ∀ᶠ n in atTop, ∀ i ≤ ⌊(p n : ℝ) ^ (3 / 2 : ℝ) * R⌋₊,
      absoluteHeight A (T n) u i = H n i := by
    filter_upwards [hread] with n hn i hi
    apply absoluteHeight_eq hA
    rw [ne_eq, Twigs.minOn_eq_top_iff]
    intro hl
    have hh := hn i hi
    change (ε : ℝ) < ((A.cycle (T n) u i).length : ℝ) / p n at hh
    simp only [hl, List.length_nil, Nat.cast_zero, zero_div] at hh
    exact hε.not_gt hh
  by_cases hR₀ : R = 0
  · subst R
    rw [Metric.tendstoUniformlyOn_iff]
    intro e he
    exact Eventually.of_forall fun n t ht => by
      have hz : t = 0 := le_antisymm ht zero_le
      simpa only [hz, NNReal.coe_zero, mul_zero, Nat.floor_zero, sub_self, zero_div,
        intervalIntegral.integral_same, dist_self] using he
  have hlo : ∀ᶠ n in atTop, ∀ i < ⌊(p n : ℝ) ^ (3 / 2 : ℝ) * R⌋₊,
      (ε : ℝ) * p n < (P n i : ℝ) := by
    filter_upwards [hread] with n hn i hi
    exact (lt_div_iff₀ (by exact_mod_cast hp n)).mp (hn i hi.le)
  have h := tendstoUniformlyOn_centered_height_of_errors hp htop hx hpath' hε
    (pos_of_ne_zero hR₀) (fun t ht => hεd.trans ((half_lt_self hd).trans_le
      (hdx t (ht.le.trans hRV₀.le)))) hlo herr
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro e he
  filter_upwards [h e he, hfin] with n hn hf t ht
  have hi : ⌊(p n : ℝ) ^ (3 / 2 : ℝ) * t⌋₊ ≤ ⌊(p n : ℝ) ^ (3 / 2 : ℝ) * R⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) (by positivity))
  rw [hf _ hi, hf 0 (Nat.zero_le _)]
  exact hn t ht

end PlanarMapsGrowthFragmentations.Corollary19Node
