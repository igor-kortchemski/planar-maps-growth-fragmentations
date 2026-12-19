/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary18Sampling
public import PlanarMapsGrowthFragmentations.Proofs.Corollary18Lamperti
public import PlanarMapsGrowthFragmentations.Proofs.Proposition12Cutoff
public import PlanarMapsGrowthFragmentations.Layers.AbsoluteClock
public import PlanarMapsGrowthFragmentations.Limit.TwigLimitSingle

/-!
# Applying inverse sampling to the live twig clock
-/

@[expose] public section

open Set Filter Topology
open scoped ENNReal NNReal Classical

namespace PlanarMapsGrowthFragmentations.Corollary18Node

open K4InverseSampling K4Clocks Proposition12Node Corollary19Node Twigs LampertiPath Lemma17Node

private theorem scale_before {z : ℝ≥0} (hz : 0 < z)
    {y : ℝ≥0 → ℝ} (t : ℝ≥0) :
    t ∈ beforeAbsorption (twigLifetime z y) ↔
      t / z ^ (3 / 2 : ℝ) ∈ beforeAbsorption (rootLifetime y) := by
  have ha : 0 < z ^ (3 / 2 : ℝ) := NNReal.rpow_pos hz
  change _ ↔ ((t / z ^ (3 / 2 : ℝ) : ℝ≥0) : ℝ≥0∞) < _
  rw [ENNReal.coe_div ha.ne',
    ENNReal.div_lt_iff (Or.inl (by exact_mod_cast ha.ne')) (Or.inl ENNReal.coe_ne_top)]
  rfl

private theorem scale_peelingPath {z : ℝ≥0} {y : ℝ≥0 → ℝ} (t : ℝ≥0) :
    scaled (3 / 2) y z (2 * tTri) t =
      (z : ℝ) * cellXTilde y (2 * tTri * (t / z ^ (3 / 2 : ℝ))) := by
  simp only [scaled, cellXTilde, NNReal.rpow_neg, div_eq_mul_inv]
  congr 2
  ac_rfl

/-- Before absorption the scaled path has a positive lower bound on each compact interval. -/
theorem scaled_twig_posLowerBound {z : ℝ≥0} (hz : 0 < z)
    {y : ℝ≥0 → ℝ} (hy : IsCadlag y) {V : ℝ≥0}
    (hV : V ∈ beforeAbsorption (twigLifetime z y)) :
    ∃ d > 0, ∀ t ≤ V, d ≤ scaled (3 / 2) y z (2 * tTri) t := by
  obtain ⟨d, hd, hl⟩ := cellXTilde_posLowerBound hy ((scale_before hz V).mp hV)
  exact ⟨(z : ℝ) * d, mul_pos (NNReal.coe_pos.mpr hz) hd, fun t ht => by
    rw [scale_peelingPath]
    exact mul_le_mul_of_nonneg_left (hl _ (div_le_div_of_nonneg_right ht zero_le)) z.2⟩

/-- The limit size becomes arbitrarily small before absorption and stays small afterwards. -/
theorem smallBeforeAbsorption_twigScaled {z : ℝ≥0} (hz : 0 < z)
    {y : ℝ≥0 → ℝ} (hy : IsCadlag y) (hdecay : Tendsto y atTop atBot) :
    SmallBeforeAbsorption (twigLifetime z y) (scaled (3 / 2) y z (2 * tTri)) := by
  intro ε hε
  let d := z ^ (3 / 2 : ℝ)
  have hd : 0 < d := NNReal.rpow_pos hz
  have hzR : (0 : ℝ) < z := NNReal.coe_pos.mpr hz
  obtain ⟨T, hT, hTpos, hsmall⟩ := smallBeforeAbsorption_cellXTilde hy hdecay
    (ε / z) (div_pos hε hzR)
  have hdiv : T * d / d = T := mul_div_cancel_right₀ _ hd.ne'
  refine ⟨T * d, (scale_before hz _).mpr (by rwa [hdiv]), mul_pos hTpos hd, ?_⟩
  intro t ht
  have hTt : T ≤ t / d := (le_div_iff₀ hd).mpr ht
  rw [scale_peelingPath, abs_mul, abs_of_nonneg hzR.le, ← lt_div_iff₀' hzR]
  exact hsmall _ hTt

/-- A path with a positive lower bound on live compacts and small terminal values transfers
the small-entrance estimate to mesh paths with a uniform late tail. -/
theorem smallAfterEntrance_of_liveJ1 {a : ℕ → ℝ≥0} (ha : ∀ n, 0 < a n)
    {P : ℕ → ℕ → ℝ} {x : ℝ≥0 → ℝ} {ζ : ℝ≥0∞}
    (hj : J1Tendsto (fun n => meshPath (a n) (P n)) x)
    (hpos : ∀ V ∈ beforeAbsorption ζ, ∃ d > 0, ∀ t ≤ V, d ≤ x t)
    (hEnd : SmallBeforeAbsorption ζ x)
    (htail : ∀ δ > (0 : ℝ), ∃ V : ℝ≥0, ∀ᶠ n in atTop, ∀ t ≥ V,
      |meshPath (a n) (P n) t| ≤ δ) : SmallAfterEntrance P := by
  intro δ hδ
  obtain ⟨R, hR, hRp, hsmall⟩ := hEnd (δ / 2) (half_pos hδ)
  obtain ⟨d, hd, hlow⟩ := hpos R hR
  obtain ⟨V, hV⟩ := htail δ hδ
  let W := max R V + 1
  obtain ⟨c, hc, hcomp⟩ := hj
  refine ⟨d / 2, half_pos hd, ?_⟩
  filter_upwards [hV, Metric.tendstoUniformly_iff.mp hc 1 zero_lt_one,
    Metric.tendstoUniformlyOn_iff.mp (hcomp W) (min (d / 2) (δ / 2))
      (lt_min (half_pos hd) (half_pos hδ))] with n hn hnear hclose i j hij hi
  let s := (c n).symm ((i : ℝ≥0) / a n)
  let t := (c n).symm ((j : ℝ≥0) / a n)
  have hs : R < s := by
    by_contra! h
    have hh := hclose s (h.trans ((le_max_left R V).trans (le_self_add ..)))
    have he : c n s = (i : ℝ≥0) / a n := (c n).apply_symm_apply _
    rw [he, meshPath_index (ha n), Real.dist_eq] at hh
    linarith [(abs_lt.mp (hh.trans_le (min_le_left _ _))).2, hlow s h]
  have hst : s ≤ t :=
    (c n).symm.monotone (div_le_div_of_nonneg_right (by exact_mod_cast hij) zero_le)
  have ht : c n t = (j : ℝ≥0) / a n := (c n).apply_symm_apply _
  by_cases htW : t ≤ W
  · have hh := hclose t htW
    rw [ht, meshPath_index (ha n), Real.dist_eq] at hh
    rw [abs_sub_comm] at hh
    have he := (abs_sub_abs_le_abs_sub (P n j) (x t)).trans (hh.trans_le
      (min_le_right _ _)).le
    linarith [hsmall t (hs.le.trans hst)]
  · have hh := hnear t
    rw [id_eq, NNReal.dist_eq] at hh
    have hvt : V ≤ c n t := by
      apply NNReal.coe_le_coe.mp
      have h := NNReal.coe_lt_coe.mpr (lt_of_not_ge htW)
      push_cast [W] at h
      linarith [(abs_lt.mp hh).2, le_max_right (R : ℝ) (V : ℝ)]
    simpa only [ht, meshPath_index (ha n)] using hn (c n t) hvt

/-- Local convergence of the absolute clock gives local convergence of the relative
clock, since live cycles have relative and centered absolute heights within one. -/
theorem tendstoUniformlyOn_relative_of_absolute {A : PeelingAlgorithm} (hA : A.IsLayers)
    (T : ℕ → Triangulation) (u : Ulam) {p : ℕ → ℕ} (hp : ∀ n, 0 < p n)
    (htop : Tendsto p atTop atTop) {ζ : ℝ≥0∞} {x : ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ≥0}
    (hj : J1Tendsto (fun n => meshPath (twigRate (p n))
      (fun i => ((A.cycle (T n) u i).length : ℝ) / p n)) x)
    (hpos : ∀ V ∈ beforeAbsorption ζ, ∃ d > 0, ∀ t ≤ V, d ≤ x t)
    (hh : ∀ R ∈ beforeAbsorption ζ, TendstoUniformlyOn (fun n (t : ℝ≥0) =>
      ((absoluteHeight A (T n) u ⌊(p n : ℝ) ^ (3 / 2 : ℝ) * t⌋₊ : ℝ) -
        absoluteHeight A (T n) u 0) / √(p n : ℝ)) (fun t => (b t : ℝ)) atTop (Iic R)) :
    ∀ R ∈ beforeAbsorption ζ, TendstoUniformlyOn (fun n =>
      meshPath (twigRate (p n)) (fun k => (twigHeight A (T n) u k : ℝ≥0) /
        NNReal.sqrt (p n))) b atTop (Iic R) := by
  intro R hR
  obtain ⟨V, hRV, hV⟩ := exists_between (show (R : ℝ≥0∞) < ζ from hR)
  have hVfin : V ≠ ⊤ := (hV.trans_le le_top).ne
  let V₀ := V.toNNReal
  have hRV₀ : R < V₀ := ENNReal.coe_lt_coe.mp
    (by simpa only [V₀, ENNReal.coe_toNNReal hVfin] using hRV)
  have hV₀ : V₀ ∈ beforeAbsorption ζ := by
    simpa only [V₀, beforeAbsorption, mem_ofPred_eq, ENNReal.coe_toNNReal hVfin] using hV
  obtain ⟨d, hd, hl⟩ := hpos V₀ hV₀
  obtain ⟨c, hc, hcomp⟩ := hj
  have hne : ∀ᶠ n in atTop, ∀ t ∈ Iic R,
      A.cycle (T n) u ⌊(p n : ℝ) ^ (3 / 2 : ℝ) * t⌋₊ ≠ [] := by
    have hgap : 0 < (V₀ : ℝ) - R := sub_pos.mpr (NNReal.coe_lt_coe.mpr hRV₀)
    filter_upwards [Metric.tendstoUniformly_iff.mp
      (tendstoUniformly_orderIso_symm hc) ((V₀ : ℝ) - R) hgap,
      Metric.tendstoUniformlyOn_iff.mp (hcomp V₀) (d / 2) (half_pos hd)] with n hc hx t ht
    let s := (c n).symm t
    have hs : s ≤ V₀ := by
      have h := hc t
      rw [id_eq, NNReal.dist_eq] at h
      exact NNReal.coe_le_coe.mp (by linarith [(abs_lt.mp h).1, NNReal.coe_le_coe.mpr ht])
    have hv := hx s hs
    rw [show c n s = t from (c n).apply_symm_apply _, Real.dist_eq] at hv
    have hrate := twigRate_eq (Nat.succ_le_of_lt (hp n))
    intro he
    rw [meshPath_eq_natFloorPath, natFloorPath, hrate, he] at hv
    simp only [List.length_nil, Nat.cast_zero, zero_div, sub_zero] at hv
    linarith [(abs_lt.mp hv).1, (abs_lt.mp hv).2, hl s hs]
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have ha : Tendsto (fun n => (1 : ℝ) / √(p n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp htop))
  filter_upwards [hne, (Metric.tendstoUniformlyOn_iff.mp (hh R hR)) (ε / 2) (half_pos hε),
    ha.eventually_lt_const (half_pos hε)] with n hn hhr hs t ht
  let i := ⌊(p n : ℝ) ^ (3 / 2 : ℝ) * t⌋₊
  let H (j : ℕ) := (minOn (T n).toRootedMap (A.cycle (T n) u j)).toNat
  have hc : A.cycle (T n) u i ≠ [] := hn t ht
  have h0 : A.cycle (T n) u 0 ≠ [] := by
    simpa only [NNReal.coe_zero, mul_zero, Nat.floor_zero] using hn 0 (mem_Iic.mpr zero_le)
  have hm := twigHeight_compare hA hc
  have hlo : (H 0 : ℝ) + twigHeight A (T n) u i ≤ H i := by exact_mod_cast hm.1
  have hhi : (H i : ℝ) ≤ H 0 + twigHeight A (T n) u i + 1 := by exact_mod_cast hm.2
  have hspos : 0 < √(p n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp n)
  have ho : |(twigHeight A (T n) u i : ℝ) / √(p n : ℝ) -
        ((H i : ℝ) - H 0) / √(p n : ℝ)| ≤ 1 / √(p n : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hspos]
    apply div_le_div_of_nonneg_right _ hspos.le
    apply abs_le.mpr
    constructor <;> linarith
  have hi : absoluteHeight A (T n) u i = H i :=
    absoluteHeight_eq hA (by rw [ne_eq, minOn_eq_top_iff]; exact hc)
  have he : absoluteHeight A (T n) u 0 = H 0 :=
    absoluteHeight_eq hA (by rw [ne_eq, minOn_eq_top_iff]; exact h0)
  rw [NNReal.dist_eq, abs_sub_comm, meshPath_eq_natFloorPath, natFloorPath]
  have hrate := twigRate_eq (Nat.succ_le_of_lt (hp n))
  simp only [hrate, NNReal.coe_div, Real.coe_sqrt, NNReal.coe_natCast]
  change |(twigHeight A (T n) u i : ℝ) / √(p n : ℝ) - b t| < ε
  have hclose := hhr t ht
  rw [dist_comm] at hclose
  change dist (((absoluteHeight A (T n) u i : ℝ) - absoluteHeight A (T n) u 0) /
    √(p n : ℝ)) (b t : ℝ) < ε / 2 at hclose
  rw [hi, he, Real.dist_eq] at hclose
  have htri := abs_sub_le ((twigHeight A (T n) u i : ℝ) / √(p n : ℝ))
    (((H i : ℝ) - H 0) / √(p n : ℝ)) (b t : ℝ)
  linarith only [htri, hs, ho, hclose]

/-- Ranked positive drops occur at strictly positive ages in the live part of the scaled
peeling path. -/
theorem rankedJump_in_live_scaled {z : ℝ≥0} (hz : 0 < z)
    {y x : ℝ≥0 → ℝ} (hy : IsCadlag y) (hx : CellPathRegularity x)
    (he : x = scaled (3 / 2) y z (2 * tTri))
    {j : ℕ} {s : ℝ≥0} (hs : IsRankedJump x j s) :
    0 < s ∧ s ∈ beforeAbsorption (twigLifetime z y) := by
  obtain ⟨_, _, _, ⟨R, hR, hpos, hzero, habs⟩, -⟩ := hx
  have hpos' (t : ℝ≥0) (ht : t ∈ beforeAbsorption (twigLifetime z y)) : 0 < x t := by
    obtain ⟨d, hd, hl⟩ := scaled_twig_posLowerBound hz hy ht
    rw [he]
    exact hd.trans_le (hl _ le_rfl)
  have hzero' (t : ℝ≥0) (ht : ¬ t ∈ beforeAbsorption (twigLifetime z y)) : x t = 0 := by
    have hh := not_lt.mp fun h => ht ((scale_before hz _).mpr (before_rootLifetime_iff.mpr h))
    rw [he, scale_peelingPath, cellXTilde, lamperti_eq_zero hh, mul_zero]
  have hRζ : (R : ℝ≥0∞) = twigLifetime z y := by
    apply le_antisymm
    · by_contra! h
      have hfin : twigLifetime z y ≠ ⊤ := (h.trans_le le_top).ne
      let t := (twigLifetime z y).toNNReal
      have ht : (t : ℝ≥0∞) = twigLifetime z y := ENNReal.coe_toNNReal hfin
      have hlt : t < R := ENNReal.coe_lt_coe.mp (ht.symm ▸ h)
      have hnot : ¬ t ∈ beforeAbsorption (twigLifetime z y) := by
        change ¬ (t : ℝ≥0∞) < twigLifetime z y
        rw [ht]
        exact lt_irrefl _
      exact (hpos _ hlt).ne' (hzero' _ hnot)
    · by_contra! h
      exact (hpos' R h).ne' (hzero R le_rfl)
  have hs0 : 0 < s := by
    by_contra! h
    obtain rfl : s = 0 := le_antisymm h zero_le
    have hlim : 𝓝[<] (0 : ℝ≥0) = ⊥ := by simp
    have hh : drop x 0 = 0 := by simp [drop, leftLim_eq_of_eq_bot _ hlim]
    exact hs.1.ne' hh
  refine ⟨hs0, ?_⟩
  change (s : ℝ≥0∞) < twigLifetime z y
  rw [← hRζ, ENNReal.coe_lt_coe]
  by_contra! h
  rcases h.lt_or_eq with hlt | rfl
  · let _ : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨R, hlt⟩
    have hevent : x =ᶠ[𝓝[<] s] fun _ => 0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlt)] with t ht
      exact hzero t ht.le
    have hlim : Function.leftLim x s = 0 :=
      leftLim_eq_of_tendsto (tendsto_const_nhds.congr' hevent.symm)
    exact hs.1.ne' (by rw [drop, hlim, hzero _ h, sub_zero])
  · exact hs.1.ne' habs

end PlanarMapsGrowthFragmentations.Corollary18Node
