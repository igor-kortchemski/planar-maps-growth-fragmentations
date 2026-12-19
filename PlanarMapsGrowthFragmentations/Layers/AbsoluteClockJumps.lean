/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.InverseSamplingClock
public import PlanarMapsGrowthFragmentations.Defs.CellSystem

/-!
# Transport of a peeling jump to its exact activation level
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal ENNReal

namespace PlanarMapsGrowthFragmentations.Corollary19Node

open K4InverseSampling

private theorem exists_between_before {ζ : ℝ≥0∞} {s : ℝ≥0} (hs : s ∈ beforeAbsorption ζ) :
    ∃ T ∈ beforeAbsorption ζ, s < T := by
  obtain ⟨t, ht, htζ⟩ := exists_between (show (s : ℝ≥0∞) < ζ from hs)
  have he : t ≠ ⊤ := (htζ.trans_le le_top).ne
  exact ⟨t.toNNReal, by simpa [beforeAbsorption, ENNReal.coe_toNNReal he] using htζ,
    ENNReal.coe_lt_coe.mp (by simpa [ENNReal.coe_toNNReal he] using ht)⟩

private theorem before_of_le {ζ : ℝ≥0∞} {l T : ℝ≥0} (hT : T ∈ beforeAbsorption ζ)
    (hl : l ≤ T) : l ∈ beforeAbsorption ζ :=
  (ENNReal.coe_le_coe.mpr hl).trans_lt hT

/-- Under a peeling clock that aligns the jump at `s`, the absolute sampled jump at
its prescribed discrete activation level converges in size. The gate at birth leaves
the jump intact when its limiting birth time is strictly earlier. -/
theorem tendsto_drop_at_activationLevel {a c : ℕ → ℝ≥0}
    (ha : Tendsto a atTop atTop) (hc : Tendsto c atTop atTop)
    {h : ℕ → ℕ → ℕ} (hm : ∀ n, Monotone (h n)) {u : ℕ → ℕ → ℝ}
    {x : ℝ≥0 → ℝ} (hx : IsCadlag x)
    {align : ℕ → ℝ≥0 ≃o ℝ≥0} (halign : TendstoUniformly (fun n t => align n t) id atTop)
    (hu : ∀ T : ℝ≥0, TendstoUniformlyOn
      (fun n t => meshPath (a n) (u n) (align n t)) x atTop (Iic T))
    {ζ : ℝ≥0∞} {b : ℝ≥0 → ℝ≥0}
    (hb : ∀ T ∈ beforeAbsorption ζ, TendstoUniformlyOn
      (fun n => meshPath (a n) (fun j => (h n j : ℝ≥0) / c n)) b atTop (Iic T))
    (hbc : ContinuousOn b (beforeAbsorption ζ))
    (hbm : StrictMonoOn b (beforeAbsorption ζ))
    {d : ℕ → ℝ≥0} {d₀ : ℝ≥0} (hd : Tendsto d atTop (𝓝 d₀))
    {s : ℝ≥0} (hs : 0 < s) (hζ : s ∈ beforeAbsorption ζ) (hds : d₀ < b s) :
    Tendsto (fun n => drop (fun t => if d n ≤ t then sampledPath (c n) (h n) (u n) t else 0)
      (activationLevel (c n) (h n) ⌈a n * align n s⌉₊)) atTop (𝓝 (drop x s)) := by
  classical
  let f (n : ℕ) (t : ℝ≥0) := if d n ≤ t then sampledPath (c n) (h n) (u n) t else 0
  let I (n : ℕ) (t : ℝ≥0) := ⌈a n * align n t⌉₊
  let A (n : ℕ) (t : ℝ≥0) := activationLevel (c n) (h n) (I n t)
  have hA (t : ℝ≥0) (ht : 0 < t) (htζ : t ∈ beforeAbsorption ζ) :
      Tendsto (fun n => A n t) atTop (𝓝 (b t)) := by
    obtain ⟨T, hT, htT⟩ := exists_between_before htζ
    exact tendsto_activationLevel ha hc hb ht htT hT
      (hbc.mono fun _ hr => before_of_le hT hr)
      (tendsto_ceil_cut ha (by simpa only [id_eq] using halign.tendsto_at t))
  have hright : Tendsto x (𝓝[≥] s) (𝓝 (x s)) :=
    by
      rw [← Ioi_insert, nhdsWithin_insert, tendsto_sup]
      exact ⟨tendsto_pure_nhds x s, (hx.isRightContinuous s).tendsto⟩
  have hleft := hx.tendsto_nhdsLT_leftLim s
  change Tendsto (fun n => drop (f n) (A n s)) atTop (𝓝 (drop x s))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε / 8
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨V, hV, hsV⟩ := exists_between_before hζ
  obtain ⟨L, U, hsL, hsU, hL, hU, hxl, hxu⟩ :
      ∃ L U : ℝ≥0, 0 < L ∧ L < s ∧ s < U ∧ U ≤ V ∧
        (∀ v ∈ Ico L s, dist (x v) (Function.leftLim x s) < η) ∧
        (∀ v ∈ Ico s U, dist (x v) (x s) < η) := by
    obtain ⟨r₁, hr₁, hv₁⟩ := Metric.mem_nhdsWithin_iff.mp
      (hleft.eventually (Metric.ball_mem_nhds _ hη))
    obtain ⟨r₂, hr₂, hv₂⟩ := Metric.mem_nhdsWithin_iff.mp
      (hright.eventually (Metric.ball_mem_nhds _ hη))
    let l : ℝ≥0 := s - min (s / 2) ⟨r₁ / 2, by positivity⟩
    let r : ℝ≥0 := min V (s + ⟨r₂ / 2, by positivity⟩)
    have hml : 0 < min (s / 2) (⟨r₁ / 2, by positivity⟩ : ℝ≥0) := by
      exact lt_min (by positivity) (half_pos hr₁)
    have hmls : min (s / 2) (⟨r₁ / 2, by positivity⟩ : ℝ≥0) < s :=
      (min_le_left _ _).trans_lt (half_lt_self hs)
    have hls : l < s := tsub_lt_self hs hml
    have hl0 : 0 < l := tsub_pos_of_lt hmls
    have hrs : s < r := lt_min hsV (lt_add_of_pos_right _ (half_pos hr₂))
    refine ⟨l, r, hl0, hls, hrs, min_le_left _ _, ?_, ?_⟩
    · intro v hv
      apply hv₁
      refine ⟨?_, hv.2⟩
      rw [Metric.mem_ball, NNReal.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hv.2.le))]
      have hl := hv.1
      change l ≤ v at hl
      rw [tsub_le_iff_right] at hl
      have hh := NNReal.coe_le_coe.mpr hl
      have hmin := NNReal.coe_le_coe.mpr (min_le_right (s / 2)
        (⟨r₁ / 2, by positivity⟩ : ℝ≥0))
      change (↑(min (s / 2) (⟨r₁ / 2, by positivity⟩ : ℝ≥0)) : ℝ) ≤ r₁ / 2 at hmin
      push_cast at hh
      linarith
    · intro v hv
      apply hv₂
      refine ⟨?_, hv.1⟩
      rw [Metric.mem_ball, NNReal.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hv.1))]
      have hle := NNReal.coe_le_coe.mpr (hv.2.le.trans (min_le_right V
        (s + ⟨r₂ / 2, by positivity⟩)))
      change (v : ℝ) ≤ (s : ℝ) + r₂ / 2 at hle
      linarith
  have hLζ := before_of_le hζ hsU.le
  have hUζ := before_of_le hV hU
  have hAs := hA s hs hζ
  have hAl := hA L hsL hLζ
  have hAu := hA U (hs.trans hL) hUζ
  filter_upwards [hAl.eventually_lt hAs (hbm hLζ hζ hsU),
    hAs.eventually_lt hAu (hbm hζ hUζ hL), hd.eventually_lt hAs hds,
    ha.eventually_gt_atTop 0, hc.eventually_gt_atTop 0,
    Metric.tendstoUniformlyOn_iff.mp (hu U) η hη] with n hl hr hd' ha' hc' hp
  have hread (t : ℝ≥0) (ht : t < A n U) (hdt : d n ≤ t) :
      ∃ v : ℝ≥0, (∀ w : ℝ≥0, A n w ≤ t ↔ w ≤ v) ∧
        f n t = meshPath (a n) (u n) (align n v) := by
    have hex := attained_of_lt_activationLevel hc' ht
    let j := firstGE (fun i => (h n i : ℝ≥0)) (⌊c n * t⌋₊ : ℝ≥0)
    let v := (align n).symm ((j : ℝ≥0) / a n)
    have he : align n v = (j : ℝ≥0) / a n := (align n).apply_symm_apply _
    refine ⟨v, fun w => ?_, ?_⟩
    · rw [show A n w = activationLevel (c n) (h n) (I n w) from rfl,
        activationLevel_le_iff hc' (hm n) hex, show I n w = ⌈a n * align n w⌉₊ from rfl,
        ceil_cut_le_iff ha', ← he, (align n).le_iff_le]
    · change (if d n ≤ t then sampledPath (c n) (h n) (u n) t else 0) = _
      rw [ite_eq_left hdt, sampledPath, ite_eq_left hex, he, meshPath_index ha']
  have hv : dist (f n (A n s)) (x s) < 2 * η := by
    obtain ⟨v, hv, he⟩ := hread _ hr hd'.le
    have hsv := (hv s).mp le_rfl
    have hvU := lt_of_not_ge (fun hh => hr.not_ge ((hv U).mpr hh))
    rw [he]
    exact (dist_triangle _ (x v) _).trans_lt (by
      have hpv := hp v hvU.le
      have hxu' := hxu v ⟨hsv, hvU⟩
      rw [dist_comm] at hpv
      linarith)
  have hbelow : ∀ᶠ t in 𝓝[<] A n s,
      dist (f n t) (Function.leftLim x s) ≤ 2 * η := by
    have hl' : max (A n L) (d n) < A n s := max_lt hl hd'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hl')]
      with t ht ht'
    obtain ⟨v, hv, he⟩ := hread _ (ht.trans hr) ((le_max_right _ _).trans ht'.le)
    have hvL := (hv L).mp ((le_max_left _ _).trans ht'.le)
    have hvs := lt_of_not_ge (fun hh => ht.not_ge ((hv s).mpr hh))
    rw [he]
    exact (dist_triangle _ (x v) _).trans (by
      have hpv := hp v ((hvs.trans hL).le)
      have hxl' := hxl v ⟨hvL, hvs⟩
      rw [dist_comm] at hpv
      linarith)
  have hll : dist (Function.leftLim (f n) (A n s)) (Function.leftLim x s) ≤ 2 * η := by
    let : (𝓝[<] A n s).NeBot := nhdsLT_neBot_of_exists_lt ⟨d n, hd'⟩
    have hagree : f n =ᶠ[𝓝[<] A n s] sampledPath (c n) (h n) (u n) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hd')] with t ht
      exact ite_eq_left ht.le
    have hlim := (isCadlag_sampledPath (c n) (h n) (u n)).tendsto_nhdsLT_leftLim (A n s)
    have hlim' := hlim.congr' hagree.symm
    rw [leftLim_eq_of_tendsto hlim']
    exact le_of_tendsto (hlim'.dist tendsto_const_nhds) hbelow
  rw [Real.dist_eq, drop, drop]
  have he : Function.leftLim (f n) (A n s) - f n (A n s) -
      (Function.leftLim x s - x s) =
      (Function.leftLim (f n) (A n s) - Function.leftLim x s) -
        (f n (A n s) - x s) := by ring
  rw [he]
  exact (abs_sub _ _).trans_lt (by
    rw [Real.dist_eq] at hv hll
    dsimp [η] at hv hll
    linarith)

end PlanarMapsGrowthFragmentations.Corollary19Node
