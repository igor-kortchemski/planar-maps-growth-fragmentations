/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.InverseSamplingFirst
public import PlanarMapsGrowthFragmentations.Paths.ClockFloor

/-!
# Discrete activation levels for inverse sampling
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal ENNReal

namespace PlanarMapsGrowthFragmentations.K4InverseSampling

/-- The spatially rescaled floor-step path on mesh `1 / a`. -/
noncomputable def meshPath {E : Type*} (a : ℝ≥0) (u : ℕ → E) (t : ℝ≥0) : E :=
  u ⌊a * t⌋₊

/-- Sample at the first state reaching the floored level, with zero at unattained levels. -/
noncomputable def sampledPath (c : ℝ≥0) (h : ℕ → ℕ) (u : ℕ → ℝ) (r : ℝ≥0) : ℝ :=
  open Classical in
  if ∃ j, (⌊c * r⌋₊ : ℝ≥0) ≤ (h j : ℝ≥0) then
    u (firstGE (fun j => (h j : ℝ≥0)) (⌊c * r⌋₊ : ℝ≥0)) else 0

/-- The nonnegative mesh convention agrees with the real-scaled floor in the scaling laws. -/
theorem meshPath_eq_natFloorPath {E : Type*} (a : ℝ≥0) (u : ℕ → E) :
    meshPath a u = K4Clocks.natFloorPath (a : ℝ) u := rfl

/-- Inverse sampling gives a càdlàg floor-step path, including at the first unattained level. -/
theorem isCadlag_sampledPath (c : ℝ≥0) (h : ℕ → ℕ) (u : ℕ → ℝ) :
    IsCadlag (sampledPath c h u) := by
  classical
  exact K4Clocks.isCadlag_natFloorPath (c : ℝ) c.2 (fun k =>
    if ∃ j, (k : ℝ≥0) ≤ (h j : ℝ≥0) then
      u (firstGE (fun j => (h j : ℝ≥0)) (k : ℝ≥0)) else 0)

/-- The first grid level strictly above the height of the state preceding index `i`. -/
noncomputable def activationLevel (c : ℝ≥0) (h : ℕ → ℕ) (i : ℕ) : ℝ≥0 :=
  if i = 0 then 0 else ((h (i - 1) + 1 : ℕ) : ℝ≥0) / c

/-- For an attained level, the sampled index is at or after a cut exactly from its activation
level onwards. This also applies when the clock is constant over several transitions. -/
theorem activationLevel_le_iff {c : ℝ≥0} (hc : 0 < c) {h : ℕ → ℕ} (hm : Monotone h)
    {r : ℝ≥0} (hr : ∃ j, (⌊c * r⌋₊ : ℝ≥0) ≤ (h j : ℝ≥0)) (i : ℕ) :
    activationLevel c h i ≤ r ↔
      i ≤ firstGE (fun j => (h j : ℝ≥0)) (⌊c * r⌋₊ : ℝ≥0) := by
  cases i with
  | zero => simp [activationLevel]
  | succ i =>
    simp only [activationLevel, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
    rw [div_le_iff₀ hc, mul_comm, ← Nat.le_floor_iff (zero_le : 0 ≤ c * r)]
    constructor
    · intro hl
      by_contra! hi
      have hh := hm (Nat.lt_succ_iff.mp hi)
      have hs := firstGE_spec hr
      exact (Nat.not_lt_of_ge ((Nat.cast_le (α := ℝ≥0)).mp hs))
        (hh.trans_lt (Nat.lt_of_succ_le hl))
    · intro hi
      exact Nat.succ_le_of_lt ((Nat.cast_lt (α := ℝ≥0)).mp (lt_firstGE hr hi))

/-- If a level lies strictly before a cut's activation, the level is attained. -/
theorem attained_of_lt_activationLevel {c r : ℝ≥0} (hc : 0 < c) {h : ℕ → ℕ} {i : ℕ}
    (hr : r < activationLevel c h i) :
    ∃ j, (⌊c * r⌋₊ : ℝ≥0) ≤ (h j : ℝ≥0) := by
  cases i with
  | zero => simp [activationLevel] at hr
  | succ i =>
    refine ⟨i, (Nat.cast_le (α := ℝ≥0)).mpr (Nat.lt_succ_iff.mp ?_)⟩
    rw [Nat.floor_lt (zero_le : 0 ≤ c * r), mul_comm]
    simpa [activationLevel, lt_div_iff₀ hc] using hr

/-- Evaluation of a floor-step path at a grid point gives the corresponding state. -/
theorem meshPath_index {E : Type*} {a : ℝ≥0} (ha : 0 < a) (u : ℕ → E) (i : ℕ) :
    meshPath a u ((i : ℝ≥0) / a) = u i := by
  rw [meshPath, mul_comm, div_mul_cancel₀ _ ha.ne', Nat.floor_natCast]

/-- A uniformly convergent clock can be evaluated at moving grid points in the interior
of its convergence interval. -/
theorem tendsto_height_at_index {a c : ℕ → ℝ≥0} (ha : Tendsto a atTop atTop)
    {h : ℕ → ℕ → ℕ} {b : ℝ≥0 → ℝ≥0} {ζ : ℝ≥0∞}
    (hb : ∀ T : ℝ≥0, (T : ℝ≥0∞) < ζ →
      TendstoUniformlyOn (fun n => meshPath (a n) (fun j => (h n j : ℝ≥0) / c n))
        b atTop (Iic T))
    {i : ℕ → ℕ} {s : ℝ≥0} {T : ℝ≥0} (hsT : s < T) (hT : (T : ℝ≥0∞) < ζ)
    (hbc : ContinuousOn b (Iic T))
    (hi : Tendsto (fun n => (i n : ℝ≥0) / a n) atTop (𝓝 s)) :
    Tendsto (fun n => (h n (i n) : ℝ≥0) / c n) atTop (𝓝 (b s)) := by
  have hiT : ∀ᶠ n in atTop, (i n : ℝ≥0) / a n ∈ Iic T :=
    (hi.eventually_lt_const hsT).mono fun _ hn => hn.le
  have hlim := (hbc s hsT.le).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hi, hiT⟩)
  rw [Metric.tendsto_nhds] at hlim ⊢
  intro ε hε
  have hu := Metric.tendstoUniformlyOn_iff.mp (hb T hT) (ε / 2) (half_pos hε)
  filter_upwards [hu, hlim (ε / 2) (half_pos hε), hiT, ha.eventually_gt_atTop 0] with
    n hn hnear hin han
  let t : ℝ≥0 := (i n : ℝ≥0) / a n
  have heval := hn t hin
  rw [meshPath_index han] at heval
  rw [dist_comm] at heval
  change dist (b t) (b s) < ε / 2 at hnear
  exact (dist_triangle _ (b t) _).trans_lt (by linarith)

/-- The time of the pre-transition state has the same limit as the transition time. -/
theorem tendsto_previous_index {a : ℕ → ℝ≥0} (ha : Tendsto a atTop atTop)
    {i : ℕ → ℕ} {s : ℝ≥0}
    (hi : Tendsto (fun n => (i n : ℝ≥0) / a n) atTop (𝓝 s)) :
    Tendsto (fun n => ((i n - 1 : ℕ) : ℝ≥0) / a n) atTop (𝓝 s) := by
  have hd : Tendsto (fun n => (1 : ℝ≥0) / a n) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp ha
  have ht := hi.sub hd
  rw [tsub_zero] at ht
  apply ht.congr
  intro n
  simp only [← tsub_div, Nat.cast_tsub, Nat.cast_one]

/-- At every positive interior time, matching transition indices yield convergent activation
levels. This requires only convergence of the times, so it applies to any ranking of the marks. -/
theorem tendsto_activationLevel {a c : ℕ → ℝ≥0} (ha : Tendsto a atTop atTop)
    (hc : Tendsto c atTop atTop) {h : ℕ → ℕ → ℕ} {b : ℝ≥0 → ℝ≥0} {ζ : ℝ≥0∞}
    (hb : ∀ T : ℝ≥0, (T : ℝ≥0∞) < ζ →
      TendstoUniformlyOn (fun n => meshPath (a n) (fun j => (h n j : ℝ≥0) / c n))
        b atTop (Iic T))
    {i : ℕ → ℕ} {s T : ℝ≥0} (hs : 0 < s) (hsT : s < T) (hT : (T : ℝ≥0∞) < ζ)
    (hbc : ContinuousOn b (Iic T))
    (hi : Tendsto (fun n => (i n : ℝ≥0) / a n) atTop (𝓝 s)) :
    Tendsto (fun n => activationLevel (c n) (h n) (i n)) atTop (𝓝 (b s)) := by
  have hd : Tendsto (fun n => (1 : ℝ≥0) / c n) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hc
  have ht := (tendsto_height_at_index ha hb hsT hT hbc
    (tendsto_previous_index ha hi)).add hd
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [hi.eventually (Ioi_mem_nhds hs)] with n hn
  have hi' : i n ≠ 0 := by
    intro he
    simp [he] at hn
  simp [activationLevel, hi', add_div]

/-- The cut induced by a time contains precisely the grid points at or after that time. -/
theorem ceil_cut_le_iff {a : ℝ≥0} (ha : 0 < a) (t : ℝ≥0) (i : ℕ) :
    ⌈a * t⌉₊ ≤ i ↔ t ≤ (i : ℝ≥0) / a := by
  rw [Nat.ceil_le, le_div_iff₀ ha, mul_comm]

/-- Moving a discrete cut up to the next grid point leaves its limiting time unchanged. -/
theorem tendsto_ceil_cut {a t : ℕ → ℝ≥0} (ha : Tendsto a atTop atTop)
    {s : ℝ≥0} (ht : Tendsto t atTop (𝓝 s)) :
    Tendsto (fun n => (⌈a n * t n⌉₊ : ℝ≥0) / a n) atTop (𝓝 s) := by
  have hd : Tendsto (fun n => (1 : ℝ≥0) / a n) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp ha
  have hu := ht.add hd
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht hu
  · filter_upwards [ha.eventually_gt_atTop 0] with n hn
    exact (ceil_cut_le_iff hn _ _).mp le_rfl
  · filter_upwards [ha.eventually_gt_atTop 0] with n hn
    calc
      _ ≤ (a n * t n + 1) / a n :=
        div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (zero_le : 0 ≤ a n * t n)).le zero_le
      _ = _ := by rw [add_div, mul_div_cancel_left₀ _ hn.ne']

end PlanarMapsGrowthFragmentations.K4InverseSampling
