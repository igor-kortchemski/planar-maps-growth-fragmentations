/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.InverseSamplingClock
public import PlanarMapsGrowthFragmentations.Paths.ClockTranslation
public import PlanarMapsGrowthFragmentations.Proofs.Corollary19BirthShift

/-!
# Sampling a nonzero absolute clock

Subtracting the layer immediately before activation gives a discrete clock with a vanishing
initial level. The inverse-sampled path is then read one mesh step ahead from the birth layer.
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal ENNReal

namespace PlanarMapsGrowthFragmentations.Corollary19Node

open K4InverseSampling

private theorem floor_add_grid {c : ℝ≥0} (hc : 0 < c) (l : ℕ) (s : ℝ≥0) :
    ⌊c * ((l : ℝ≥0) / c + s)⌋₊ = l + ⌊c * s⌋₊ := by
  rw [mul_add, mul_comm c, div_mul_cancel₀ _ hc.ne', add_comm (l : ℝ≥0),
    Nat.floor_add_natCast zero_le, add_comm]

private theorem sampledPath_add_grid {c : ℝ≥0} (hc : 0 < c) {l : ℕ}
    {h : ℕ → ℕ} (hl : ∀ k, l ≤ h k) (u : ℕ → ℝ) (s : ℝ≥0) :
    sampledPath c h u ((l : ℝ≥0) / c + s) =
      sampledPath c (fun k => h k - l) u s := by
  classical
  have he (k : ℕ) : ((l + ⌊c * s⌋₊ : ℕ) : ℝ≥0) ≤ (h k : ℝ≥0) ↔
      (⌊c * s⌋₊ : ℝ≥0) ≤ (h k - l : ℕ) := by
    exact_mod_cast (show l + ⌊c * s⌋₊ ≤ h k ↔ ⌊c * s⌋₊ ≤ h k - l by
      have := hl k
      omega)
  simp only [sampledPath, floor_add_grid hc]
  have hpred : (fun k => ((l + ⌊c * s⌋₊ : ℕ) : ℝ≥0) ≤ (h k : ℝ≥0)) =
      (fun k => (⌊c * s⌋₊ : ℝ≥0) ≤ (h k - l : ℕ)) :=
    funext fun k => propext (he k)
  simp only [firstGE, hpred]

/-- At the birth layer and afterwards, the daughter is read one mesh step ahead in the clock
centered at the layer before birth. -/
theorem gated_sampledPath_eq_fromBirth {c : ℝ≥0} (hc : 0 < c) (l : ℕ)
    {h : ℕ → ℕ} (hl : ∀ k, l ≤ h k) (u : ℕ → ℝ) (t : ℝ≥0) :
    (if ((l + 1 : ℕ) : ℝ≥0) / c ≤ t then sampledPath c h u t else 0) =
      fromBirth (((l + 1 : ℕ) : ℝ≥0) / c)
        (fun s => sampledPath c (fun k => h k - l) u (s + 1 / c)) t := by
  unfold fromBirth
  split
  · rename_i ht
    have hsplit : ((l + 1 : ℕ) : ℝ≥0) / c = (l : ℝ≥0) / c + 1 / c := by
      push_cast
      exact add_div _ _ _
    let s := t - ((l + 1 : ℕ) : ℝ≥0) / c
    have he : (l : ℝ≥0) / c + (s + 1 / c) = t := by
      rw [show (l : ℝ≥0) / c + (s + 1 / c) = (l : ℝ≥0) / c + 1 / c + s by ac_rfl,
        ← hsplit]
      exact add_tsub_cancel_of_le ht
    conv_lhs => rw [← he]
    exact sampledPath_add_grid hc hl u _
  · rfl

/-- Uniform convergence of the absolute peeling clocks gives a relative inverse-clock limit.
This result uses the actual discrete activation layer in the birth gate. -/
theorem j1Tendsto_gated_sampledPath {a c : ℕ → ℝ≥0}
    (ha : Tendsto a atTop atTop) (hc : Tendsto c atTop atTop)
    {h : ℕ → ℕ → ℕ} {l : ℕ → ℕ} (hm : ∀ n, Monotone (h n)) (hl : ∀ n k, l n ≤ h n k)
    {u : ℕ → ℕ → ℝ} {x : ℝ≥0 → ℝ} (hx : IsCadlag x)
    (hu : J1Tendsto (fun n => meshPath (a n) (u n)) x)
    {ζ B : ℝ≥0∞} {b : ℝ≥0 → ℝ≥0} {d : ℝ≥0} (hd : 0 < d)
    (hdl : Tendsto (fun n => (l n : ℝ≥0) / c n) atTop (𝓝 d))
    (hb : ∀ T ∈ beforeAbsorption ζ, TendstoUniformlyOn
      (fun n => meshPath (a n) (fun j => (h n j : ℝ≥0) / c n))
      (fun t => d + b t) atTop (Iic T))
    (hbc : ContinuousOn b (beforeAbsorption ζ)) (hb0 : b 0 = 0)
    (hbm : StrictMonoOn b (beforeAbsorption ζ)) (hB : IsClockEndpoint ζ B b)
    (hsmall : SmallAfterEntrance u)
    (hEnd : B < ⊤ → SmallBeforeAbsorption ζ x) :
    ∃ e : ℕ → ℝ≥0 ≃o ℝ≥0, TendstoUniformly (fun n t => e n t) id atTop ∧
      (∀ R : ℝ≥0, TendstoUniformlyOn (fun n t =>
        if ((l n + 1 : ℕ) : ℝ≥0) / c n ≤ e n t then
          sampledPath (c n) (h n) (u n) (e n t) else 0)
        (fromBirth d (inverseClockPath ζ b x)) atTop (Iic R)) ∧
      ∀ᶠ n in atTop, e n d = ((l n + 1 : ℕ) : ℝ≥0) / c n := by
  let h' (n k : ℕ) := h n k - l n
  have hb' (T : ℝ≥0) (hT : T ∈ beforeAbsorption ζ) :
      TendstoUniformlyOn (fun n => meshPath (a n) (fun j => (h' n j : ℝ≥0) / c n))
        b atTop (Iic T) := by
    have ht := hb T hT
    rw [Metric.tendstoUniformlyOn_iff] at ht ⊢
    rw [Metric.tendsto_nhds] at hdl
    intro ε hε
    filter_upwards [ht (ε / 2) (half_pos hε), hdl (ε / 2) (half_pos hε)] with
      n hn hln t ht
    have hv := hn t ht
    simp only [NNReal.dist_eq, meshPath, h', NNReal.coe_add, NNReal.coe_div,
      NNReal.coe_natCast] at hv hln ⊢
    rw [Nat.cast_sub (hl n _)]
    have he : (b t : ℝ) - ((h n ⌊a n * t⌋₊ : ℝ) - (l n : ℝ)) / c n =
        ((d : ℝ) + b t - (h n ⌊a n * t⌋₊ : ℝ) / c n) + ((l n : ℝ) / c n - d) := by ring
    rw [he]
    exact (abs_add_le ..).trans_lt (by linarith)
  have hm' (n : ℕ) : Monotone (h' n) := fun i j hij => Nat.sub_le_sub_right (hm n hij) _
  have hj : J1Tendsto (fun n => sampledPath (c n) (h' n) (u n)) (inverseClockPath ζ b x) :=
    j1Tendsto_inverseSampling ha hc hm' hx hu hb' hbc hb0 hbm hB hsmall hEnd
  have hstep : Tendsto (fun n => (1 : ℝ≥0) / c n) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hc
  have hj' : J1Tendsto (fun n t => sampledPath (c n) (h' n) (u n) (t + 1 / c n))
      (inverseClockPath ζ b x) :=
    K4Clocks.J1Tendsto.translate_right hj (isCadlag_inverseClockPath hx hB hbc hb0 hbm hEnd)
      (fun _ => zero_le) hstep
  have hd' : Tendsto (fun n => ((l n + 1 : ℕ) : ℝ≥0) / c n) atTop (𝓝 d) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_div, add_zero] using hdl.add hstep
  obtain ⟨e, he, hp, hmatch⟩ := j1Tendsto_fromBirth hj' hd hd'
  refine ⟨e, he, ?_, hmatch⟩
  intro R
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hp R) ε hε, hc.eventually_gt_atTop 0] with
    n hn hcn t ht
  rw [gated_sampledPath_eq_fromBirth hcn (l n) (hl n)]
  exact hn t ht

end PlanarMapsGrowthFragmentations.Corollary19Node
