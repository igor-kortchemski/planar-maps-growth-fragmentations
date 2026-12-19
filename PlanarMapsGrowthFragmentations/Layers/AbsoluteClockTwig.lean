/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.AbsoluteClockBirth
public import PlanarMapsGrowthFragmentations.Layers.AbsoluteClockSampling

/-!
# Inverse sampling for a daughter twig
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal ENNReal

namespace PlanarMapsGrowthFragmentations.Corollary19Node

open K4InverseSampling Twigs

/-- A daughter whose rescaled peeling career and absolute clock converge has an absolute-height
limit with a clock matching its birth. The matched time is the activation layer of the mother's
post-split state. -/
theorem j1Tendsto_sizeAtHeight_daughter_of_eventual_clock
    {A : PeelingAlgorithm} (hA : A.IsLayers) {T : ℕ → Triangulation} {u : Ulam} {j : ℕ}
    {k p : ℕ → ℕ} (hborn : ∀ᶠ n in atTop, BornAt A (T n) u j (k n))
    (hfinite : ∀ᶠ n in atTop, minOn (T n).toRootedMap (A.cycle (T n) u (k n)) ≠ ⊤)
    {a c : ℕ → ℝ≥0} (ha : Tendsto a atTop atTop) (hc : Tendsto c atTop atTop)
    {x : ℝ≥0 → ℝ} (hx : IsCadlag x)
    (hu : J1Tendsto (fun n => meshPath (a n)
      (fun i => ((A.cycle (T n) (j :: u) i).length : ℝ) / p n)) x)
    {ζ B : ℝ≥0∞} {b : ℝ≥0 → ℝ≥0} {d : ℝ≥0} (hd : 0 < d)
    (hdl : Tendsto (fun n => (absoluteHeight A (T n) u (k n) : ℝ≥0) / c n) atTop (𝓝 d))
    (hb : ∀ R ∈ beforeAbsorption ζ, TendstoUniformlyOn
      (fun n => meshPath (a n) (fun i => (absoluteHeight A (T n) (j :: u) i : ℝ≥0) / c n))
      (fun t => d + b t) atTop (Iic R))
    (hbc : ContinuousOn b (beforeAbsorption ζ)) (hb0 : b 0 = 0)
    (hbm : StrictMonoOn b (beforeAbsorption ζ)) (hB : IsClockEndpoint ζ B b)
    (hsmall : SmallAfterEntrance (fun n i => ((A.cycle (T n) (j :: u) i).length : ℝ) / p n))
    (hEnd : B < ⊤ → SmallBeforeAbsorption ζ x) :
    ∃ e : ℕ → ℝ≥0 ≃o ℝ≥0, TendstoUniformly (fun n t => e n t) id atTop ∧
      (∀ R : ℝ≥0, TendstoUniformlyOn (fun n t =>
        (A.sizeAtHeight (T n) (j :: u) ⌊c n * e n t⌋₊ : ℝ) / p n)
        (fromBirth d (inverseClockPath ζ b x)) atTop (Iic R)) ∧
      ∀ᶠ n in atTop, e n d = activationLevel (c n) (absoluteHeight A (T n) u) (k n + 1) := by
  let l (n : ℕ) := min (absoluteHeight A (T n) u (k n))
    (absoluteHeight A (T n) (j :: u) 0)
  have heq : ∀ᶠ n in atTop, l n = absoluteHeight A (T n) u (k n) := by
    filter_upwards [hborn, hfinite] with n hn hf
    apply min_eq_left
    obtain ⟨hl, hh⟩ := K13Geometry.minHeight_at_daughter_birth hA hn
    have hfin : minOn (T n).toRootedMap (A.cycle (T n) (j :: u) 0) ≠ ⊤ :=
      ((lt_of_le_of_lt hh) (ENat.add_lt_top.mpr ⟨hf.lt_top, by simp⟩)).ne
    rw [absoluteHeight_eq hA hf, absoluteHeight_eq hA hfin]
    exact ENat.toNat_le_toNat hl hfin
  have hlo (n i : ℕ) : l n ≤ absoluteHeight A (T n) (j :: u) i :=
    (min_le_right _ _).trans (absoluteHeight_mono A (T n) (j :: u) (Nat.zero_le i))
  have hl : Tendsto (fun n => (l n : ℝ≥0) / c n) atTop (𝓝 d) :=
    hdl.congr' (heq.mono fun n hn => congrArg (fun m : ℕ => (m : ℝ≥0) / c n) hn.symm)
  obtain ⟨e, he, hp, hmatch⟩ := j1Tendsto_gated_sampledPath ha hc
    (fun n => absoluteHeight_mono A (T n) (j :: u)) hlo hx hu hd hl hb hbc hb0 hbm hB hsmall hEnd
  have hact (n : ℕ) : activationLevel (c n) (absoluteHeight A (T n) u) (k n + 1) =
      ((absoluteHeight A (T n) u (k n) + 1 : ℕ) : ℝ≥0) / c n := by
    simp [activationLevel]
  refine ⟨e, he, ?_, ?_⟩
  swap
  · filter_upwards [hmatch, heq] with n hn hl
    rwa [hl, ← hact n] at hn
  intro R
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hp R) ε hε, hc.eventually_gt_atTop 0,
    hborn, hfinite, heq] with n hn hcn hbn hfn hl t ht
  rw [sizeAtHeight_daughter_eq_sampled hA hbn hfn (p n) hcn, hact, ← hl]
  exact hn t ht


/-- A daughter whose rescaled peeling career and absolute clock converge has an absolute-height
limit with a clock matching its birth. The matched time is the activation layer of the mother's
post-split state. -/
theorem j1Tendsto_sizeAtHeight_daughter_of_clock
    {A : PeelingAlgorithm} (hA : A.IsLayers) {T : ℕ → Triangulation} {u : Ulam} {j : ℕ}
    {k p : ℕ → ℕ} (hborn : ∀ n, BornAt A (T n) u j (k n))
    (hfinite : ∀ n, minOn (T n).toRootedMap (A.cycle (T n) u (k n)) ≠ ⊤)
    {a c : ℕ → ℝ≥0} (ha : Tendsto a atTop atTop) (hc : Tendsto c atTop atTop)
    {x : ℝ≥0 → ℝ} (hx : IsCadlag x)
    (hu : J1Tendsto (fun n => meshPath (a n)
      (fun i => ((A.cycle (T n) (j :: u) i).length : ℝ) / p n)) x)
    {ζ B : ℝ≥0∞} {b : ℝ≥0 → ℝ≥0} {d : ℝ≥0} (hd : 0 < d)
    (hdl : Tendsto (fun n => (absoluteHeight A (T n) u (k n) : ℝ≥0) / c n) atTop (𝓝 d))
    (hb : ∀ R ∈ beforeAbsorption ζ, TendstoUniformlyOn
      (fun n => meshPath (a n) (fun i => (absoluteHeight A (T n) (j :: u) i : ℝ≥0) / c n))
      (fun t => d + b t) atTop (Iic R))
    (hbc : ContinuousOn b (beforeAbsorption ζ)) (hb0 : b 0 = 0)
    (hbm : StrictMonoOn b (beforeAbsorption ζ)) (hB : IsClockEndpoint ζ B b)
    (hsmall : SmallAfterEntrance (fun n i => ((A.cycle (T n) (j :: u) i).length : ℝ) / p n))
    (hEnd : B < ⊤ → SmallBeforeAbsorption ζ x) :
    ∃ e : ℕ → ℝ≥0 ≃o ℝ≥0, TendstoUniformly (fun n t => e n t) id atTop ∧
      (∀ R : ℝ≥0, TendstoUniformlyOn (fun n t =>
        (A.sizeAtHeight (T n) (j :: u) ⌊c n * e n t⌋₊ : ℝ) / p n)
        (fromBirth d (inverseClockPath ζ b x)) atTop (Iic R)) ∧
      ∀ᶠ n in atTop, e n d = activationLevel (c n) (absoluteHeight A (T n) u) (k n + 1) := by
  exact j1Tendsto_sizeAtHeight_daughter_of_eventual_clock hA (Eventually.of_forall hborn)
    (Eventually.of_forall hfinite) ha hc hx hu hd hdl hb hbc hb0 hbm hB hsmall hEnd

end PlanarMapsGrowthFragmentations.Corollary19Node
