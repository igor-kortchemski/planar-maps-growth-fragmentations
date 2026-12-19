/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.AbsoluteClockBirth
public import PlanarMapsGrowthFragmentations.Paths.InverseSamplingClock

/-!
# Absolute birth times of matched splits
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.Corollary19Node

open K4InverseSampling Twigs

/-- At an actual split the daughter activates at the same scaled layer as the
mother's post-split state. -/
theorem activationLevel_eq_scaled_birthLayer {A : PeelingAlgorithm} (hA : A.IsLayers)
    {T : Triangulation} {u : Ulam} {j k : ℕ} (h : BornAt A T u j k)
    (hk : minOn T.toRootedMap (A.cycle T u k) ≠ ⊤) (c : ℝ≥0) :
    activationLevel c (absoluteHeight A T u) (k + 1) =
      ((birthLayer A T (j :: u)).toNat : ℝ≥0) / c := by
  rw [birthLayer_eq h, activationLevel, ite_eq_right (Nat.add_one_ne_zero k),
    Nat.add_sub_cancel, absoluteHeight_eq hA hk]
  rw [← ENat.natCast_toNat hk, ← ENat.natCast_one, ← ENat.natCast_add]
  simp only [ENat.toNat_natCast]

/-- The daughter's first clock height is at most one layer below her activation. -/
theorem absoluteHeight_at_birth_compare {A : PeelingAlgorithm} (hA : A.IsLayers)
    {T : Triangulation} {u : Ulam} {j k : ℕ} (h : BornAt A T u j k)
    (hk : minOn T.toRootedMap (A.cycle T u k) ≠ ⊤) :
    absoluteHeight A T (j :: u) 0 ≤ (birthLayer A T (j :: u)).toNat ∧
      (birthLayer A T (j :: u)).toNat ≤ absoluteHeight A T (j :: u) 0 + 1 := by
  obtain ⟨hl, hh⟩ := K13Geometry.minHeight_at_daughter_birth hA h
  have hfin : minOn T.toRootedMap (A.cycle T u k) + 1 ≠ ⊤ :=
    (ENat.add_lt_top.mpr ⟨hk.lt_top, by simp⟩).ne
  have hfin' : minOn T.toRootedMap (A.cycle T (j :: u) 0) ≠ ⊤ :=
    (hh.trans_lt hfin.lt_top).ne
  have hleft := ENat.toNat_le_toNat hh hfin
  have hright := ENat.toNat_le_toNat hl hfin'
  have he : (minOn T.toRootedMap (A.cycle T u k) + 1).toNat =
      (minOn T.toRootedMap (A.cycle T u k)).toNat + 1 := by
    conv_lhs => rw [← ENat.natCast_toNat hk, ← ENat.natCast_one, ← ENat.natCast_add,
      ENat.toNat_natCast]
  rw [he] at hleft
  rw [birthLayer_eq h, absoluteHeight_eq hA hfin', he]
  exact ⟨hleft, Nat.add_le_add_right hright 1⟩

/-- The daughter's initial absolute height has the same limit as her scaled activation layer. -/
theorem tendsto_scaled_initial_height_of_birthLayer
    {A : PeelingAlgorithm} (hA : A.IsLayers) {T : ℕ → Triangulation} {u : Ulam} {j : ℕ}
    {k : ℕ → ℕ} (hborn : ∀ᶠ n in atTop, BornAt A (T n) u j (k n))
    (hfin : ∀ᶠ n in atTop, minOn (T n).toRootedMap (A.cycle (T n) u (k n)) ≠ ⊤)
    {c : ℕ → ℝ≥0} (hc : Tendsto c atTop atTop) {b : ℝ≥0}
    (hb : Tendsto (fun n => ((birthLayer A (T n) (j :: u)).toNat : ℝ≥0) / c n) atTop (𝓝 b)) :
    Tendsto (fun n => (absoluteHeight A (T n) (j :: u) 0 : ℝ≥0) / c n) atTop (𝓝 b) := by
  have hclose : Tendsto (fun n =>
    dist ((absoluteHeight A (T n) (j :: u) 0 : ℝ≥0) / c n)
      (((birthLayer A (T n) (j :: u)).toNat : ℝ≥0) / c n)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.mpr hc) :
        Tendsto (fun n => (1 : ℝ) / c n) atTop (𝓝 0))
      (Eventually.of_forall fun _ => dist_nonneg)
    filter_upwards [hborn, hfin] with n hn hf
    obtain ⟨hl, hh⟩ := absoluteHeight_at_birth_compare hA hn hf
    have hl' : (absoluteHeight A (T n) (j :: u) 0 : ℝ) ≤
        (birthLayer A (T n) (j :: u)).toNat := by exact_mod_cast hl
    have hh' : ((birthLayer A (T n) (j :: u)).toNat : ℝ) ≤
        (absoluteHeight A (T n) (j :: u) 0 : ℝ) + 1 := by exact_mod_cast hh
    have hc₀ : (0 : ℝ) ≤ (c n : ℝ) := NNReal.coe_nonneg _
    rw [NNReal.dist_eq, NNReal.coe_div, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast,
      ← sub_div, abs_div, abs_of_nonneg hc₀, abs_of_nonpos (sub_nonpos.mpr hl')]
    exact div_le_div_of_nonneg_right (by linarith) hc₀
  exact (tendsto_iff_of_dist hclose).mpr hb

/-- A matched split strictly before absorption has its actual birth layer
converging to the mother's limiting absolute clock evaluated at the split. -/
theorem tendsto_scaled_birthLayer_of_matched_split
    {A : PeelingAlgorithm} (hA : A.IsLayers) {T : ℕ → Triangulation} {u : Ulam} {j : ℕ}
    {k : ℕ → ℕ}
    (hborn : ∀ᶠ n in atTop, BornAt A (T n) u j (k n))
    (hfin : ∀ᶠ n in atTop, minOn (T n).toRootedMap (A.cycle (T n) u (k n)) ≠ ⊤)
    {a c : ℕ → ℝ≥0} (ha : Tendsto a atTop atTop) (hc : Tendsto c atTop atTop)
    {b : ℝ≥0 → ℝ≥0} {ζ : ℝ≥0∞}
    (hb : ∀ R ∈ beforeAbsorption ζ, TendstoUniformlyOn
      (fun n => meshPath (a n) (fun i => (absoluteHeight A (T n) u i : ℝ≥0) / c n))
      b atTop (Iic R))
    (hbc : ContinuousOn b (beforeAbsorption ζ))
    {s : ℝ≥0} (hs : 0 < s) (hζ : s ∈ beforeAbsorption ζ)
    (hk : Tendsto (fun n => ((k n + 1 : ℕ) : ℝ≥0) / a n) atTop (𝓝 s)) :
    Tendsto (fun n => ((birthLayer A (T n) (j :: u)).toNat : ℝ≥0) / c n)
      atTop (𝓝 (b s)) := by
  obtain ⟨R, hsR, hR⟩ := exists_between (show (s : ℝ≥0∞) < ζ from hζ)
  have hRf : R ≠ ⊤ := (hR.trans_le le_top).ne
  have hR' : (R.toNNReal : ℝ≥0∞) < ζ := by rwa [ENNReal.coe_toNNReal hRf]
  have hsR' : s < R.toNNReal := ENNReal.coe_lt_coe.mp (by rwa [ENNReal.coe_toNNReal hRf])
  have hbc' : ContinuousOn b (Iic R.toNNReal) :=
    hbc.mono fun _ ht => (ENNReal.coe_le_coe.mpr ht).trans_lt hR'
  have h := tendsto_activationLevel ha hc (fun R hR => hb R hR) hs hsR' hR' hbc' hk
  apply h.congr'
  filter_upwards [hborn, hfin] with n hn hf
  exact activationLevel_eq_scaled_birthLayer hA hn hf (c n)

/-- Adding the initial height to a convergent centered clock recovers the
absolute clock with the limiting birth time as its origin. -/
theorem tendstoUniformlyOn_absoluteClock_of_centered
    {A : PeelingAlgorithm} {T : ℕ → Triangulation} {u : Ulam}
    {a c : ℕ → ℝ≥0} {b : ℝ≥0} {H : ℝ≥0 → ℝ≥0} {R : ℝ≥0}
    (hstart : Tendsto (fun n => (absoluteHeight A (T n) u 0 : ℝ≥0) / c n) atTop (𝓝 b))
    (hcenter : TendstoUniformlyOn
      (fun n t => ((absoluteHeight A (T n) u ⌊a n * t⌋₊ : ℝ) -
        absoluteHeight A (T n) u 0) / c n)
      (fun t => (H t : ℝ)) atTop (Iic R)) :
    TendstoUniformlyOn
      (fun n => meshPath (a n) (fun k => (absoluteHeight A (T n) u k : ℝ≥0) / c n))
      (fun t => b + H t) atTop (Iic R) := by
  let g (n : ℕ) := (absoluteHeight A (T n) u 0 : ℝ≥0) / c n
  rw [Metric.tendsto_nhds] at hstart
  rw [Metric.tendstoUniformlyOn_iff] at hcenter ⊢
  intro ε hε
  filter_upwards [hstart (ε / 2) (half_pos hε), hcenter (ε / 2) (half_pos hε)]
    with n hn hc t ht
  have he : |(b : ℝ) - (g n : ℝ)| < ε / 2 := by
    simpa only [NNReal.dist_eq, abs_sub_comm] using hn
  have hc' := hc t ht
  rw [Real.dist_eq, sub_div] at hc'
  rw [meshPath, NNReal.dist_eq, NNReal.coe_add, NNReal.coe_div, NNReal.coe_natCast]
  have hsum : (b : ℝ) + H t - (absoluteHeight A (T n) u ⌊a n * t⌋₊ : ℝ) / c n =
      ((b : ℝ) - g n) + ((H t : ℝ) -
        ((absoluteHeight A (T n) u ⌊a n * t⌋₊ : ℝ) / c n - g n)) := by ring
  rw [hsum]
  exact (abs_add_le _ _).trans_lt (by
    simp only [g, NNReal.coe_div, NNReal.coe_natCast] at he ⊢
    linarith)

end PlanarMapsGrowthFragmentations.Corollary19Node
