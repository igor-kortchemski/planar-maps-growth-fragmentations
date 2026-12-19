/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.TwigClock
public import PlanarMapsGrowthFragmentations.Paths.InverseSamplingClock

/-!
# Sampling a left-twig and transporting its birth marks
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.Corollary18Node

open K4InverseSampling Twigs

/-- On a coupled sequence, the discrete relative-height path and the actual birth heights of
matched daughters converge jointly under the live-clock and small-perimeter conditions. -/
theorem tendsto_relativeSize_and_birthHeight
    {A : PeelingAlgorithm} (hA : A.IsLayers) (T : ℕ → Triangulation) (u : Ulam)
    {p : ℕ → ℕ} {a c : ℕ → ℝ≥0}
    (ha : Tendsto a atTop atTop) (hc : Tendsto c atTop atTop)
    {x : ℝ≥0 → ℝ} (hx : IsCadlag x)
    (hu : J1Tendsto (fun n => meshPath (a n)
      (fun k => ((A.cycle (T n) u k).length : ℝ) / p n)) x)
    {ζ B : ℝ≥0∞} {b : ℝ≥0 → ℝ≥0}
    (hb : ∀ L ∈ beforeAbsorption ζ, TendstoUniformlyOn
      (fun n => meshPath (a n) (fun k => (twigHeight A (T n) u k : ℝ≥0) / c n))
        b atTop (Iic L))
    (hbc : ContinuousOn b (beforeAbsorption ζ)) (hb0 : b 0 = 0)
    (hbm : StrictMonoOn b (beforeAbsorption ζ)) (hB : IsClockEndpoint ζ B b)
    (hsmall : SmallAfterEntrance (fun n k => ((A.cycle (T n) u k).length : ℝ) / p n))
    (hEnd : B < ⊤ → SmallBeforeAbsorption ζ x)
    {J : Type*} (rank : J → ℕ) {s : J → ℝ≥0} {k : ℕ → J → ℕ}
    (hs : ∀ j, 0 < s j ∧ s j ∈ beforeAbsorption ζ)
    (hk : ∀ j, Tendsto (fun n => (k n j + 1 : ℝ≥0) / a n) atTop (𝓝 (s j)))
    (hBorn : ∀ j, ∀ᶠ n in atTop, BornAt A (T n) u (rank j) (k n j)) :
    J1Tendsto (fun n t => (A.relativeSize (T n) u ⌊c n * t⌋₊ : ℝ) / p n)
      (inverseClockPath ζ b x) ∧
    Tendsto (fun n j => (A.birthHeight (T n) (rank j :: u) : ℝ≥0∞) / c n)
      atTop (𝓝 (fun j => (b (s j) : ℝ≥0∞))) := by
  obtain ⟨hpath, hmark⟩ := j1Tendsto_inverseSampling_with_marks ha hc
    (fun n => twigHeight_mono A (T n) u) hx hu hb hbc hb0 hbm hB hsmall hEnd hs
    (i := fun n j => k n j + 1) (by simpa only [Nat.cast_add, Nat.cast_one] using hk)
  constructor
  · have he : (fun n => sampledPath (c n) (twigHeight A (T n) u)
        (fun k => ((A.cycle (T n) u k).length : ℝ) / p n)) =
        fun n t => (A.relativeSize (T n) u ⌊c n * t⌋₊ : ℝ) / p n := by
      funext n t
      exact sampledPath_twigHeight (T n) u (p n) (c n) t
    rwa [he] at hpath
  · apply tendsto_pi_nhds.mpr
    intro j
    let D (n : ℕ) := (A.birthHeight (T n) (rank j :: u)).toNat
    let G (n : ℕ) := activationLevel (c n) (twigHeight A (T n) u) (k n j + 1)
    have hG : Tendsto (fun n => (G n : ℝ)) atTop (𝓝 (b (s j) : ℝ)) :=
      NNReal.continuous_coe.tendsto _ |>.comp (tendsto_pi_nhds.mp hmark j)
    have hbound : ∀ᶠ n in atTop,
        dist ((D n : ℝ) / c n) (G n : ℝ) ≤ 2 / (c n : ℝ) := by
      filter_upwards [hBorn j] with n hn
      rw [Real.dist_eq]
      simp only [G, activationLevel, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, Nat.add_sub_cancel, NNReal.coe_div, Nat.cast_add,
        Nat.cast_one]
      rw [← sub_div, abs_div, abs_of_nonneg (NNReal.coe_nonneg _)]
      exact div_le_div_of_nonneg_right (birthHeight_activation_error hA hn).2
        (NNReal.coe_nonneg _)
    have hlim : Tendsto (fun n => (2 : ℝ) / c n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.mpr hc)
    have hclose := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      hlim (Eventually.of_forall fun _ => dist_nonneg) hbound
    have hreal := (tendsto_iff_of_dist hclose).mpr hG
    have hscaled := (ENNReal.continuous_ofReal.tendsto (b (s j) : ℝ)).comp hreal
    rw [ENNReal.ofReal_coe_nnreal] at hscaled
    apply hscaled.congr'
    filter_upwards [hBorn j, hc.eventually_gt_atTop (0 : ℝ≥0)] with n hn hcn
    have hfinite := (birthHeight_activation_error hA hn).1
    change ENNReal.ofReal ((D n : ℝ) / c n) =
      (A.birthHeight (T n) (rank j :: u) : ℝ≥0∞) / c n
    rw [← ENat.natCast_toNat hfinite, ENNReal.ofReal_div_of_pos (by exact_mod_cast hcn),
      ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal]
    change ((D n : ℕ) : ℝ≥0∞) / c n =
      (((A.birthHeight (T n) (rank j :: u)).toNat : ℕ) : ℝ≥0∞) / c n
    rfl

end PlanarMapsGrowthFragmentations.Corollary18Node
