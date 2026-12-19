/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary18Inputs
public import PlanarMapsGrowthFragmentations.Paths.StoppedIntegral
public import PlanarMapsGrowthFragmentations.Paths.InverseSamplingFirst
public import PlanarMapsGrowthFragmentations.Paths.InverseSamplingClockBasic

/-!
# Convergence of stopped reciprocal clocks on a coupled space
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.Corollary19Node

open K4InverseSampling Lemma13Geometry K11StoppedIntegral

/-- A uniformly negligible discrete additive error lifts the stopped reciprocal sum to the
continuous stopped clock on the same coupling as the perimeter paths. -/
theorem tendstoUniformlyOn_stopped_height {p : ℕ → ℕ} (hp : ∀ n, 0 < p n)
    (hpInf : Tendsto p atTop atTop)
    {P H : ℕ → ℕ → ℕ} {τ : ℕ → ℕ} {ε : ℝ} (hε : 0 < ε)
    (hlow : ∀ n i, i < τ n → ε * p n < (P n i : ℝ))
    {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {s L : ℝ≥0}
    (hbefore : ∀ t < s, ε < x t)
    (hτ : Tendsto (fun n => (τ n : ℝ≥0) / (p n : ℝ≥0) ^ (3 / 2 : ℝ)) atTop (𝓝 s))
    (hperim : J1Tendsto (fun n => meshPath ((p n : ℝ≥0) ^ (3 / 2 : ℝ))
      (fun i => (P n i : ℝ) / p n)) x)
    (herr : ∀ δ > 0, ∀ᶠ n in atTop, ∀ i ≤ ⌊(p n : ℝ) ^ (3 / 2 : ℝ) * L⌋₊,
      |(H n (min i (τ n)) : ℝ) - H n 0 -
        (aTri : ℝ) * (∑ k ∈ Finset.range (min i (τ n)), 1 / (P n k : ℝ))| ≤
          δ * √(p n : ℝ)) :
    TendstoUniformlyOn (fun n (t : ℝ≥0) =>
      ((H n (min ⌊(p n : ℝ) ^ (3 / 2 : ℝ) * t⌋₊ (τ n)) : ℝ) - H n 0) / √(p n : ℝ))
      (fun t => (aTri : ℝ) * stoppedIntegral x s t) atTop (Iic L) := by
  let a (n : ℕ) : ℝ≥0 := (p n : ℝ≥0) ^ (3 / 2 : ℝ)
  let y (n : ℕ) := meshPath (a n) (fun i => (P n i : ℝ) / p n)
  let s' (n : ℕ) := (τ n : ℝ≥0) / a n
  have hpR (n : ℕ) : (0 : ℝ) < p n := by exact_mod_cast hp n
  have ha (n : ℕ) : 0 < a n := NNReal.rpow_pos (show (0 : ℝ≥0) < (p n : ℝ≥0) by exact_mod_cast hp n)
  have hay (n : ℕ) : IsCadlag (y n) :=
    K4Clocks.isCadlag_natFloorPath _ (a n).2 (fun i => (P n i : ℝ) / p n)
  have hybefore (n : ℕ) (t : ℝ≥0) (ht : t < s' n) : ε < y n t := by
    change ε < (P n ⌊a n * t⌋₊ : ℝ) / p n
    apply (lt_div_iff₀ (hpR n)).mpr
    apply hlow
    apply (Nat.floor_lt zero_le).mpr
    rw [mul_comm, ← lt_div_iff₀ (ha n)]
    exact ht
  have hint := tendstoUniformlyOn_stoppedIntegral hε hay hx hperim hτ hybefore hbefore L
  have haa : Tendsto (fun n => (a n : ℝ)) atTop atTop := by
    simpa only [a, NNReal.coe_rpow, NNReal.coe_natCast, Function.comp_def] using
      (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 2 by norm_num)).comp
        (tendsto_natCast_atTop_atTop.comp hpInf)
  have he (n : ℕ) : (p n : ℝ) / a n = 1 / √(p n : ℝ) := by
    have hsplit : (a n : ℝ) = (p n : ℝ) * √(p n : ℝ) := by
      change (p n : ℝ) ^ (3 / 2 : ℝ) = _
      rw [mul_comm, Real.sqrt_eq_rpow,
        ← Real.rpow_add_one (hpR n).ne']
      norm_num
    rw [hsplit]
    field_simp [(hpR n).ne']
  have hmesh (n : ℕ) (t : ℝ≥0) :
      |stoppedIntegral (y n) (s' n) t -
        (∑ i ∈ Finset.range (min ⌊(a n : ℝ) * t⌋₊ (τ n)), 1 / (P n i : ℝ)) /
          √(p n : ℝ)| ≤ 1 / ε / (a n : ℝ) := by
    have hm := abs_stopped_reciprocal_mesh_sub_le (show 0 < (a n : ℝ) from ha n)
      (hpR n) hε (P n) (τ n) (fun i hi => (hlow n i hi).le) t.2
    rw [he n, one_div_mul_eq_div] at hm
    have hi : stoppedIntegral (y n) (s' n) t =
        ∫ v in (0 : ℝ)..min (t : ℝ) ((τ n : ℝ) / a n),
          1 / ((P n ⌊(a n : ℝ) * v⌋₊ : ℝ) / p n) := by
      unfold stoppedIntegral
      change (∫ v in (0 : ℝ)..min (t : ℝ) (((τ n : ℝ≥0) / a n : ℝ≥0) : ℝ),
        1 / y n v.toNNReal) = _
      rw [NNReal.coe_div, NNReal.coe_natCast]
      apply intervalIntegral.integral_congr_ae
      filter_upwards with v hv
      have hb : (0 : ℝ) ≤ min (t : ℝ) ((τ n : ℝ) / a n) :=
        le_min t.2 (by positivity)
      have hv0 := (uIoc_of_le hb ▸ hv).1.le
      change 1 / ((P n ⌊((a n * v.toNNReal : ℝ≥0) : ℝ)⌋₊ : ℝ) / p n) = _
      rw [NNReal.coe_mul, Real.coe_toNNReal _ hv0]
    rw [hi]
    exact hm
  have hvanish : Tendsto (fun n => (aTri : ℝ) * (1 / ε / (a n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds.div_atTop haa : Tendsto (fun n => (1 / ε) / (a n : ℝ)) atTop
        (𝓝 0)).const_mul (aTri : ℝ)
  rw [Metric.tendstoUniformlyOn_iff] at hint ⊢
  intro δ hδ
  let d := δ / (3 * ((aTri : ℝ) + 1))
  have hd : 0 < d := by dsimp [d]; positivity
  filter_upwards [hint d hd, herr (δ / 3) (by positivity),
    hvanish.eventually_lt_const (show 0 < δ / 3 by positivity)] with n hn herror hvan t ht
  let i := min ⌊(p n : ℝ) ^ (3 / 2 : ℝ) * t⌋₊ (τ n)
  let sum := (∑ k ∈ Finset.range i, 1 / (P n k : ℝ)) / √(p n : ℝ)
  let Ht := ((H n i : ℝ) - H n 0) / √(p n : ℝ)
  have hpS := Real.sqrt_pos.2 (hpR n)
  have hh : |Ht - (aTri : ℝ) * sum| ≤ δ / 3 := by
    dsimp only [Ht, sum]
    rw [← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hpS, div_le_iff₀ hpS]
    exact herror _ (Nat.floor_mono (mul_le_mul_of_nonneg_left ht (by positivity)))
  have hb : |(aTri : ℝ) * stoppedIntegral (y n) (s' n) t - (aTri : ℝ) * sum| < δ / 3 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ aTri from aTri.2)]
    exact (mul_le_mul_of_nonneg_left (hmesh n t) aTri.2).trans_lt hvan
  have hnear := hn t ht
  rw [Real.dist_eq] at hnear
  have hc : |(aTri : ℝ) * stoppedIntegral x s t -
      (aTri : ℝ) * stoppedIntegral (y n) (s' n) t| < δ / 3 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ aTri from aTri.2)]
    have hmul := mul_le_mul_of_nonneg_left hnear.le aTri.2
    apply hmul.trans_lt
    dsimp [d]
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity : 0 < 3 * ((aTri : ℝ) + 1))
      (by norm_num : (0 : ℝ) < 3)]
    nlinarith
  change dist ((aTri : ℝ) * stoppedIntegral x s t) Ht < δ
  rw [Real.dist_eq]
  have h₁ := abs_sub_le ((aTri : ℝ) * stoppedIntegral x s t)
    ((aTri : ℝ) * stoppedIntegral (y n) (s' n) t) Ht
  have h₂ := abs_sub_le ((aTri : ℝ) * stoppedIntegral (y n) (s' n) t) ((aTri : ℝ) * sum) Ht
  rw [abs_sub_comm ((aTri : ℝ) * sum) Ht] at h₂
  linarith

/-- On a compact interval with perimeter uniformly above the cutoff, the stopped
estimate gives convergence of the centered, unstopped peeling-height clock. -/
theorem tendstoUniformlyOn_centered_height_of_errors {p : ℕ → ℕ} (hp : ∀ n, 0 < p n)
    (htop : Tendsto p atTop atTop)
    {P H : ℕ → ℕ → ℕ} {x : ℝ≥0 → ℝ} (hx : IsCadlag x)
    (hperim : J1Tendsto (fun n => meshPath ((p n : ℝ≥0) ^ (3 / 2 : ℝ))
      (fun i => (P n i : ℝ) / p n)) x)
    {ε : ℝ} (hε : 0 < ε) {R : ℝ≥0} (hR : 0 < R)
    (hlow : ∀ t < R, ε < x t)
    (hpre : ∀ᶠ n in atTop, ∀ i < ⌊(p n : ℝ) ^ (3 / 2 : ℝ) * R⌋₊,
      ε * p n < (P n i : ℝ))
    (herr : ∀ δ > 0, ∀ᶠ n in atTop, ∀ i ≤ ⌊(p n : ℝ) ^ (3 / 2 : ℝ) * R⌋₊,
      let j := Corollary18Node.stoppedIndex (P n) (ε * p n) i
      |(H n j : ℝ) - H n 0 - (aTri : ℝ) * (∑ k ∈ Finset.range j, 1 / (P n k : ℝ))| ≤
        δ * √(p n : ℝ)) :
    TendstoUniformlyOn (fun n (t : ℝ≥0) =>
      ((H n ⌊(p n : ℝ) ^ (3 / 2 : ℝ) * t⌋₊ : ℝ) - H n 0) / √(p n : ℝ))
      (fun t => (aTri : ℝ) * ∫ v in (0 : ℝ)..(t : ℝ), 1 / x v.toNNReal) atTop (Iic R) := by
  classical
  let a (n : ℕ) : ℝ≥0 := (p n : ℝ≥0) ^ (3 / 2 : ℝ)
  let N (n : ℕ) := ⌊(p n : ℝ) ^ (3 / 2 : ℝ) * R⌋₊
  let τ (n : ℕ) := if ∀ i < N n, ε * p n < (P n i : ℝ) then N n else 0
  have heq : τ =ᶠ[atTop] N := hpre.mono fun n hn => ite_eq_left hn
  have ha : Tendsto a atTop atTop := by
    apply NNReal.tendsto_coe_atTop.mp
    simpa only [a, NNReal.coe_rpow, NNReal.coe_natCast, Function.comp_def] using
      (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 2 by norm_num)).comp
        (tendsto_natCast_atTop_atTop.comp htop)
  have hτ : Tendsto (fun n => (τ n : ℝ≥0) / a n) atTop (𝓝 R) := by
    apply (NNReal.tendsto_coe.mp ?_).congr'
      (heq.mono fun n hn => by rw [hn])
    simpa only [N, a, NNReal.coe_div, NNReal.coe_rpow, NNReal.coe_natCast]
      using tendsto_scaled_floor a ha hR
  have hτlow (n i : ℕ) (hi : i < τ n) : ε * p n < (P n i : ℝ) := by
    unfold τ at hi
    split at hi
    · rename_i h
      exact h i hi
    · omega
  have herr' (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ n in atTop, ∀ i ≤ N n,
        |(H n (min i (τ n)) : ℝ) - H n 0 -
          (aTri : ℝ) * (∑ k ∈ Finset.range (min i (τ n)), 1 / (P n k : ℝ))| ≤
            δ * √(p n : ℝ) := by
    filter_upwards [herr δ hδ, heq, hpre] with n hn he hpre i hi
    rw [he, min_eq_left hi]
    have hn' := hn i hi
    have he' : Corollary18Node.stoppedIndex (P n) (ε * p n) i = i := by
      unfold Corollary18Node.stoppedIndex
      split
      · rename_i h
        exact min_eq_left (le_of_not_gt fun hlt =>
          (hpre _ (hlt.trans_le hi)).not_ge (Nat.find_spec h))
      · rfl
    simpa only [he'] using hn'
  have h := tendstoUniformlyOn_stopped_height hp htop hε hτlow hx hlow hτ hperim herr'
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro δ hδ
  filter_upwards [h δ hδ, heq] with n hn he t ht
  have hi : ⌊(p n : ℝ) ^ (3 / 2 : ℝ) * t⌋₊ ≤ N n :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left ht (by positivity))
  simpa only [he, min_eq_left hi, stoppedIntegral,
    min_eq_left (NNReal.coe_le_coe.mpr ht)] using hn t ht

end PlanarMapsGrowthFragmentations.Corollary19Node
