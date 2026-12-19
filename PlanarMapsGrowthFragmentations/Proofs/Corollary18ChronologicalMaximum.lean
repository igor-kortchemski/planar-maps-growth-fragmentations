/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary18ChronologicalVariance
public import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Maximum of the chronological height martingale

A fixed career horizon bounds the total number of nonzero increments, even when the
exploration makes many intervening peels of other holes.
-/

@[expose] public section

open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.Corollary18Node

open Lemma13Geometry PeelingD2 Proposition3Finite

/-- Among any finite number of exploration peels there are at most N first peels
whose chronological age is below N. -/
theorem card_chronologicalCutoffPeel_le (A : PeelingAlgorithm) (cutoff b : ℝ) (u : Ulam)
    (N J : ℕ) (T : Triangulation) :
    ((Finset.range J).filter (fun n => T ∈ chronologicalCutoffPeel A cutoff b u N n)).card ≤ N := by
  let S := (Finset.range J).filter (fun n => T ∈ chronologicalCutoffPeel A cutoff b u N n)
  have he (n : ℕ) (hn : n ∈ S) :
      ∃ i < N, chronologicalPeelTime A cutoff u i T = (n : WithTop ℕ) := by
    obtain ⟨i, hi, htime, -⟩ := (Finset.mem_filter.mp hn).2
    exact ⟨i, hi, htime⟩
  let f (n : ℕ) := if hn : n ∈ S then (he n hn).choose else 0
  have hf (n : ℕ) (hn : n ∈ S) :
      f n < N ∧ chronologicalPeelTime A cutoff u (f n) T = (n : WithTop ℕ) := by
    simpa only [f, dite_eq_left hn] using (he n hn).choose_spec
  have hcard : S.card ≤ (Finset.range N).card := by
    refine Finset.card_le_card_of_injOn f (fun n hn => Finset.mem_range.mpr (hf n hn).1) ?_
    intro n hn k hk heq
    have htime := (hf k hk).2
    rw [← heq] at htime
    exact WithTop.coe_injective ((hf n hn).2.symm.trans htime)
  simpa only [Finset.card_range] using hcard

private theorem sum_measure_chronologicalCutoffPeel_le (A : PeelingAlgorithm) (hA : A.IsLayers)
    (p : ℕ) (hp : 1 ≤ p) (cutoff b : ℝ) (u : Ulam) (N J : ℕ) :
    ∑ n ∈ Finset.range J, (boltzmann p).real (chronologicalCutoffPeel A cutoff b u N n) ≤ N := by
  let := boltzmannProbability p hp
  let μ := boltzmann p
  let S := chronologicalCutoffPeel A cutoff b u N
  have hm (n : ℕ) : MeasurableSet (S n) := A.filtration.le _ _
    (measurableSet_chronologicalCutoffPeel A hA cutoff b u N n)
  let f (n : ℕ) := (S n).indicator (1 : Triangulation → ℝ)
  have hint (n : ℕ) : Integrable (f n) μ := (integrable_const 1).indicator (hm n)
  have he (n : ℕ) : μ.real (S n) = ∫ T, f n T ∂μ := (integral_indicator_one (hm n)).symm
  change (∑ n ∈ Finset.range J, μ.real (S n)) ≤ (N : ℝ)
  simp_rw [he]
  rw [← integral_finsetSum _ (fun n _ => hint n)]
  calc
    _ ≤ ∫ _ : Triangulation, (N : ℝ) ∂μ := by
      apply integral_mono (integrable_finsetSum _ (fun n _ => hint n)) (integrable_const _)
      intro T
      have h := card_chronologicalCutoffPeel_le A cutoff b u N J T
      simpa only [f, indicator_apply, Pi.one_apply, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul, mul_one, Nat.cast_le] using (Nat.cast_le.mpr h : _ ≤ (N : ℝ))
    _ = _ := by simp [μ]

/-- At every deterministic exploration horizon the stopped chronological martingale has
second moment bounded in terms of its career horizon. -/
theorem integral_sq_chronologicalCutoffHeight_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : PeelingAlgorithm), A.IsLayers → ∀ (p : ℕ), 1 ≤ p →
      ∀ (cutoff b : ℝ), 2 ≤ b → ∀ (u : Ulam) (N J : ℕ),
        (∫ T, centeredSelectedHeight A (chronologicalCutoffPeel A cutoff b u N) J T ^ 2
          ∂boltzmann p) ≤ C * b ^ (-(3 / 2) : ℝ) * N := by
  obtain ⟨C, hC, hbound⟩ := integral_sq_centeredSelectedStep_le
  refine ⟨C, hC, ?_⟩
  intro A hA p hp cutoff b hb u N J
  let := boltzmannProbability p hp
  let S := chronologicalCutoffPeel A cutoff b u N
  let M := centeredSelectedHeight A S
  have hS (n : ℕ) : MeasurableSet[A.filtration n] (S n) :=
    measurableSet_chronologicalCutoffPeel A hA cutoff b u N n
  have hper (n : ℕ) (T : Triangulation) (hT : T ∈ S n) : b < (selectedCycle A T n).length := by
    obtain ⟨i, hi, htime, hcur, hpast⟩ := hT
    exact hcur
  have hlarge (n : ℕ) (T : Triangulation) (hT : T ∈ S n) :
      3 ≤ (selectedCycle A T n).length := by
    exact_mod_cast hb.trans_lt (hper n T hT)
  have hM : Martingale M A.filtration (boltzmann p) :=
    martingale_chronologicalCutoffHeight A hA p hp cutoff b hb u N
  have h0 : M 0 = 0 := by funext T; simp [M, centeredSelectedHeight]
  have hMbound (n : ℕ) : ∃ K : ℝ, ∀ T, |M n T| ≤ K := by
    refine ⟨(n : ℝ) * 2, fun T => ?_⟩
    change |∑ k ∈ Finset.range n, centeredSelectedStep A S k T| ≤ _
    exact (Finset.abs_sum_le_sum_abs ..).trans (by
      simpa using Finset.sum_le_sum (s := Finset.range n)
        (fun k _ => abs_centeredSelectedStep_le A hA S hlarge k T))
  rw [integral_sq_martingale_eq_sum hM h0 hMbound]
  calc
    _ ≤ ∑ i ∈ Finset.range J, C * b ^ (-(3 / 2) : ℝ) * (boltzmann p).real (S i) := by
      apply Finset.sum_le_sum
      intro i hi
      simpa only [M, centeredSelectedHeight, Finset.sum_range_succ, add_sub_cancel_left]
        using hbound A hA p hp b hb S hS hper i
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_measure_chronologicalCutoffPeel_le
        A hA p hp cutoff b u N J) (mul_nonneg hC.le (by positivity))

/-- The maximal fluctuation over all exploration times is controlled by the prescribed
chronological career horizon. -/
theorem measure_chronologicalCutoffHeight_max_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : PeelingAlgorithm), A.IsLayers → ∀ (p : ℕ), 1 ≤ p →
      ∀ (cutoff b : ℝ), 2 ≤ b → ∀ (u : Ulam) (N : ℕ) {r : ℝ}, 0 < r →
        boltzmann p {T | ∃ n, r ≤
          |centeredSelectedHeight A (chronologicalCutoffPeel A cutoff b u N) n T|} ≤
          ENNReal.ofReal ((1 + C * b ^ (-(3 / 2) : ℝ) * N) / r) := by
  obtain ⟨C, hC, hsq⟩ := integral_sq_chronologicalCutoffHeight_le
  refine ⟨C, hC, ?_⟩
  intro A hA p hp cutoff b hb u N r hr
  let := boltzmannProbability p hp
  let μ := boltzmann p
  let S := chronologicalCutoffPeel A cutoff b u N
  let M := centeredSelectedHeight A S
  let B (J : ℕ) := {T | ∃ n ≤ J, r ≤ |M n T|}
  have he : {T | ∃ n, r ≤ |M n T|} = ⋃ J, B J := by
    ext T
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨n, hn⟩ => ⟨n, n, le_rfl, hn⟩, fun ⟨J, n, hJ, hn⟩ => ⟨n, hn⟩⟩
  have hm : Monotone B := fun i j hij _ ⟨n, hn, h⟩ => ⟨n, hn.trans hij, h⟩
  have hM : Martingale M A.filtration μ :=
    martingale_chronologicalCutoffHeight A hA p hp cutoff b hb u N
  change μ {T | ∃ n, r ≤ |M n T|} ≤ _
  rw [he, hm.measure_iUnion]
  apply iSup_le
  intro J
  have hi : Integrable (fun T => M J T ^ 2) μ := by
    have hg : Measurable (M J) := (hM.stronglyMeasurable J).measurable.mono
      (A.filtration.le _) le_rfl
    refine Integrable.of_bound (hg.pow_const 2).aestronglyMeasurable (((J : ℝ) * 2) ^ 2)
      (ae_of_all _ fun T => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    change |∑ n ∈ Finset.range J, centeredSelectedStep A S n T| ≤ _
    have hlarge (n : ℕ) (T : Triangulation) (hT : T ∈ S n) :
        3 ≤ (selectedCycle A T n).length := by
      obtain ⟨i, hi, htime, hcur, hpast⟩ := hT
      exact_mod_cast hb.trans_lt hcur
    exact (Finset.abs_sum_le_sum_abs ..).trans (by
      simpa using Finset.sum_le_sum (s := Finset.range J)
        (fun n _ => abs_centeredSelectedStep_le A hA S hlarge n T))
  refine (measure_martingale_max_le hM J hr).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hr.le))
  calc
    _ ≤ ∫ T, 1 + M J T ^ 2 ∂μ := by
      apply integral_mono (hM.integrable J).abs ((integrable_const _).add hi)
      intro T
      change |M J T| ≤ 1 + M J T ^ 2
      rw [← sq_abs]
      nlinarith [sq_nonneg (|M J T| - 1)]
    _ ≤ _ := by
      rw [integral_add (integrable_const (1 : ℝ)) hi]
      simpa using add_le_add_left (hsq A hA p hp cutoff b hb u N J) 1

/-- With the peeling and height scalings of Corollary 18, the chronological
martingale's maximal fluctuation tends to zero in probability. -/
theorem tendsto_measure_chronologicalCutoffHeight_max (A : PeelingAlgorithm) (hA : A.IsLayers)
    (u : Ulam) {ε : ℝ} (hε : 0 < ε) (cutoff : ℕ → ℝ) (L : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun p : ℕ => boltzmann p {T | ∃ n, r * √(p : ℝ) ≤
      |centeredSelectedHeight A
        (chronologicalCutoffPeel A (cutoff p) (ε * p) u ⌊(p : ℝ) ^ (3 / 2 : ℝ) * L⌋₊)
        n T|}) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := measure_chronologicalCutoffHeight_max_le
  let D := 1 + C * ε ^ (-(3 / 2) : ℝ) * (L : ℝ)
  have hcast : Tendsto (fun p : ℕ => (p : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlarge := (hcast.const_mul_atTop hε).eventually_ge_atTop (2 : ℝ)
  have hden := (Real.tendsto_sqrt_atTop.comp hcast).const_mul_atTop hr
  have hlim : Tendsto (fun p : ℕ => D / (r * √(p : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hlim' : Tendsto (fun p : ℕ => ENNReal.ofReal (D / (r * √(p : ℝ)))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hlarge, eventually_ge_atTop (1 : ℕ)] with p hb hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hεp : 0 < ε * (p : ℝ) := mul_pos hε hp'
  have hrp : 0 < r * √(p : ℝ) := mul_pos hr (Real.sqrt_pos.mpr hp')
  let N := ⌊(p : ℝ) ^ (3 / 2 : ℝ) * L⌋₊
  refine (hbound A hA p hp (cutoff p) (ε * p) hb u N hrp).trans ?_
  apply ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hrp.le)
  have hN : (N : ℝ) ≤ (p : ℝ) ^ (3 / 2 : ℝ) * L := Nat.floor_le (by positivity)
  have hscale : (ε * p) ^ (-(3 / 2) : ℝ) * ((p : ℝ) ^ (3 / 2 : ℝ) * L) =
      ε ^ (-(3 / 2) : ℝ) * L := by
    rw [Real.mul_rpow hε.le hp'.le, mul_assoc, ← mul_assoc ((p : ℝ) ^ _),
      ← Real.rpow_add hp']
    norm_num
  have hh := mul_le_mul_of_nonneg_left hN
    (show 0 ≤ C * (ε * p) ^ (-(3 / 2) : ℝ) by positivity)
  dsimp only [D]
  rw [mul_assoc, mul_assoc] at hh
  rw [hscale] at hh
  linarith

end PlanarMapsGrowthFragmentations.Corollary18Node
