/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma13RootEvents
public import PlanarMapsGrowthFragmentations.Proofs.Lemma13LayersBound

/-!
# The predictable drift of the truncated perimeter increments
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace Lemma13Geometry

open Proposition3Finite

/-- Truncate the signed perimeter increment by discarding jumps of magnitude at least `B`. -/
noncomputable def clippedJump (B m n : ℕ) : ℝ :=
  if (B : ℝ) ≤ |(n : ℝ) - m| then 0 else (n : ℝ) - m

/-- The truncated jump is measurable as a function of its two perimeter coordinates. -/
theorem measurable_clippedJump {Ω : Type*} [MeasurableSpace Ω] {m n : Ω → ℕ}
    (hm : Measurable m) (hn : Measurable n) (B : ℕ) :
    Measurable (fun ω => clippedJump B (m ω) (n ω)) := by
  let c : ℕ → ℝ := fun k => k
  have hc : Measurable c := measurable_of_countable _
  have hd : Measurable (fun ω => ((n ω : ℝ) - m ω)) := (hc.comp hn).sub (hc.comp hm)
  exact Measurable.ite (measurableSet_le measurable_const (continuous_abs.measurable.comp hd))
    measurable_const hd

/-- The truncated jump is bounded by the truncation level. -/
theorem abs_clippedJump_le (B m n : ℕ) : |clippedJump B m n| ≤ B := by
  unfold clippedJump
  split
  · simp
  · rename_i h
    exact (lt_of_not_ge h).le

private theorem clippedJump_grow {B m : ℕ} (hB : 2 ≤ B) :
    clippedJump B m (eventPerimeter m .grow) = 1 := by
  have hb : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  simp [clippedJump, eventPerimeter, not_le.mpr hb]

private theorem clippedJump_split {B m k : ℕ} (hk : k < m) :
    clippedJump B m (eventPerimeter m (.split k)) =
      -(if B ≤ min k (m - 1 - k) then 0 else (min k (m - 1 - k) : ℕ) : ℝ) := by
  simp only [clippedJump, eventPerimeter_split_sub hk, abs_neg, Nat.abs_cast, Nat.cast_le]
  split <;> simp

private theorem sum_clippedJump {B m : ℕ} (hB : 2 ≤ B) :
    bNew m * clippedJump B m (eventPerimeter m .grow) +
      (∑ k ∈ Finset.range m, bSplit m k * clippedJump B m (eventPerimeter m (.split k))) =
        truncatedPerimeterDrift B m := by
  rw [clippedJump_grow hB, mul_one, truncatedPerimeterDrift, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [clippedJump_split (Finset.mem_range.mp hk), mul_neg]
  split <;> simp

/-- The expectation of the truncated jump obeys the same bound. -/
theorem abs_truncatedPerimeterDrift_le_cutoff {B m : ℕ} (hB : 2 ≤ B) (hm : 3 ≤ m) :
    |truncatedPerimeterDrift B m| ≤ B := by
  have hm' : 1 ≤ m := by omega
  have hg := K1Weights.bNew_nonneg partitionFunction hm'
  have hs (k : ℕ) (hk : k ∈ Finset.range m) : 0 ≤ bSplit m k :=
    K1Weights.bSplit_nonneg partitionFunction hm' (Finset.mem_range.mp hk)
  have he := K1Weights.peeling_probabilities partitionFunction hm'
  simp only [ite_eq_right (show m ≠ 2 by omega), add_zero] at he
  rw [← sum_clippedJump hB]
  calc
    _ ≤ bNew m * B + ∑ k ∈ Finset.range m, bSplit m k * B := by
      refine (abs_add_le ..).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg hg]
        exact mul_le_mul_of_nonneg_left (abs_clippedJump_le ..) hg
      · refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun k hk => ?_)
        rw [abs_mul, abs_of_nonneg (hs k hk)]
        exact mul_le_mul_of_nonneg_left (abs_clippedJump_le ..) (hs k hk)
    _ = _ := by rw [← Finset.sum_mul, ← add_mul, he, one_mul]

private theorem rootEventMean_clippedJump {B m : ℕ} (hB : 2 ≤ B) (hm : 3 ≤ m) :
    rootEventMean (fun m e => ENNReal.ofReal ((B : ℝ) +
      clippedJump B m (eventPerimeter m e))) m =
        ENNReal.ofReal ((B : ℝ) + truncatedPerimeterDrift B m) := by
  have hm' : 1 ≤ m := by omega
  have hg := K1Weights.bNew_nonneg partitionFunction hm'
  have hs (k : ℕ) (hk : k ∈ Finset.range m) : 0 ≤ bSplit m k :=
    K1Weights.bSplit_nonneg partitionFunction hm' (Finset.mem_range.mp hk)
  have hnn (e) : 0 ≤ (B : ℝ) + clippedJump B m (eventPerimeter m e) := by
    have := (abs_le.mp (abs_clippedJump_le B m (eventPerimeter m e))).1
    linarith
  have hscale (k : ℕ) (hk : k ∈ Finset.range m) :
      ENNReal.ofReal (bSplit m k) * ENNReal.ofReal ((B : ℝ) +
        clippedJump B m (eventPerimeter m (.split k))) =
        ENNReal.ofReal (bSplit m k * ((B : ℝ) + clippedJump B m (eventPerimeter m (.split k)))) :=
    (ENNReal.ofReal_mul (hs k hk)).symm
  unfold rootEventMean
  rw [tsum_events_large hm (fun e => ENNReal.ofReal (eventWeight m e) *
    ENNReal.ofReal ((B : ℝ) + clippedJump B m (eventPerimeter m e)))]
  simp only [eventWeight]
  rw [← ENNReal.ofReal_mul hg, Finset.sum_congr rfl hscale,
    ← ENNReal.ofReal_sum_of_nonneg (fun k hk => mul_nonneg (hs k hk) (hnn _)),
    ← ENNReal.ofReal_add (mul_nonneg hg (hnn _))
      (Finset.sum_nonneg fun k hk => mul_nonneg (hs k hk) (hnn _))]
  congr 1
  have he := K1Weights.peeling_probabilities partitionFunction hm'
  simp only [ite_eq_right (show m ≠ 2 by omega), add_zero] at he
  simp only [mul_add, Finset.sum_add_distrib]
  calc
    _ = (bNew m + ∑ k ∈ Finset.range m, bSplit m k) * B +
        (bNew m * clippedJump B m (eventPerimeter m .grow) +
          ∑ k ∈ Finset.range m, bSplit m k * clippedJump B m (eventPerimeter m (.split k))) := by
      rw [add_mul, Finset.sum_mul]
      ring
    _ = _ := by rw [he, one_mul, sum_clippedJump hB]

/-- On a predictable test set of live root cycles the truncated increment has its kernel mean. -/
theorem setIntegral_root_clippedJump {A : PeelingAlgorithm} (hA : A.IsLayers) (p i : ℕ) (hp : 1 ≤ p)
    {B : ℕ} (hB : 2 ≤ B) {S : Set Triangulation} (hS : MeasurableSet[rootFiltration hA i] S)
    (hlarge : ∀ T ∈ S, 3 ≤ (A.cycle T [] i).length) :
    (∫ T in S, clippedJump B (A.cycle T [] i).length (A.cycle T [] (i + 1)).length ∂boltzmann p) =
      ∫ T in S, truncatedPerimeterDrift B (A.cycle T [] i).length ∂boltzmann p := by
  let := boltzmannProbability p hp
  let μ := (boltzmann p).restrict S
  let X (T : Triangulation) := clippedJump B (A.cycle T [] i).length (A.cycle T [] (i + 1)).length
  let Y (T : Triangulation) := truncatedPerimeterDrift B (A.cycle T [] i).length
  have ha := ae_restrict_mem (μ := boltzmann p) ((rootFiltration hA).le _ _ hS)
  have hmX : Measurable X := measurable_clippedJump (measurable_rootState hA i).fst
    (measurable_rootState hA (i + 1)).fst B
  have hmY : Measurable Y := by
    show Measurable (truncatedPerimeterDrift B ∘ fun T => (A.cycle T [] i).length)
    exact (measurable_of_countable _).comp (measurable_rootState hA i).fst
  have hX : Integrable X μ := Integrable.of_bound hmX.aestronglyMeasurable B
    (ae_of_all _ fun T => by
      simpa [Real.norm_eq_abs, X] using abs_clippedJump_le B
        (A.cycle T [] i).length (A.cycle T [] (i + 1)).length)
  have hY : Integrable Y μ := Integrable.of_bound hmY.aestronglyMeasurable B
    (ha.mono fun T hT => by simpa [Real.norm_eq_abs, Y] using
      abs_truncatedPerimeterDrift_le_cutoff hB (hlarge T hT))
  have h := setLIntegral_root_perimeter hA p i
    (fun m n => ENNReal.ofReal (B + clippedJump B m n)) hS
  have he : S ∩ {T | 3 ≤ (A.cycle T [] i).length} = S := inter_eq_left.mpr hlarge
  rw [he] at h
  have h' : (∫⁻ T, ENNReal.ofReal ((B : ℝ) + X T) ∂μ) =
      ∫⁻ T, ENNReal.ofReal ((B : ℝ) + Y T) ∂μ :=
    h.trans (lintegral_congr_ae (ha.mono fun _ hT => rootEventMean_clippedJump hB (hlarge _ hT)))
  have hx : 0 ≤ᵐ[μ] fun T => (B : ℝ) + X T := ae_of_all _ fun T => by
    have := (abs_le.mp (abs_clippedJump_le B (A.cycle T [] i).length
      (A.cycle T [] (i + 1)).length)).1
    change 0 ≤ (B : ℝ) + clippedJump B (A.cycle T [] i).length (A.cycle T [] (i + 1)).length
    linarith
  have hy : 0 ≤ᵐ[μ] fun T => (B : ℝ) + Y T := ha.mono fun T hT => by
    have := (abs_le.mp (abs_truncatedPerimeterDrift_le_cutoff hB (hlarge T hT))).1
    change 0 ≤ (B : ℝ) + truncatedPerimeterDrift B (A.cycle T [] i).length
    linarith
  have hz := congrArg ENNReal.toReal h'
  rw [← integral_eq_lintegral_of_nonneg_ae hx (measurable_const.add hmX).aestronglyMeasurable,
    ← integral_eq_lintegral_of_nonneg_ae hy (measurable_const.add hmY).aestronglyMeasurable,
    integral_add (integrable_const (B : ℝ)) hX,
    integral_add (integrable_const (B : ℝ)) hY] at hz
  exact add_left_cancel hz

end Lemma13Geometry
end PlanarMapsGrowthFragmentations
