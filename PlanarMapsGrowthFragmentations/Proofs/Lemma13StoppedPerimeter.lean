/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma13TruncatedPerimeter
public import PlanarMapsGrowthFragmentations.Proofs.Lemma13BlockMaximum

/-!
# Stopped perimeter increments on a block of root peels
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace Lemma13Geometry

/-- The perimeter at the cutoff entrance, or at the given index if earlier. -/
noncomputable def stoppedPerimeter (A : PeelingAlgorithm) (b : ℝ) (i : ℕ)
    (T : Triangulation) : ℕ :=
  (A.cycle T [] (cutIndex A b i T)).length

/-- The cut at the next index advances by one exactly when the current peel is active. -/
theorem cutIndex_succ (A : PeelingAlgorithm) (b : ℝ) (i : ℕ) (T : Triangulation) :
    cutIndex A b (i + 1) T =
      if T ∈ aboveCutoff A b i then i + 1 else cutIndex A b i T := by
  have he := mem_aboveCutoff_iff_le_cutIndex (A := A) (b := b) (T := T) (Nat.lt_succ_self i)
  by_cases h : T ∈ aboveCutoff A b i
  · rw [ite_eq_left h]
    exact le_antisymm (cutIndex_le A b (i + 1) T) (Nat.succ_le_of_lt (he.mp h))
  · rw [ite_eq_right h]
    have hle : cutIndex A b (i + 1) T ≤ i :=
      le_of_not_gt (fun hl => h (he.mpr hl))
    unfold cutIndex
    by_cases h' : ∃ k, ((A.cycle T [] k).length : ℝ) ≤ b
    · have hmin : min (i + 1) (Nat.find h') ≤ i := by
        simpa only [cutIndex, dite_eq_left h'] using hle
      have hh : Nat.find h' ≤ i := by omega
      simp only [dite_eq_left h', min_eq_right hh, min_eq_right (hh.trans (Nat.le_succ i))]
    · have hh : i + 1 ≤ i := by simpa only [cutIndex, dite_eq_right h'] using hle
      omega

/-- Before an active peel the stopped index is the current index. -/
theorem cutIndex_eq_of_aboveCutoff {A : PeelingAlgorithm} {b : ℝ} {i : ℕ} {T : Triangulation}
    (h : T ∈ aboveCutoff A b i) : cutIndex A b i T = i := by
  unfold cutIndex
  split
  · rename_i he
    have hh := Nat.find_spec he
    have hlt : i < Nat.find he := lt_of_not_ge fun hle => (h _ hle).not_ge hh
    exact min_eq_left hlt.le
  · rfl

/-- The stopped perimeter is measurable by induction on the cap. -/
theorem measurable_stoppedPerimeter {A : PeelingAlgorithm} (hA : A.IsLayers) (b : ℝ) (i : ℕ) :
    Measurable (stoppedPerimeter A b i) := by
  induction i with
  | zero =>
    have he : stoppedPerimeter A b 0 = fun T => (A.cycle T [] 0).length := by
      funext T
      rw [stoppedPerimeter, Nat.eq_zero_of_le_zero (cutIndex_le A b 0 T)]
    rw [he]
    exact (measurable_rootState hA 0).fst
  | succ i ih =>
    have he : stoppedPerimeter A b (i + 1) =
        (aboveCutoff A b i).piecewise (fun T => (A.cycle T [] (i + 1)).length)
          (stoppedPerimeter A b i) := by
      funext T
      by_cases h : T ∈ aboveCutoff A b i <;> simp [h, stoppedPerimeter, cutIndex_succ]
    rw [he]
    exact (measurable_rootState hA (i + 1)).fst.piecewise
      ((rootFiltration hA).le i _ (measurableSet_aboveCutoff hA)) ih

/-- The truncated increment, discarded tail and predictable drift all vanish after the cutoff. -/
noncomputable def stoppedClippedJump (A : PeelingAlgorithm) (b : ℝ) (B i : ℕ) :
    Triangulation → ℝ :=
  (aboveCutoff A b i).indicator
    (fun T => clippedJump B (A.cycle T [] i).length (A.cycle T [] (i + 1)).length)

noncomputable def stoppedPerimeterTail (A : PeelingAlgorithm) (b : ℝ) (B i : ℕ) :
    Triangulation → ℝ :=
  (aboveCutoff A b i).indicator fun T =>
    let d := ((A.cycle T [] (i + 1)).length : ℝ) - (A.cycle T [] i).length
    if (B : ℝ) ≤ |d| then d else 0

noncomputable def stoppedPerimeterDrift (A : PeelingAlgorithm) (b : ℝ) (B i : ℕ) :
    Triangulation → ℝ :=
  (aboveCutoff A b i).indicator fun T => truncatedPerimeterDrift B (A.cycle T [] i).length

/-- Retained increments are bounded by the truncation level. -/
theorem abs_stoppedClippedJump_le (A : PeelingAlgorithm) (b : ℝ) (B i : ℕ)
    (T : Triangulation) : |stoppedClippedJump A b B i T| ≤ B := by
  by_cases hT : T ∈ aboveCutoff A b i
  · rw [stoppedClippedJump, indicator_of_mem hT]
    exact abs_clippedJump_le ..
  · simp [stoppedClippedJump, hT]

/-- The predictable truncated drift obeys the truncation bound. -/
theorem abs_stoppedPerimeterDrift_le {A : PeelingAlgorithm} {b : ℝ} (hb : 2 ≤ b)
    {B : ℕ} (hB : 2 ≤ B) (i : ℕ) (T : Triangulation) : |stoppedPerimeterDrift A b B i T| ≤ B := by
  by_cases hT : T ∈ aboveCutoff A b i
  · rw [stoppedPerimeterDrift, indicator_of_mem hT]
    exact abs_truncatedPerimeterDrift_le_cutoff hB (large_of_aboveCutoff hb hT)
  · simp [stoppedPerimeterDrift, hT]

/-- The stopped perimeter increment splits into its retained part and its tail. -/
theorem stoppedPerimeter_succ_sub (A : PeelingAlgorithm) (b : ℝ) (B i : ℕ) (T : Triangulation) :
    (stoppedPerimeter A b (i + 1) T : ℝ) - stoppedPerimeter A b i T =
      stoppedClippedJump A b B i T + stoppedPerimeterTail A b B i T := by
  by_cases h : T ∈ aboveCutoff A b i
  · simp only [stoppedPerimeter, cutIndex_succ, ite_eq_left h, cutIndex_eq_of_aboveCutoff h,
      stoppedClippedJump, stoppedPerimeterTail, indicator_of_mem h, clippedJump]
    split <;> simp
  · simp [stoppedPerimeter, cutIndex_succ, stoppedClippedJump, stoppedPerimeterTail, h]

/-- The absolute discarded tail has a uniformly small expectation. -/
theorem integral_abs_stoppedPerimeterTail {A : PeelingAlgorithm} (hA : A.IsLayers)
    {p : ℕ} (hp : 1 ≤ p) {b : ℝ} (hb : 2 ≤ b) {B : ℕ} (hB : 2 ≤ B)
    {η : ℝ} (hη : 0 ≤ η) (hmean : ∀ m ≥ 1, perimeterTailMean B m ≤ η) (i : ℕ) :
    Integrable (fun T => |stoppedPerimeterTail A b B i T|) (boltzmann p) ∧
      (∫ T, |stoppedPerimeterTail A b B i T| ∂boltzmann p) ≤ η := by
  let := boltzmannProbability p hp
  let S := aboveCutoff A b i
  let μ := boltzmann p
  let X := fun T => |stoppedPerimeterTail A b B i T|
  have hS : MeasurableSet[rootFiltration hA i] S := measurableSet_aboveCutoff hA
  have hs := (rootFiltration hA).le _ _ hS
  have hme : Measurable X := by
    let c : ℕ → ℝ := fun m => m
    have hc : Measurable c := measurable_of_countable _
    have hd : Measurable (fun T => ((A.cycle T [] (i + 1)).length : ℝ) -
        (A.cycle T [] i).length) :=
      (hc.comp (measurable_rootState hA (i + 1)).fst).sub (hc.comp (measurable_rootState hA i).fst)
    have hJ : Measurable (fun T =>
        let d := ((A.cycle T [] (i + 1)).length : ℝ) - (A.cycle T [] i).length
        if (B : ℝ) ≤ |d| then d else 0) :=
      Measurable.ite (measurableSet_le measurable_const (continuous_abs.measurable.comp hd))
        hd measurable_const
    exact continuous_abs.measurable.comp (hJ.indicator hs)
  have h := setLIntegral_root_perimeter_tail_le_of_mean hB hmean hA p i hS
    (fun _ hT => large_of_aboveCutoff hb hT)
  have he : (fun T => ENNReal.ofReal (X T)) = S.indicator (fun T =>
      let d := ((A.cycle T [] (i + 1)).length : ℝ) - (A.cycle T [] i).length
      if (B : ℝ) ≤ |d| then ENNReal.ofReal |d| else 0) := by
    funext T
    by_cases hT : T ∈ S
    · rw [indicator_of_mem hT]
      change ENNReal.ofReal |stoppedPerimeterTail A b B i T| = _
      rw [stoppedPerimeterTail, indicator_of_mem hT]
      dsimp only
      split <;> simp
    · rw [indicator_of_notMem hT]
      simp [X, stoppedPerimeterTail, show T ∉ aboveCutoff A b i from hT]
  have hi : (∫⁻ T, ENNReal.ofReal (X T) ∂μ) ≤ ENNReal.ofReal η := by
    rw [he, lintegral_indicator hs]
    exact h.trans (mul_le_of_le_one_right' (prob_le_one : μ S ≤ 1))
  have hX : Integrable X μ := by
    have hI := integrable_toReal_of_lintegral_ne_top
      (ENNReal.measurable_ofReal.comp hme).aemeasurable (hi.trans_lt ENNReal.ofReal_lt_top).ne
    simpa only [Function.comp_apply, ENNReal.toReal_ofReal (abs_nonneg _), X] using hI
  refine ⟨hX, ?_⟩
  have hw := ENNReal.toReal_mono ENNReal.ofReal_ne_top hi
  rwa [ENNReal.toReal_ofReal hη, ← integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ => abs_nonneg _) hme.aestronglyMeasurable] at hw

/-- The centered truncated increments summed from the start of a block. -/
noncomputable def blockPerimeterMartingale (A : PeelingAlgorithm) (b : ℝ) (B s n : ℕ)
    (T : Triangulation) : ℝ :=
  ∑ j ∈ Finset.range n, (stoppedClippedJump A b B (s + j) T -
    stoppedPerimeterDrift A b B (s + j) T)

/-- The filtration of the root twig indexed relative to the block start. -/
noncomputable def blockRootFiltration {A : PeelingAlgorithm} (hA : A.IsLayers) (s : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace Triangulation) where
  seq i := rootFiltration hA (s + i)
  mono' _ _ h := (rootFiltration hA).mono (Nat.add_le_add_left h s)
  le' i := (rootFiltration hA).le (s + i)

theorem blockPerimeterMartingale_succ_sub (A : PeelingAlgorithm) (b : ℝ) (B s n : ℕ)
    (T : Triangulation) : blockPerimeterMartingale A b B s (n + 1) T -
        blockPerimeterMartingale A b B s n T =
      stoppedClippedJump A b B (s + n) T - stoppedPerimeterDrift A b B (s + n) T := by
  simp only [blockPerimeterMartingale, Finset.sum_range_succ, add_sub_cancel_left]

/-- On any deterministic block, the centered truncated stopped perimeter is a martingale. -/
theorem martingale_blockPerimeter {A : PeelingAlgorithm} (hA : A.IsLayers) {p : ℕ}
    (hp : 1 ≤ p) {b : ℝ} (hb : 2 ≤ b) {B : ℕ} (hB : 2 ≤ B) (s : ℕ) :
    Martingale (blockPerimeterMartingale A b B s) (blockRootFiltration hA s) (boltzmann p) := by
  let := boltzmannProbability p hp
  let D i T := stoppedClippedJump A b B i T - stoppedPerimeterDrift A b B i T
  have hℱ (i : ℕ) : Measurable[rootFiltration hA (i + 1)] (D i) := by
    have hm := measurable_rootState_current hA i
    have hn := measurable_rootState_current hA (i + 1)
    have hm' := hm.mono ((rootFiltration hA).mono (Nat.le_succ i)) le_rfl
    have hs : MeasurableSet[rootFiltration hA (i + 1)] (aboveCutoff A b i) :=
      (rootFiltration hA).mono (Nat.le_succ i) _ (measurableSet_aboveCutoff hA)
    have hX : Measurable[rootFiltration hA (i + 1)] (fun T =>
        clippedJump B (A.cycle T [] i).length (A.cycle T [] (i + 1)).length) :=
      @measurable_clippedJump Triangulation (rootFiltration hA (i + 1)) _ _ hm'.fst hn.fst B
    have hY : Measurable[rootFiltration hA (i + 1)] (fun T =>
        truncatedPerimeterDrift B (A.cycle T [] i).length) :=
      (measurable_of_countable (truncatedPerimeterDrift B)).comp hm'.fst
    exact (hX.indicator hs).sub (hY.indicator hs)
  have hI (i : ℕ) : Integrable (D i) (boltzmann p) :=
    Integrable.of_bound ((hℱ i).le ((rootFiltration hA).le _)).aestronglyMeasurable (2 * B)
      (ae_of_all _ fun T => by
        rw [Real.norm_eq_abs]
        refine (abs_sub ..).trans ?_
        have hx := abs_stoppedClippedJump_le A b B i T
        have hy : |stoppedPerimeterDrift A b B i T| ≤ B :=
          abs_stoppedPerimeterDrift_le hb hB i T
        linarith)
  have had : StronglyAdapted (blockRootFiltration hA s) (blockPerimeterMartingale A b B s) := by
    intro n
    apply Measurable.stronglyMeasurable
    apply Finset.measurable_fun_sum
    intro i hi
    exact (hℱ (s + i)).le ((rootFiltration hA).mono (by
      have := Finset.mem_range.mp hi
      omega : s + i + 1 ≤ s + n))
  have hM (n : ℕ) : Integrable (blockPerimeterMartingale A b B s n) (boltzmann p) :=
    integrable_finsetSum _ fun i _ => hI (s + i)
  apply martingale_of_setIntegral_eq_succ had hM
  intro n U hU
  have hshift : blockPerimeterMartingale A b B s (n + 1) =
      fun T => blockPerimeterMartingale A b B s n T + D (s + n) T := by
    funext T
    simp only [blockPerimeterMartingale, D, Finset.sum_range_succ]
  rw [hshift, integral_add (hM n).integrableOn (hI (s + n)).integrableOn]
  suffices hzero : (∫ T in U, D (s + n) T ∂boltzmann p) = 0 by rw [hzero, add_zero]
  let i := s + n
  let S := aboveCutoff A b i
  have hs : MeasurableSet[rootFiltration hA i] S := measurableSet_aboveCutoff hA
  have hUS : MeasurableSet[rootFiltration hA i] (U ∩ S) := hU.inter hs
  have hl := setIntegral_root_clippedJump hA p i hp hB hUS
    (fun T ht => large_of_aboveCutoff hb ht.2)
  have he : D i = S.indicator (fun T =>
      clippedJump B (A.cycle T [] i).length (A.cycle T [] (i + 1)).length -
        truncatedPerimeterDrift B (A.cycle T [] i).length) := by
    funext T
    by_cases hT : T ∈ S <;> simp [D, stoppedClippedJump, stoppedPerimeterDrift, S, hT]
  change (∫ T in U, D i T ∂boltzmann p) = 0
  rw [he, integral_indicator ((rootFiltration hA).le i _ hs), Measure.restrict_restrict
    ((rootFiltration hA).le i _ hs), inter_comm S U]
  have hiX : IntegrableOn (fun T =>
      clippedJump B (A.cycle T [] i).length (A.cycle T [] (i + 1)).length)
      (U ∩ S) (boltzmann p) := by
    apply Integrable.of_bound
      ((measurable_clippedJump (measurable_rootState hA i).fst
        (measurable_rootState hA (i + 1)).fst B).aestronglyMeasurable) B
    exact ae_of_all _ fun T => by
      rw [Real.norm_eq_abs]
      exact abs_clippedJump_le ..
  have hiY : IntegrableOn (fun T => truncatedPerimeterDrift B (A.cycle T [] i).length)
      (U ∩ S) (boltzmann p) := by
    have hm : Measurable (truncatedPerimeterDrift B ∘ fun T => (A.cycle T [] i).length) :=
      (measurable_of_countable (truncatedPerimeterDrift B)).comp (measurable_rootState hA i).fst
    apply Integrable.of_bound hm.aestronglyMeasurable B
    filter_upwards [ae_restrict_mem (μ := boltzmann p) ((rootFiltration hA).le _ _ hUS)] with T ht
    rw [Real.norm_eq_abs]
    exact abs_truncatedPerimeterDrift_le_cutoff hB (large_of_aboveCutoff hb ht.2)
  rw [integral_sub hiX hiY, hl, sub_self]

end Lemma13Geometry
end PlanarMapsGrowthFragmentations
