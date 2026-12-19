/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma13RootMoments
public import Mathlib.Probability.Martingale.Basic

/-!
# The stopped, centered height martingale
-/

@[expose] public section

open MeasureTheory Set
open scoped Classical ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma13Geometry

/-- Root steps through `i` are above the cutoff. -/
def aboveCutoff (A : PeelingAlgorithm) (b : ℝ) (i : ℕ) : Set Triangulation :=
  {T | ∀ k ≤ i, b < ((A.cycle T [] k).length : ℝ)}

/-- The centered increment, stopped before peeling at or below the cutoff. -/
noncomputable def centeredHeightStep (A : PeelingAlgorithm) (b : ℝ) (i : ℕ) :
    Triangulation → ℝ :=
  (aboveCutoff A b i).indicator (fun T => rootIncrement A i T - rootDrift A i T)

/-- Centered interpolated height accumulated before the cutoff. -/
noncomputable def centeredHeight (A : PeelingAlgorithm) (b : ℝ) (n : ℕ) (T : Triangulation) : ℝ :=
  ∑ i ∈ Finset.range n, centeredHeightStep A b i T

variable {A : PeelingAlgorithm} {b : ℝ} {i : ℕ}

/-- The decision to stop at the cutoff is adapted to the root filtration. -/
theorem measurableSet_aboveCutoff (hA : A.IsLayers) :
    MeasurableSet[rootFiltration hA i] (aboveCutoff A b i) := by
  let S : Set (Fin (i + 1) → ℕ × ℕ × ℝ) :=
    ⋂ k : Fin (i + 1), {w | b < ((w k).1 : ℝ)}
  have hm : MeasurableSet S := by
    apply MeasurableSet.iInter
    intro k
    have H : Measurable (fun w : Fin (i + 1) → ℕ × ℕ × ℝ => (w k).1) :=
      (measurable_pi_apply k).fst
    exact measurableSet_lt measurable_const
      ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp H)
  refine ⟨S, hm, ?_⟩
  ext T
  simp only [S, preimage_iInter, mem_iInter, mem_preimage, mem_ofPred_eq, rootPast, rootState,
    aboveCutoff]
  exact ⟨fun h k hk => h ⟨k, by omega⟩, fun h k => h k (Nat.le_of_lt_succ k.isLt)⟩

/-- The current root state is measurable in the current root history. -/
theorem measurable_rootState_current (hA : A.IsLayers) (i : ℕ) :
    Measurable[rootFiltration hA i] (rootState A i) := by
  exact (measurable_pi_apply (Fin.last i)).comp
    (measurable_iff_comap_le.mpr le_rfl : Measurable[rootFiltration hA i] (rootPast A i))

private theorem measurable_centeredHeightStep (hA : A.IsLayers) :
    Measurable[rootFiltration hA (i + 1)] (centeredHeightStep A b i) := by
  have hm := measurable_rootState_current hA i
  have hm' := hm.mono ((rootFiltration hA).mono (Nat.le_succ i)) le_rfl
  have hpair : Measurable[rootFiltration hA (i + 1)] (rootCountPair A i) :=
    hm'.fst.prodMk hm'.snd.fst
  have hD : Measurable[rootFiltration hA (i + 1)] (rootDrift A i) := by
    unfold rootDrift
    exact (measurable_of_countable _).comp hpair
  have hI : Measurable[rootFiltration hA (i + 1)] (rootIncrement A i) :=
    (measurable_rootState_current hA (i + 1)).snd.snd.sub hm'.snd.snd
  exact (hI.sub hD).indicator ((rootFiltration hA).mono (Nat.le_succ i) _
    (measurableSet_aboveCutoff hA))

/-- The cutoff guard implies that the current root perimeter is at least three. -/
theorem large_of_aboveCutoff {T : Triangulation} (hb : 2 ≤ b)
    (h : T ∈ aboveCutoff A b i) : 3 ≤ (A.cycle T [] i).length := by
  have hh := hb.trans_lt (h i le_rfl)
  exact_mod_cast hh

/-- Centering by the ordered peeling drift gives zero integral on every event known at
the old root cycle. -/
theorem setIntegral_centeredHeightStep_eq_zero (hA : A.IsLayers) (p : ℕ) (hp : 1 ≤ p)
    (hb : 2 ≤ b) {B : Set Triangulation} (hB : MeasurableSet[rootFiltration hA i] B) :
    ∫ T in B, centeredHeightStep A b i T ∂boltzmann p = 0 := by
  let := boltzmannProbability p hp
  let D := B ∩ aboveCutoff A b i
  have hD : MeasurableSet[rootFiltration hA i] D := hB.inter (measurableSet_aboveCutoff hA)
  have hd (T : Triangulation) (hT : T ∈ D) := large_of_aboveCutoff hb hT.2
  have hDa : MeasurableSet D := (rootFiltration hA).le _ _ hD
  have hμ := ae_restrict_mem (μ := boltzmann p) hDa
  obtain ⟨C, hC, hCd⟩ := drift_secondMoment_bounds partitionFunction
  have hi : IntegrableOn (rootIncrement A i) D (boltzmann p) :=
    Measure.integrableOn_of_bounded (measure_ne_top _ _)
      (measurable_rootIncrement hA).aestronglyMeasurable
      (hμ.mono fun T hT => by simpa only [Real.norm_eq_abs] using
        abs_rootIncrement_le_one hA (hd T hT))
  have hd' : IntegrableOn (rootDrift A i) D (boltzmann p) := by
    refine Measure.integrableOn_of_bounded (measure_ne_top _ _)
      (measurable_rootDrift hA).aestronglyMeasurable (M := C) (hμ.mono fun T hT => ?_)
    have hm := hd T hT
    have hh := (root_height_counts (A := A) (T := T) (i := i) hA
      (List.length_pos_iff.mp (by omega))).1
    have h := (hCd _ _ hm (by omega : highCount (A.cycle T [] i) ≤ (A.cycle T [] i).length)).1
    exact h.trans (div_le_self hC.le (by
      exact_mod_cast (show 1 ≤ (A.cycle T [] i).length by omega)))
  rw [centeredHeightStep, setIntegral_indicator ((rootFiltration hA).le _ _
    (measurableSet_aboveCutoff hA)), integral_sub hi hd',
    (setIntegral_root_moments hA p i hD hd hp).1, sub_self]

/-- The interpolated-height increments stopped above the cutoff have a centered martingale
under the filtration of successive root cycles. -/
theorem martingale_centeredHeight (hA : A.IsLayers) (p : ℕ) (hp : 1 ≤ p) (hb : 2 ≤ b) :
    Martingale (centeredHeight A b) (rootFiltration hA) (boltzmann p) := by
  let := boltzmannProbability p hp
  obtain ⟨C, hC, hCd⟩ := drift_secondMoment_bounds partitionFunction
  have hint (i : ℕ) : Integrable (centeredHeightStep A b i) (boltzmann p) := by
    have hm : Measurable (centeredHeightStep A b i) :=
      (measurable_centeredHeightStep hA).mono ((rootFiltration hA).le _) le_rfl
    apply Integrable.of_bound hm.aestronglyMeasurable (1 + C)
    apply ae_of_all
    intro T
    by_cases hT : T ∈ aboveCutoff A b i
    · have hm := large_of_aboveCutoff hb hT
      have hh := (root_height_counts (A := A) (T := T) (i := i) hA
        (List.length_pos_iff.mp (by omega))).1
      have hd := (hCd _ _ hm (by omega : highCount (A.cycle T [] i) ≤
        (A.cycle T [] i).length)).1
      rw [centeredHeightStep, indicator_of_mem hT, Real.norm_eq_abs]
      exact (abs_sub _ _).trans (add_le_add (abs_rootIncrement_le_one hA hm)
        (hd.trans (div_le_self hC.le (by exact_mod_cast (show 1 ≤ (A.cycle T [] i).length
          by omega)))))
    · rw [centeredHeightStep, indicator_of_notMem hT, norm_zero]
      positivity
  have hI (n : ℕ) : Integrable (centeredHeight A b n) (boltzmann p) :=
    integrable_finsetSum _ fun i _ => hint i
  have hadp : StronglyAdapted (rootFiltration hA) (centeredHeight A b) := by
    intro n
    have hm : Measurable[rootFiltration hA n] (centeredHeight A b n) := by
      apply Finset.measurable_fun_sum
      intro i hi
      exact (measurable_centeredHeightStep hA).mono ((rootFiltration hA).mono
        (Finset.mem_range.mp hi)) le_rfl
    exact hm.stronglyMeasurable
  apply martingale_of_setIntegral_eq_succ hadp hI
  intro n B hB
  have he : centeredHeight A b (n + 1) =
        fun T => centeredHeight A b n T + centeredHeightStep A b n T := by
    funext T
    simp only [centeredHeight, Finset.sum_range_succ]
  rw [he, integral_add (hI n).integrableOn (hint n).integrableOn,
      setIntegral_centeredHeightStep_eq_zero hA p hp hb hB, add_zero]

end Lemma13Geometry
end PlanarMapsGrowthFragmentations
