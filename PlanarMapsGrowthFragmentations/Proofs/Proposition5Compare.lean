/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition5Bound

/-!
# Comparison of the Boltzmann mean with the peeling potential
-/

@[expose] public section

open MeasureTheory Set Function Filter Topology
open scoped Classical ENNReal BigOperators

namespace PlanarMapsGrowthFragmentations
namespace Proposition5Compare

open Proposition5OneStep Proposition5Root Proposition5Bound Proposition5Potential

/-- The branching operator on extended nonnegative functions. -/
noncomputable def enStep (F : ℕ → ℝ≥0∞) (m : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (bNew m) * F (m + 1) +
    ∑ k ∈ Finset.range m, ENNReal.ofReal (bSplit m k) * (F (k + 1) + F (m - k))

private lemma enStep_mono {F G : ℕ → ℝ≥0∞} (h : ∀ q, 1 ≤ q → F q ≤ G q)
    {m : ℕ} (hm : 1 ≤ m) : enStep F m ≤ enStep G m := by
  unfold enStep
  apply add_le_add
  · gcongr
    exact h _ (by omega)
  · apply Finset.sum_le_sum
    intro k hk
    gcongr
    · exact h _ (by omega)
    · exact h _ (by have := Finset.mem_range.mp hk; omega)

private lemma enStep_add (F G : ℕ → ℝ≥0∞) (m : ℕ) :
    enStep (fun q => F q + G q) m = enStep F m + enStep G m := by
  unfold enStep
  simp_rw [mul_add, Finset.sum_add_distrib]
  ac_rfl

private lemma enStep_const_mul (C : ℝ≥0∞) (F : ℕ → ℝ≥0∞) (m : ℕ) :
    enStep (fun q => C * F q) m = C * enStep F m := by
  unfold enStep
  simp_rw [mul_add, Finset.mul_sum]
  simp_rw [mul_add]
  ac_rfl

private lemma ofReal_branchingStep (F : ℕ → ℝ) (hF : ∀ q, 1 ≤ q → 0 ≤ F q)
    {m : ℕ} (hm : 1 ≤ m) :
    enStep (fun q => ENNReal.ofReal (F q)) m =
      ENNReal.ofReal (Proposition5Potential.branchingStep bNew bSplit F m) := by
  have hnew := K1Weights.bNew_pos partitionFunction hm
  have hnew' := mul_nonneg hnew.le (hF (m + 1) (by omega))
  have hterms (k : ℕ) (hk : k ∈ Finset.range m) :
      0 ≤ bSplit m k * (F (k + 1) + F (m - k)) := by
    have hk' := Finset.mem_range.mp hk
    have hkpos : 1 ≤ m - k := by omega
    exact mul_nonneg (K1Weights.bSplit_nonneg partitionFunction (by omega) hk')
      (add_nonneg (hF _ (by omega)) (hF _ hkpos))
  unfold enStep Proposition5Potential.branchingStep
  rw [ENNReal.ofReal_add hnew' (Finset.sum_nonneg hterms), ENNReal.ofReal_mul hnew.le,
    ENNReal.ofReal_sum_of_nonneg hterms]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [ENNReal.ofReal_mul (K1Weights.bSplit_nonneg partitionFunction (by omega)
    (Finset.mem_range.mp hk)), ENNReal.ofReal_add (hF _ (by omega))
    (hF _ (by have := Finset.mem_range.mp hk; omega))]

private lemma enStep_congr {F G : ℕ → ℝ≥0∞} (h : ∀ q, 1 ≤ q → F q = G q)
    {m : ℕ} (hm : 1 ≤ m) : enStep F m = enStep G m := by
  unfold enStep
  rw [h (m + 1) (by omega)]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [h (k + 1) (by omega), h (m - k) (by have := Finset.mem_range.mp hk; omega)]

private lemma iter_nonneg (F : ℕ → ℝ) (hF : ∀ q, 1 ≤ q → 0 ≤ F q) (j : ℕ)
    {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ (Proposition5Potential.branchingStep bNew bSplit)^[j] F m := by
  induction j generalizing m with
  | zero => exact hF m hm
  | succ j ih =>
      rw [iterate_succ_apply']
      exact Proposition5Potential.branchingStep_nonneg
        (fun r hr => (K1Weights.bNew_pos partitionFunction hr).le)
        (fun r k hk => K1Weights.bSplit_nonneg partitionFunction (by omega) hk)
        (fun q hq => ih hq) hm

private lemma ofReal_iterates (F : ℕ → ℝ) (hF : ∀ q, 1 ≤ q → 0 ≤ F q) (j : ℕ)
    {m : ℕ} (hm : 1 ≤ m) :
    enStep^[j] (fun q => ENNReal.ofReal (F q)) m =
      ENNReal.ofReal ((Proposition5Potential.branchingStep bNew bSplit)^[j] F m) := by
  have hFi (j : ℕ) : ∀ q, 1 ≤ q →
      0 ≤ (Proposition5Potential.branchingStep bNew bSplit)^[j] F q := by
    intro q hq
    induction j generalizing q with
    | zero => exact hF q hq
    | succ j ih =>
        rw [iterate_succ_apply']
        exact Proposition5Potential.branchingStep_nonneg
          (fun n hn => (K1Weights.bNew_pos partitionFunction hn).le)
          (fun n k hk => K1Weights.bSplit_nonneg partitionFunction (by omega) hk)
          ih hq
  induction j generalizing m with
  | zero => rfl
  | succ j ih =>
      rw [iterate_succ_apply']
      calc
        enStep (enStep^[j] (fun q => ENNReal.ofReal (F q))) m =
            enStep (fun q => ENNReal.ofReal
              ((Proposition5Potential.branchingStep bNew bSplit)^[j] F q)) m :=
          enStep_congr (fun q hq => ih hq) hm
        _ = ENNReal.ofReal (Proposition5Potential.branchingStep bNew bSplit
            ((Proposition5Potential.branchingStep bNew bSplit)^[j] F) m) :=
          ofReal_branchingStep _ (hFi j) hm
        _ = _ := by rw [iterate_succ_apply']

noncomputable def realPartial (n m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, (Proposition5Potential.branchingStep bNew bSplit)^[j] bNew m

private lemma realPartial_step (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    bNew m + Proposition5Potential.branchingStep bNew bSplit (realPartial n) m =
      realPartial (n + 1) m := by
  induction n generalizing m with
  | zero => simp [realPartial, Proposition5Potential.branchingStep]
  | succ n ih =>
      rw [show realPartial (n + 1) = realPartial n +
        (Proposition5Potential.branchingStep bNew bSplit)^[n] bNew by
          unfold realPartial
          funext q
          rw [Finset.sum_range_succ]
          rfl]
      rw [Proposition5Potential.branchingStep_add, ← add_assoc, ih hm]
      dsimp [realPartial]
      rw [show n + 2 = (n + 1) + 1 by omega, Finset.sum_range_succ]
      rw [← congrFun (Function.iterate_succ_apply'
        (f := Proposition5Potential.branchingStep bNew bSplit) n bNew) m]
      rw [Finset.sum_range_succ]
      rw [Finset.sum_range_succ]

private lemma partial_step (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ENNReal.ofReal (bNew m) + enStep (fun q => ENNReal.ofReal (realPartial n q)) m =
      ENNReal.ofReal (realPartial (n + 1) m) := by
  have hnonneg (q : ℕ) (hq : 1 ≤ q) : 0 ≤ realPartial n q := by
    apply Finset.sum_nonneg
    intro j hj
    exact iter_nonneg bNew (fun r hr => (K1Weights.bNew_pos partitionFunction hr).le) j hq
  rw [ofReal_branchingStep _ hnonneg hm, ← ENNReal.ofReal_add
    (K1Weights.bNew_pos partitionFunction hm).le, realPartial_step n hm]
  · exact Proposition5Potential.branchingStep_nonneg
      (fun r hr => (K1Weights.bNew_pos partitionFunction hr).le)
      (fun r k hk => K1Weights.bSplit_nonneg partitionFunction (by omega) hk) hnonneg hm

private lemma partial_nonneg (n : ℕ) {m : ℕ} (hm : 1 ≤ m) : 0 ≤ realPartial n m := by
  apply Finset.sum_nonneg
  intro j hj
  exact iter_nonneg bNew (fun r hr => (K1Weights.bNew_pos partitionFunction hr).le) j hm

noncomputable def meanTop (m : ℕ) : ℝ≥0∞ :=
  ∫⁻ U, (canonicalInner m U : ℝ≥0∞) ∂boltzmann m

noncomputable def meanTrunc (N m : ℕ) : ℝ≥0∞ :=
  ∫⁻ U, (truncatedInner m N U : ℝ≥0∞) ∂boltzmann m

private lemma meanTop_recurrence {m : ℕ} (hm : 1 ≤ m) :
    meanTop m = ENNReal.ofReal (bNew m) + enStep meanTop m := by
  unfold meanTop enStep
  rw [integral_uncut_recurrence m hm, mul_add, mul_one, ← add_assoc]

private lemma partial_le_meanTop (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ENNReal.ofReal (realPartial n m) ≤ meanTop m := by
  induction n generalizing m with
  | zero => simp [realPartial]
  | succ n ih =>
      rw [← partial_step n hm]
      exact (add_le_add (le_refl (ENNReal.ofReal (bNew m)))
        (enStep_mono (fun q hq => ih hq) hm)).trans_eq
        (meanTop_recurrence (m := m) hm).symm

private theorem ofReal_volume_le_meanTop {m : ℕ} (hm : 1 ≤ m) :
    ENNReal.ofReal (volumeWeight m) ≤ meanTop m := by
  have hs := (hasSum_volumeWeight partitionFunction hm).tendsto_sum_nat
  have ht := ENNReal.tendsto_ofReal hs
  exact le_of_tendsto ht (Filter.Eventually.of_forall fun n => partial_le_meanTop n hm)

private lemma meanTrunc_bound (N : ℕ) {m : ℕ} (hm : 1 ≤ m) : meanTrunc N m ≤ N := by
  let := boltzmannProbability m hm
  calc
    meanTrunc N m ≤ ∫⁻ _ : Triangulation, (N : ℝ≥0∞) ∂boltzmann m := by
      apply lintegral_mono
      intro U
      change ((min (canonicalInner m U) N : ℕ) : ℝ≥0∞) ≤ (N : ℝ≥0∞)
      exact_mod_cast min_le_right (canonicalInner m U) N
    _ = N := by simp

noncomputable def residual (N n m : ℕ) : ℝ := realPartial n m + (6 * N : ℝ) *
  (Proposition5Potential.branchingStep bNew bSplit)^[n] volumeWeight m

private lemma residual_nonneg (N n : ℕ) {m : ℕ} (hm : 1 ≤ m) : 0 ≤ residual N n m := by
  unfold residual
  apply add_nonneg (partial_nonneg n hm)
  apply mul_nonneg (by positivity)
  exact iter_nonneg volumeWeight (fun q hq => (K1Weights.volumeWeight_pos hq).le) n hm

private lemma residual_step (N n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ENNReal.ofReal (bNew m) + enStep (fun q => ENNReal.ofReal (residual N n q)) m =
      ENNReal.ofReal (residual N (n + 1) m) := by
  rw [ofReal_branchingStep _ (fun q hq => residual_nonneg N n hq) hm]
  rw [← ENNReal.ofReal_add (K1Weights.bNew_pos partitionFunction hm).le
    (Proposition5Potential.branchingStep_nonneg
      (fun r hr => (K1Weights.bNew_pos partitionFunction hr).le)
      (fun r k hk => K1Weights.bSplit_nonneg partitionFunction (by omega) hk)
      (fun q hq => residual_nonneg N n hq) hm)]
  congr 1
  unfold residual
  rw [show (fun q => realPartial n q + (6 * N : ℝ) *
      (Proposition5Potential.branchingStep bNew bSplit)^[n] volumeWeight q) =
      realPartial n + fun q => (6 * N : ℝ) *
        (Proposition5Potential.branchingStep bNew bSplit)^[n] volumeWeight q by rfl,
    Proposition5Potential.branchingStep_add,
    Proposition5Potential.branchingStep_const_mul, ← add_assoc, realPartial_step n hm,
    iterate_succ_apply']

private lemma truncated_induction (N n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    meanTrunc N m ≤ ENNReal.ofReal (residual N n m) := by
  induction n generalizing m with
  | zero =>
      have hN := meanTrunc_bound N hm
      have hv := (K1Weights.volumeWeight_comparison (p := m) hm).1
      have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
      apply hN.trans
      rw [← ENNReal.ofReal_natCast]
      apply ENNReal.ofReal_le_ofReal
      simp only [residual, realPartial, Finset.range_zero, Finset.sum_empty, iterate_zero_apply,
        zero_add]
      have hg : 1 / 6 ≤ volumeWeight m := by nlinarith
      have hmul : (N : ℝ) * (1 / 6) ≤ (N : ℝ) * volumeWeight m :=
        mul_le_mul_of_nonneg_left hg (by positivity)
      nlinarith
  | succ n ih =>
      have hmono : meanTrunc N m ≤ ENNReal.ofReal (bNew m) + enStep (meanTrunc N) m := by
        calc
          meanTrunc N m ≤ ENNReal.ofReal (bNew m) * (1 + meanTrunc N (m + 1)) +
              ∑ j ∈ Finset.range m, ENNReal.ofReal (bSplit m j) *
                (meanTrunc N (j + 1) + meanTrunc N (m - j)) :=
            integral_truncated_recurrence_le m N hm
          _ = _ := by
            unfold enStep
            rw [mul_add, mul_one, add_assoc]
      calc
        meanTrunc N m ≤ ENNReal.ofReal (bNew m) + enStep (meanTrunc N) m := hmono
        _ ≤ ENNReal.ofReal (bNew m) + enStep (fun q => ENNReal.ofReal (residual N n q)) m := by
          gcongr
          unfold enStep
          gcongr with k hk
          · exact ih (by omega)
          · exact ih (by omega)
          · exact ih (by have := Finset.mem_range.mp hk; omega)
        _ = ENNReal.ofReal (residual N (n + 1) m) := residual_step N n hm

theorem meanTrunc_le_ofReal_volume (N : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    meanTrunc N m ≤ ENNReal.ofReal (volumeWeight m) := by
  have hp := (hasSum_volumeWeight partitionFunction hm).tendsto_sum_nat
  have hr := volume_residual_tendsto_zero partitionFunction hm
  have ht : Tendsto (fun n => residual N n m) atTop (𝓝 (volumeWeight m)) := by
    unfold residual
    simpa only [realPartial, mul_zero, add_zero] using
      hp.add ((tendsto_const_nhds (x := (6 * N : ℝ))).mul hr)
  exact ge_of_tendsto (ENNReal.tendsto_ofReal ht)
    (Filter.Eventually.of_forall fun n => truncated_induction N n hm)

lemma meanTop_eq_iSup {m : ℕ} : meanTop m = ⨆ N, meanTrunc N m := by
  calc
    meanTop m = ∫⁻ U, ⨆ N, (truncatedInner m N U : ℝ≥0∞) ∂boltzmann m := by
      apply lintegral_congr
      intro U
      exact (Proposition5Root.iSup_min_cast (canonicalInner m U)).symm
    _ = _ := lintegral_iSup (fun N => measurable_from_nat.comp (measurable_truncatedInner m N))
      (by
        intro N M h U
        change ((min (canonicalInner m U) N : ℕ) : ℝ≥0∞) ≤
          ((min (canonicalInner m U) M : ℕ) : ℝ≥0∞)
        exact_mod_cast min_le_min_left (canonicalInner m U) h)

/-- The mean inner volume is the volume weight. -/
theorem meanTop_eq_volume {m : ℕ} (hm : 1 ≤ m) :
    meanTop m = ENNReal.ofReal (volumeWeight m) := by
  apply le_antisymm
  · rw [meanTop_eq_iSup]
    exact iSup_le fun N => meanTrunc_le_ofReal_volume N hm
  · exact ofReal_volume_le_meanTop hm

end Proposition5Compare
end PlanarMapsGrowthFragmentations
