/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma13Martingale
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Expected number of layers before the perimeter cutoff
-/

@[expose] public section

open MeasureTheory Set
open scoped Classical ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma13Geometry

open PeelingD2

/-- The first entrance index capped at the deterministic horizon. -/
noncomputable def cutIndex (A : PeelingAlgorithm) (b : ℝ) (N : ℕ) (T : Triangulation) : ℕ :=
  if h : ∃ k, ((A.cycle T [] k).length : ℝ) ≤ b then min N (Nat.find h) else N

/-- All indices strictly before the capped entrance, and only those, are active within
the deterministic horizon. -/
theorem mem_aboveCutoff_iff_le_cutIndex {A : PeelingAlgorithm} {b : ℝ}
    {N i : ℕ} {T : Triangulation} (hi : i < N) :
    T ∈ aboveCutoff A b i ↔ i < cutIndex A b N T := by
  unfold cutIndex
  split
  · rename_i h
    rw [lt_min_iff]
    refine ⟨fun hactive => ⟨hi, ?_⟩, fun hlt k hk => ?_⟩
    · by_contra! hle
      exact ((hactive _ hle).not_ge (Nat.find_spec h))
    · exact lt_of_not_ge (Nat.find_min h (hk.trans_lt hlt.2))
  · rename_i h
    exact ⟨fun _ => hi, fun _ k _ => lt_of_not_ge fun hk => h ⟨k, hk⟩⟩

/-- The capped entrance never exceeds its deterministic horizon. -/
theorem cutIndex_le (A : PeelingAlgorithm) (b : ℝ) (N : ℕ) (T : Triangulation) :
    cutIndex A b N T ≤ N := by unfold cutIndex; split <;> omega

/-- The guarded drift accumulated up to the deterministic horizon. -/
noncomputable def accumulatedRootDrift (A : PeelingAlgorithm) (b : ℝ) (N : ℕ)
    (T : Triangulation) : ℝ :=
  ∑ i ∈ Finset.range N, (aboveCutoff A b i).indicator (rootDrift A i) T

/-- The stopped height interpolant decomposes into the centered martingale and the drift
sum, relative to the starting interpolant. -/
theorem stopped_meanHeight_eq (A : PeelingAlgorithm) (b : ℝ) (N : ℕ) (T : Triangulation) :
    meanHeight (A.cycle T [] (cutIndex A b N T)) =
      meanHeight (A.cycle T [] 0) + centeredHeight A b N T + accumulatedRootDrift A b N T := by
  unfold centeredHeight accumulatedRootDrift
  rw [add_assoc, ← Finset.sum_add_distrib]
  have htel := Finset.sum_range_sub (fun k => meanHeight (A.cycle T [] k))
    (cutIndex A b N T)
  have he : (Finset.range N).filter (fun i => T ∈ aboveCutoff A b i) =
      Finset.range (cutIndex A b N T) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => (mem_aboveCutoff_iff_le_cutIndex h.1).mp h.2, fun h =>
      ⟨h.trans_le (cutIndex_le A b N T),
        (mem_aboveCutoff_iff_le_cutIndex (h.trans_le (cutIndex_le A b N T))).mpr h⟩⟩
  have H (i : ℕ) :
      centeredHeightStep A b i T + (aboveCutoff A b i).indicator (rootDrift A i) T =
        if T ∈ aboveCutoff A b i then rootIncrement A i T else 0 := by
    by_cases h : T ∈ aboveCutoff A b i <;> simp [centeredHeightStep, h]
  simp_rw [H]
  rw [← Finset.sum_filter, he]
  simp only [rootIncrement]
  rw [htel]
  ring

/-- The cycle at the capped entrance is still live if the active cutoff is at least two. -/
theorem stopped_cycle_ne_nil {A : PeelingAlgorithm} (hA : A.IsLayers) {b : ℝ} (hb : 2 ≤ b)
    (N : ℕ) (T : Triangulation) : A.cycle T [] (cutIndex A b N T) ≠ [] := by
  cases h : cutIndex A b N T with
  | zero =>
    change T.boundary ≠ []
    exact List.length_pos_iff.mp (by rw [length_boundary]; exact T.perimeter_pos)
  | succ i =>
    have hle := cutIndex_le A b N T
    rw [h] at hle
    have hi : i < N := by omega
    have hactive := (mem_aboveCutoff_iff_le_cutIndex (A := A) (b := b) (T := T) hi).mpr
      (by rw [h]; omega)
    have h := root_height_increment hA (large_of_aboveCutoff hb hactive)
    exact h.choose_spec.choose_spec.2.2.2.1

/-- The terminal minimum is bounded by the terminal mean. Its integer part is recovered
from the same mean. -/
theorem stopped_minHeight_eq_floor {A : PeelingAlgorithm} (hA : A.IsLayers)
    {b : ℝ} (hb : 2 ≤ b) (N : ℕ) (T : Triangulation) :
    (A.minHeight T (cutIndex A b N T)).toNat =
      ⌊meanHeight (A.cycle T [] (cutIndex A b N T))⌋₊ := by
  obtain ⟨hl, hh⟩ := root_height_gap hA (stopped_cycle_ne_nil hA hb N T)
  exact le_antisymm (Nat.le_floor hl) (Nat.le_of_lt_succ ((Nat.floor_lt
    (le_trans (Nat.cast_nonneg _) hl)).mpr (by push_cast; exact hh)))

/-- The expected stopped number of layers is at most `1 + C N / b`. -/
theorem integrable_stopped_minHeight_and_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : PeelingAlgorithm}, A.IsLayers → ∀ {p : ℕ}, 1 ≤ p →
      ∀ {b : ℝ}, 2 ≤ b → ∀ N : ℕ,
        Integrable (fun T => ((A.minHeight T (cutIndex A b N T)).toNat : ℝ)) (boltzmann p) ∧
        (∫ T, ((A.minHeight T (cutIndex A b N T)).toNat : ℝ) ∂boltzmann p) ≤ 1 + C * N / b := by
  obtain ⟨C, hC, hCd⟩ := drift_secondMoment_bounds partitionFunction
  refine ⟨C, hC, ?_⟩
  intro A hA p hp b hb N
  let := boltzmannProbability p hp
  let μ := boltzmann p
  let M := centeredHeight A b N
  let X := fun T => meanHeight (A.cycle T [] (cutIndex A b N T))
  let H := fun T => ((A.minHeight T (cutIndex A b N T)).toNat : ℝ)
  let D := accumulatedRootDrift A b N
  let Y := fun T => meanHeight (A.cycle T [] 0)
  have hM := martingale_centeredHeight hA p hp hb
  have hM0 : (∫ T, M T ∂μ) = 0 := by
    have h := integral_congr_ae (hM.condExp_ae_eq (Nat.zero_le N))
    rw [integral_condExp ((rootFiltration hA).le 0)] at h
    simpa [M, centeredHeight] using h
  have hY (T : Triangulation) : 0 ≤ Y T ∧ Y T ≤ 1 := by
    have hne : A.cycle T [] 0 ≠ [] := by
      change T.boundary ≠ []
      exact List.length_pos_iff.mp (by rw [length_boundary]; exact T.perimeter_pos)
    have h := root_height_gap hA hne
    have hh := root_minHeight_zero A T
    rw [hh] at h
    simpa [Y] using And.intro h.1 h.2.le
  have hb' : (0 : ℝ) < b := by linarith
  have hD (T : Triangulation) : |D T| ≤ C * N / b := by
    unfold D accumulatedRootDrift
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have hh : C * (N : ℝ) / b = ∑ _i ∈ Finset.range N, C / b := by
      simp [nsmul_eq_mul]
      ring
    rw [hh]
    apply Finset.sum_le_sum
    intro i _
    by_cases hT : T ∈ aboveCutoff A b i
    · have hbig := large_of_aboveCutoff hb hT
      have hh := (root_height_counts (A := A) (T := T) (i := i) hA
        (List.length_pos_iff.mp (by omega))).1
      rw [indicator_of_mem hT]
      have hcount : highCount (A.cycle T [] i) ≤ (A.cycle T [] i).length := by omega
      exact (hCd _ _ hbig hcount).1.trans
        (div_le_div_of_nonneg_left hC.le hb' (hT i le_rfl).le)
    · rw [indicator_of_notMem hT, abs_zero]
      positivity
  have hYm : Measurable Y := (measurable_rootState hA 0).snd.snd
  have hYi : Integrable Y μ := Integrable.of_bound hYm.aestronglyMeasurable 1
    (ae_of_all _ fun T => by rw [Real.norm_eq_abs, abs_of_nonneg (hY T).1]; exact (hY T).2)
  have hDm : Measurable D := Finset.measurable_fun_sum _ fun i _ =>
    (measurable_rootDrift hA).indicator
      ((rootFiltration hA).le i _ (measurableSet_aboveCutoff hA))
  have hDi : Integrable D μ := Integrable.of_bound hDm.aestronglyMeasurable _
    (ae_of_all _ fun T => by rw [Real.norm_eq_abs]; exact hD T)
  have he : X = fun T => Y T + M T + D T := funext (stopped_meanHeight_eq A b N)
  have hXi : Integrable X μ := he.symm ▸ ((hYi.add (hM.integrable N)).add hDi)
  have hH (T : Triangulation) : H T ≤ X T :=
    (root_height_gap hA (stopped_cycle_ne_nil hA hb N T)).1
  have hH₀ (T : Triangulation) : 0 ≤ H T := by dsimp [H]; positivity
  have hHm : Measurable H := by
    rw [show H = fun T => (⌊X T⌋₊ : ℝ) from funext fun T => by
      dsimp only [H, X]
      rw [stopped_minHeight_eq_floor hA hb N T]]
    have hXm : Measurable X := he.symm ▸ ((hYm.add
      (((hM.stronglyMeasurable N).mono ((rootFiltration hA).le N)).measurable)).add hDm)
    exact (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
      (Nat.measurable_floor.comp hXm)
  have hHi : Integrable H μ :=
    hXi.mono' hHm.aestronglyMeasurable (ae_of_all _ fun T => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hH₀ T)]; exact hH T)
  refine ⟨hHi, ?_⟩
  calc
    _ ≤ ∫ T, X T ∂μ := integral_mono hHi hXi hH
    _ = (∫ T, Y T ∂μ) + (∫ T, D T ∂μ) := by
      rw [he, integral_add (f := fun T => Y T + M T) (g := D)
        (hYi.add (hM.integrable N)) hDi, integral_add (f := Y) (g := M) hYi
        (hM.integrable N), hM0, add_zero]
    _ ≤ 1 + C * N / b := by
      apply add_le_add
      · simpa using integral_mono hYi (integrable_const 1) (fun T => (hY T).2)
      · simpa using integral_mono hDi (integrable_const (C * (N : ℝ) / b)) (fun T =>
          (le_abs_self (D T)).trans (hD T))

/-- The expected stopped number of layers is at most `1 + C N / b`. -/
theorem integral_stopped_minHeight_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : PeelingAlgorithm}, A.IsLayers → ∀ {p : ℕ}, 1 ≤ p →
      ∀ {b : ℝ}, 2 ≤ b → ∀ N : ℕ,
        (∫ T, ((A.minHeight T (cutIndex A b N T)).toNat : ℝ) ∂boltzmann p) ≤ 1 + C * N / b := by
  obtain ⟨C, hC, h⟩ := integrable_stopped_minHeight_and_bound
  refine ⟨C, hC, ?_⟩
  intro A hA p hp b hb N
  exact (h hA hp hb N).2

end Lemma13Geometry
end PlanarMapsGrowthFragmentations
