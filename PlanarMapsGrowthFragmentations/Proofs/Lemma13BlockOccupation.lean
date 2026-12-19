/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma13RootBlocks
public import PlanarMapsGrowthFragmentations.Proofs.Lemma13Oscillation

/-!
# Summing progress across the stopped perimeter blocks
-/

@[expose] public section

open MeasureTheory Set Finset
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace Lemma13Geometry

open PeelingD2

/-- The stopped integer height as a real value for integration. -/
noncomputable def stoppedRootHeight (A : PeelingAlgorithm) (b : ℝ) (i : ℕ)
    (T : Triangulation) : ℝ :=
  (A.minHeight T (cutIndex A b i T)).toNat

/-- The earlier cap is the minimum of the two indices. -/
theorem cutIndex_eq_min {A : PeelingAlgorithm} {b : ℝ} {i j : ℕ} (hij : i ≤ j)
    (T : Triangulation) : cutIndex A b i T = min i (cutIndex A b j T) := by
  unfold cutIndex
  split
  · rw [← min_assoc, min_eq_left hij]
  · exact (min_eq_left hij).symm

private theorem stoppedRootHeight_mono {A : PeelingAlgorithm} (hA : A.IsLayers)
    {b : ℝ} (hb : 2 ≤ b) (T : Triangulation) : Monotone fun i => stoppedRootHeight A b i T := by
  intro i j hij
  have he := cutIndex_eq_min (A := A) (b := b) hij T
  have hi : cutIndex A b i T ≤ cutIndex A b j T := by rw [he]; exact min_le_right ..
  have h := root_minHeight_monotoneOn hA hb j T hi (Set.mem_Iic.mpr le_rfl) hi
  have hfin : A.minHeight T (cutIndex A b j T) ≠ ⊤ := by
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ (stopped_cycle_ne_nil hA hb j T)
    exact ne_top_of_le_ne_top (by simp) (Twigs.minOn_le hd)
  change ((A.minHeight T (cutIndex A b i T)).toNat : ℝ) ≤
    ((A.minHeight T (cutIndex A b j T)).toNat : ℝ)
  exact_mod_cast ENat.toNat_le_toNat h hfin

/-- The indicator of an active boundary visit that makes progress. -/
noncomputable def progressIndicator (A : PeelingAlgorithm) (b : ℝ) (K i : ℕ) :
    Triangulation → ℝ :=
  (activeBoundary A b i K ∩ boundaryProgress A i).indicator (fun _ => 1)

private theorem measurableSet_progress {A : PeelingAlgorithm} (hA : A.IsLayers)
    (b : ℝ) (K i : ℕ) : MeasurableSet (activeBoundary A b i K ∩ boundaryProgress A i) :=
  ((rootFiltration hA).le i _ (measurableSet_activeBoundary hA b i K)).inter
    (measurableSet_boundaryProgress hA i)

private theorem integral_progressIndicator {A : PeelingAlgorithm} (hA : A.IsLayers)
    (p : ℕ) (b : ℝ) (K i : ℕ) :
    (∫ T, progressIndicator A b K i T ∂boltzmann p) =
      (boltzmann p).real (activeBoundary A b i K ∩ boundaryProgress A i) := by
  unfold progressIndicator
  rw [integral_indicator (measurableSet_progress hA b K i)]
  simp [integral_const, Measure.real]

/-- A block contributes at most its length times its height rise, plus twice the maximum
perimeter displacement and the boundary-width correction. -/
theorem sum_progressIndicator_block_le {A : PeelingAlgorithm} (hA : A.IsLayers)
    {b : ℝ} (hb : 3 ≤ b) (K s l : ℕ) (T : Triangulation) :
    (∑ i ∈ Finset.Ico s (s + l), progressIndicator A b K i T) ≤
      l * (stoppedRootHeight A b (s + l) T - stoppedRootHeight A b s T) +
        2 * perimeterDisplacement A b s l T + (2 * K + 1 : ℝ) := by
  let a := cutIndex A b s T
  let z := cutIndex A b (s + l) T
  let H := fun i => stoppedRootHeight A b i T
  let O := perimeterDisplacement A b s l T
  have hle : s ≤ s + l := Nat.le_add_right ..
  have hcap : a = min s z := cutIndex_eq_min hle T
  have hmono := stoppedRootHeight_mono hA (by linarith : 2 ≤ b) T
  have hO : 0 ≤ O := perimeterDisplacement_nonneg A b s l T
  by_cases hH : H s = H (s + l)
  · have hfin (i : ℕ) : A.minHeight T (cutIndex A b i T) ≠ ⊤ := by
      obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _
        (stopped_cycle_ne_nil hA (by linarith : 2 ≤ b) i T)
      exact ne_top_of_le_ne_top (by simp) (Twigs.minOn_le hd)
    have hheight : A.minHeight T a = A.minHeight T z := by
      have hh : (A.minHeight T a).toNat = (A.minHeight T z).toNat := by
        change ((A.minHeight T a).toNat : ℝ) = ((A.minHeight T z).toNat : ℝ) at hH
        exact_mod_cast hH
      have ha' : A.minHeight T a ≠ ⊤ := hfin s
      have hz' : A.minHeight T z ≠ ⊤ := hfin (s + l)
      rw [← ENat.natCast_toNat ha', ← ENat.natCast_toNat hz']
      exact congrArg (fun n : ℕ => (n : ℕ∞)) hh
    let J := range (l + 1)
    have hJ : J.Nonempty := nonempty_range_add_one
    let P (j : ℕ) := stoppedPerimeter A b (s + j) T
    let lo := J.inf' hJ P
    let hi := J.sup' hJ P
    have hmem {i : ℕ} (h : i ∈ Finset.Ico a z) :
        i ∈ Finset.Ico s (s + l) ∧ T ∈ aboveCutoff A b i := by
      have hh := Finset.mem_Ico.mp h
      have hp := cutIndex_le A b (s + l) T
      have hi' : i < s + l := hh.2.trans_le hp
      refine ⟨Finset.mem_Ico.mpr ⟨?_, hi'⟩, (mem_aboveCutoff_iff_le_cutIndex hi').mpr hh.2⟩
      omega
    have hval {i : ℕ} (h : i ∈ Finset.Ico a z) :
        (i - s) ∈ J ∧ P (i - s) = (A.cycle T [] i).length := by
      have h' := hmem h
      have hh := Finset.mem_Ico.mp h'.1
      refine ⟨mem_range.mpr (by omega), ?_⟩
      simp only [P, Nat.add_sub_of_le hh.1, stoppedPerimeter, cutIndex_eq_of_aboveCutoff h'.2]
    have hlo (i : ℕ) (h : i ∈ Finset.Ico a z) : lo ≤ (A.cycle T [] i).length :=
      (inf'_le P (hval h).1).trans_eq (hval h).2
    have hhi (i : ℕ) (h : i ∈ Finset.Ico a z) : (A.cycle T [] i).length ≤ hi :=
      (hval h).2.symm.trans_le (le_sup' P (hval h).1)
    have hcount := count_root_boundary_progress hA hb (s + l) K T
      (by rw [hcap]; exact min_le_right ..) (le_refl z) hheight hlo hhi
    let Q := fun i => T ∈ activeBoundary A b i K ∩ boundaryProgress A i
    have hsets : (Finset.Ico s (s + l)).filter Q =
        (((Finset.Ico a z).filter fun i => T ∈ boundaryProgress A i).filter fun i =>
          highCount (A.cycle T [] i) < K ∨ lowCount (A.cycle T [] i) < K) := by
      ext i
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hi', hQ⟩
        have hI := Finset.mem_Ico.mp hi'
        have ht := (mem_aboveCutoff_iff_le_cutIndex hI.2).mp hQ.1.1
        have hm := large_of_aboveCutoff (by linarith : 2 ≤ b) hQ.1.1
        have hc := (root_height_counts hA (List.length_pos_iff.mp
          (by omega : 0 < (A.cycle T [] i).length))).1
        have hL : (A.cycle T [] i).length - highCount (A.cycle T [] i) =
            lowCount (A.cycle T [] i) := by omega
        have hG := hQ.1.2
        rw [← hL]
        have hleft : a ≤ i := by rw [hcap]; exact (min_le_left ..).trans hI.1
        exact ⟨⟨Finset.mem_Ico.mpr ⟨hleft, ht⟩, hQ.2⟩, hG⟩
      · rintro ⟨⟨hI, hP⟩, hg⟩
        have h := hmem hI
        have hm := large_of_aboveCutoff (by linarith : 2 ≤ b) h.2
        have hc := (root_height_counts hA (List.length_pos_iff.mp
          (by omega : 0 < (A.cycle T [] i).length))).1
        have hL : (A.cycle T [] i).length - highCount (A.cycle T [] i) =
            lowCount (A.cycle T [] i) := by omega
        refine ⟨h.1, ⟨h.2, ?_⟩, hP⟩
        change highCount (A.cycle T [] i) < K ∨
          (A.cycle T [] i).length - highCount (A.cycle T [] i) < K
        rwa [hL]
    have hs : (∑ i ∈ Finset.Ico s (s + l), progressIndicator A b K i T) =
        (((Finset.Ico s (s + l)).filter Q).card : ℝ) := by
      simp only [progressIndicator, indicator, ← Finset.sum_filter, Finset.sum_const, nsmul_one, Q]
    have hcount' : (∑ i ∈ Finset.Ico s (s + l), progressIndicator A b K i T) ≤
        ((hi - lo : ℕ) : ℝ) + (2 * K + 1 : ℝ) := by
      rw [hs, hsets]
      exact_mod_cast hcount
    have hlow : lo ≤ hi := by
      obtain ⟨k, hk, hk'⟩ := exists_mem_eq_sup' hJ P
      exact (inf'_le P hk).trans_eq hk'.symm
    rw [Nat.cast_sub hlow] at hcount'
    have hosc : (hi : ℝ) - lo ≤ 2 * O :=
      (perimeterOscillation_bounds A b s l T).2
    change _ ≤ l * (H (s + l) - H s) + 2 * O + _
    rw [hH, sub_self, mul_zero, zero_add]
    linarith only [hcount', hosc]
  · have he : H s + 1 ≤ H (s + l) := by
      have hh := lt_of_le_of_ne (hmono hle) hH
      change ((A.minHeight T a).toNat : ℝ) < ((A.minHeight T z).toNat : ℝ) at hh
      have hh' : (A.minHeight T a).toNat < (A.minHeight T z).toNat := by exact_mod_cast hh
      change ((A.minHeight T a).toNat : ℝ) + 1 ≤ ((A.minHeight T z).toNat : ℝ)
      exact_mod_cast Nat.succ_le_of_lt hh'
    have hsum : (∑ i ∈ Finset.Ico s (s + l), progressIndicator A b K i T) ≤ l := by
      calc
        _ ≤ ∑ _i ∈ Finset.Ico s (s + l), (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => by
            exact Set.indicator_le_self' (fun _ _ => zero_le_one) T
        _ = _ := by simp
    change _ ≤ l * (H (s + l) - H s) + 2 * O + _
    have hl := mul_le_mul_of_nonneg_left (show 1 ≤ H (s + l) - H s by linarith)
      (Nat.cast_nonneg (α := ℝ) l)
    linarith

private theorem measurable_boundaryVisits_real {A : PeelingAlgorithm} (hA : A.IsLayers)
    (b : ℝ) (N K : ℕ) : Measurable (fun T => (boundaryVisits A b N K T : ℝ)) := by
  have he : (fun T => (boundaryVisits A b N K T : ℝ)) =
      ENNReal.toReal ∘ fun T => (boundaryVisits A b N K T : ℝ≥0∞) := by
    funext T
    exact (ENNReal.toReal_natCast _).symm
  rw [he]
  exact ENNReal.measurable_toReal.comp (measurable_boundaryVisits hA b N K)

/-- The expected count is finite at a finite horizon. -/
theorem integrable_boundaryVisits {A : PeelingAlgorithm} (hA : A.IsLayers) {p : ℕ}
    (hp : 1 ≤ p) (b : ℝ) (N K : ℕ) :
    Integrable (fun T => (boundaryVisits A b N K T : ℝ)) (boltzmann p) := by
  let := boltzmannProbability p hp
  have hm := measurable_boundaryVisits_real hA b N K
  apply Integrable.of_bound hm.aestronglyMeasurable N
  exact ae_of_all _ fun T => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (Finset.card_filter_le (range (cutIndex A b N T)) _).trans
      ((Finset.card_range _).le.trans (cutIndex_le A b N T))

/-- The expected occupation before a horizon of whole blocks is bounded by the layer term,
the uniform perimeter displacement bound, and the boundary-width correction. -/
theorem integral_boundaryVisits_blocks_le :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ M : ℕ,
      ∀ {A : PeelingAlgorithm}, A.IsLayers → ∀ {p : ℕ}, 1 ≤ p →
        ∀ {b : ℝ}, 3 ≤ b → (M : ℝ) ≤ b → ∀ K l q : ℕ,
        ∀ U : ℝ,
        (∀ s : ℕ, Integrable (perimeterDisplacement A b s l) (boltzmann p) ∧
          (∫ T, perimeterDisplacement A b s l T ∂boltzmann p) ≤ U) →
        c * (∫ T, (boundaryVisits A b (q * l) K T : ℝ) ∂boltzmann p) ≤
          l * (1 + C * (q * l : ℕ) / b) + q * (2 * U + (2 * K + 1 : ℝ)) := by
  obtain ⟨c, hc, M, hcB⟩ := lintegral_boundaryVisits_le_progress
  obtain ⟨C, hC, hH⟩ := integrable_stopped_minHeight_and_bound
  refine ⟨c, C, hc, hC, M, ?_⟩
  intro A hA p hp b hb hM K l q U hU
  let := boltzmannProbability p hp
  let μ := boltzmann p
  let V T := (boundaryVisits A b (q * l) K T : ℝ)
  let F := fun i T => progressIndicator A b K i T
  let H := stoppedRootHeight A b
  let Q := fun j => perimeterDisplacement A b (j * l) l
  let D := fun T => ∑ j ∈ range q, Q j T
  have hVnon (T : Triangulation) : 0 ≤ V T := by dsimp [V]; positivity
  have hmV : Measurable V := measurable_boundaryVisits_real hA b (q * l) K
  have hI (i : ℕ) : Integrable (F i) μ :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_progress hA b K i)
  have hcount : c * (∫ T, V T ∂μ) ≤ ∫ T, ∑ i ∈ range (q * l), F i T ∂μ := by
    have hh := hcB hA hM p (q * l) K
    have hfin : (∑ i ∈ range (q * l), μ (activeBoundary A b i K ∩ boundaryProgress A i)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _
    have hr := ENNReal.toReal_mono hfin hh
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le,
      ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at hr
    rw [integral_finsetSum _ (fun i _ => hI i)]
    have hs : (∑ i ∈ range (q * l), ∫ T, F i T ∂μ) =
        ∑ i ∈ range (q * l), μ.real (activeBoundary A b i K ∩ boundaryProgress A i) :=
      sum_congr rfl fun i _ => integral_progressIndicator hA p b K i
    rw [hs]
    have he : (∫⁻ T, (boundaryVisits A b (q * l) K T : ℝ≥0∞) ∂μ).toReal =
        ∫ T, V T ∂μ := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hVnon) hmV.aestronglyMeasurable]
      simp only [V, ENNReal.ofReal_natCast]
    rwa [he] at hr
  have h0 (T : Triangulation) : H 0 T = 0 := by
    have he := Nat.eq_zero_of_le_zero (cutIndex_le A b 0 T)
    simp [H, stoppedRootHeight, he, root_minHeight_zero A T]
  have hpoint' (T : Triangulation) (n : ℕ) :
      ∑ i ∈ range (n * l), F i T ≤ l * H (n * l) T +
        2 * (∑ j ∈ range n, Q j T) + n * (2 * K + 1 : ℝ) := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      have he : (n + 1) * l = n * l + l := by simp [Nat.add_mul]
      rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, he,
        ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right (n * l) l)]
      have h := sum_progressIndicator_block_le hA hb K (n * l) l T
      change ∑ i ∈ Finset.Ico (n * l) (n * l + l), F i T ≤ _ at h
      change _ ≤ (l : ℝ) * (H (n * l + l) T - H (n * l) T) +
        2 * Q n T + (2 * K + 1 : ℝ) at h
      linarith
  have hpoint (T : Triangulation) :
      ∑ i ∈ range (q * l), F i T ≤ l * H (q * l) T + 2 * D T + q * (2 * K + 1 : ℝ) :=
    hpoint' T q
  have ⟨hHI, hHb⟩ := hH hA hp (by linarith : 2 ≤ b) (q * l)
  change Integrable (H (q * l)) μ at hHI
  change (∫ T, H (q * l) T ∂μ) ≤ _ at hHb
  have hDI : Integrable D μ := integrable_finsetSum _ fun j _ => (hU (j * l)).1
  have hD : (∫ T, D T ∂μ) ≤ q * U := by
    unfold D
    rw [integral_finsetSum _ (fun j _ => (hU (j * l)).1)]
    calc
      _ ≤ ∑ _j ∈ range q, U := sum_le_sum fun j _ => (hU (j * l)).2
      _ = _ := by simp [nsmul_eq_mul]
  have hJ : Integrable (fun T => (l : ℝ) * H (q * l) T + 2 * D T +
      q * (2 * K + 1 : ℝ)) μ := ((hHI.const_mul _).add (hDI.const_mul _)).add (integrable_const _)
  have hi := integral_mono (integrable_finsetSum _ (fun i _ => hI i)) hJ hpoint
  refine hcount.trans (hi.trans ?_)
  rw [integral_add (f := fun T => (l : ℝ) * H (q * l) T + 2 * D T)
    (g := fun _ => q * (2 * K + 1 : ℝ))
    ((hHI.const_mul (l : ℝ)).add (hDI.const_mul 2)) (integrable_const _),
    integral_add (f := fun T => (l : ℝ) * H (q * l) T) (g := fun T => 2 * D T)
      (hHI.const_mul (l : ℝ)) (hDI.const_mul 2), integral_const_mul,
    integral_const_mul, integral_const, probReal_univ, one_smul]
  have hH' := mul_le_mul_of_nonneg_left hHb (Nat.cast_nonneg (α := ℝ) l)
  linarith

end Lemma13Geometry
end PlanarMapsGrowthFragmentations
