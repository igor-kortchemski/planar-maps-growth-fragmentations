/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma13DiscreteError
public import PlanarMapsGrowthFragmentations.Proofs.Lemma13Occupation
public import PlanarMapsGrowthFragmentations.Proofs.Lemma13RootEvents

/-!
# Counting boundary successes along the stopped root twig
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace Lemma13Geometry

open PeelingD2 Twigs

/-- The minimum height is nondecreasing up to the capped entrance. -/
theorem root_minHeight_monotoneOn {A : PeelingAlgorithm} (hA : A.IsLayers)
    {b : ℝ} (hb : 2 ≤ b) (N : ℕ) (T : Triangulation) :
    MonotoneOn (A.minHeight T) (Iic (cutIndex A b N T)) := by
  apply monotoneOn_of_le_succ ordConnected_Iic
  intro i _ _ hi
  change i + 1 ≤ cutIndex A b N T at hi
  have hh : i < cutIndex A b N T := by omega
  have hN := hh.trans_le (cutIndex_le A b N T)
  have hactive := (mem_aboveCutoff_iff_le_cutIndex hN).mpr hh
  exact (root_height_increment hA
    (large_of_aboveCutoff hb hactive)).choose_spec.choose_spec.2.2.2.2.1

private theorem count_root_boundary_of_drop {A : PeelingAlgorithm} (hA : A.IsLayers)
    {b : ℝ} (hb : 3 ≤ b) (N K : ℕ) (T : Triangulation)
    {s t lo hi : ℕ} (hst : s ≤ t) (ht : t ≤ cutIndex A b N T)
    (hH : A.minHeight T s = A.minHeight T t)
    (hlo : ∀ i ∈ Finset.Ico s t, lo ≤ (A.cycle T [] i).length)
    (hhi : ∀ i ∈ Finset.Ico s t, (A.cycle T [] i).length ≤ hi) (P : ℕ → Prop)
    (hP : ∀ i ∈ Finset.Ico s t, 4 ≤ (A.cycle T [] i).length →
      A.minHeight T (i + 1) = A.minHeight T i → P i →
      lowCount (A.cycle T [] (i + 1)) < lowCount (A.cycle T [] i)) :
    (((Finset.Ico s t).filter P).filter fun i =>
        highCount (A.cycle T [] i) < K ∨ lowCount (A.cycle T [] i) < K).card ≤
      hi - lo + 2 * K + 1 := by
  have hmono := root_minHeight_monotoneOn hA (by linarith : 2 ≤ b) N T
  have hconst (i : ℕ) (hi : i ∈ Icc s t) : A.minHeight T i = A.minHeight T t := by
    exact le_antisymm (hmono (hi.2.trans ht) ht hi.2)
      (hH ▸ hmono (hst.trans ht) (hi.2.trans ht) hi.1)
  have hlarge (i : ℕ) (hi : i < t) : 4 ≤ (A.cycle T [] i).length := by
    have hh := hi.trans_le ht
    have ha := (mem_aboveCutoff_iff_le_cutIndex (hh.trans_le (cutIndex_le A b N T))).mpr hh
    have hl := hb.trans_lt (ha i le_rfl)
    exact_mod_cast (show 4 ≤ (A.cycle T [] i).length by
      by_contra! h
      have hh' : ((A.cycle T [] i).length : ℝ) ≤ 3 := by exact_mod_cast (show
        (A.cycle T [] i).length ≤ 3 by omega)
      linarith)
  have hsame (i : ℕ) (hi : i ∈ Ico s t) : A.minHeight T (i + 1) = A.minHeight T i :=
    (hconst (i + 1) ⟨hi.1.trans (Nat.le_succ i), Nat.succ_le_of_lt hi.2⟩).trans
      (hconst i ⟨hi.1, hi.2.le⟩).symm
  refine count_successes_boundary (P := fun i => (A.cycle T [] i).length)
    ?_ hlo hhi ?_ _ ?_
  · intro i hi
    have hm := hlarge i (Finset.mem_Ico.mp hi).2
    exact (root_height_counts hA (List.length_pos_iff.mp
      (by omega : 0 < (A.cycle T [] i).length))).1.symm
  · apply antitoneOn_of_succ_le ordConnected_Icc
    intro i _ hi hn
    have hn' : i + 1 ≤ t := hn.2
    have hm := hlarge i (by omega)
    have h := (root_height_increment hA
      (show 3 ≤ (A.cycle T [] i).length by omega)).choose_spec.choose_spec
    exact h.2.2.2.2.2.2.1 (hsame i ⟨hi.1, by omega⟩)
  · intro i hi
    obtain ⟨hi, he⟩ := Finset.mem_filter.mp hi
    have hh := Finset.mem_Ico.mp hi
    exact ⟨hi, hP i hi (hlarge i hh.2) (hsame i hh) he⟩

/-- In a block with constant minimum height the one-low splits at boundary indices are
bounded by the perimeter oscillation plus twice the boundary width and one. -/
theorem count_root_boundary_successes {A : PeelingAlgorithm} (hA : A.IsLayers)
    {b : ℝ} (hb : 3 ≤ b) (N K : ℕ) (T : Triangulation) [Finite T.Dart]
    {s t lo hi : ℕ} (hst : s ≤ t) (ht : t ≤ cutIndex A b N T)
    (hH : A.minHeight T s = A.minHeight T t)
    (hlo : ∀ i ∈ Finset.Ico s t, lo ≤ (A.cycle T [] i).length)
    (hhi : ∀ i ∈ Finset.Ico s t, (A.cycle T [] i).length ≤ hi) :
    (((Finset.Ico s t).filter fun i => rootEvent A i T =
      .split ((A.cycle T [] i).length - 2)).filter fun i =>
        highCount (A.cycle T [] i) < K ∨ lowCount (A.cycle T [] i) < K).card ≤
      hi - lo + 2 * K + 1 := by
  apply count_root_boundary_of_drop hA hb N K T hst ht hH hlo hhi
  intro i _ hm hEq he
  have hh := lowCount_succ_of_rootEvent hA hm he hEq
  omega

/-- A boundary visit recorded before the next peel and before the cutoff. -/
def activeBoundary (A : PeelingAlgorithm) (b : ℝ) (i K : ℕ) : Set Triangulation :=
  aboveCutoff A b i ∩ {T | highCount (A.cycle T [] i) < K ∨
    (A.cycle T [] i).length - highCount (A.cycle T [] i) < K}

/-- The boundary visit is known from the root filtration before the step. -/
theorem measurableSet_activeBoundary {A : PeelingAlgorithm} (hA : A.IsLayers)
    (b : ℝ) (i K : ℕ) : MeasurableSet[rootFiltration hA i] (activeBoundary A b i K) := by
  apply (measurableSet_aboveCutoff hA).inter
  let S : Set (Fin (i + 1) → ℕ × ℕ × ℝ) :=
    {w | (w (Fin.last i)).2.1 < K ∨ (w (Fin.last i)).1 - (w (Fin.last i)).2.1 < K}
  have hm : Measurable (fun w : Fin (i + 1) → ℕ × ℕ × ℝ => w (Fin.last i)) :=
    measurable_pi_apply (Fin.last i)
  have hs : MeasurableSet S := by
    exact (measurableSet_lt hm.snd.fst measurable_const).union
      (measurableSet_lt (hm.fst.sub hm.snd.fst) measurable_const)
  exact ⟨S, hs, rfl⟩

/-- A completed layer or a strict decrease in the low count is detectable from adjacent
root states. -/
def boundaryProgress (A : PeelingAlgorithm) (i : ℕ) : Set Triangulation :=
  {T | ⌊meanHeight (A.cycle T [] i)⌋₊ < ⌊meanHeight (A.cycle T [] (i + 1))⌋₊ ∨
    (A.cycle T [] (i + 1)).length - highCount (A.cycle T [] (i + 1)) <
      (A.cycle T [] i).length - highCount (A.cycle T [] i)}

/-- Completed layers and low-count decreases are measurable. -/
theorem measurableSet_boundaryProgress {A : PeelingAlgorithm} (hA : A.IsLayers)
    (i : ℕ) : MeasurableSet (boundaryProgress A i) := by
  have hm := measurable_rootState hA i
  have hn := measurable_rootState hA (i + 1)
  exact (measurableSet_lt (Nat.measurable_floor.comp hm.snd.snd)
    (Nat.measurable_floor.comp hn.snd.snd)).union
    (measurableSet_lt (hn.fst.sub hn.snd.fst) (hm.fst.sub hm.snd.fst))

private theorem floor_mean_eq_min {A : PeelingAlgorithm} (hA : A.IsLayers)
    {T : Triangulation} {i : ℕ} (h : A.cycle T [] i ≠ []) :
    ⌊meanHeight (A.cycle T [] i)⌋₊ = (A.minHeight T i).toNat := by
  obtain ⟨hl, hh⟩ := root_height_gap hA h
  exact le_antisymm (Nat.le_of_lt_succ ((Nat.floor_lt
    (le_trans (Nat.cast_nonneg _) hl)).mpr (by push_cast; exact hh))) (Nat.le_floor hl)

/-- In a block with no completed layer, the same charging bound holds for the measurable
progress events used in the occupation estimate. -/
theorem count_root_boundary_progress {A : PeelingAlgorithm} (hA : A.IsLayers)
    {b : ℝ} (hb : 3 ≤ b) (N K : ℕ) (T : Triangulation)
    {s t lo hi : ℕ} (hst : s ≤ t) (ht : t ≤ cutIndex A b N T)
    (hH : A.minHeight T s = A.minHeight T t)
    (hlo : ∀ i ∈ Finset.Ico s t, lo ≤ (A.cycle T [] i).length)
    (hhi : ∀ i ∈ Finset.Ico s t, (A.cycle T [] i).length ≤ hi) :
    (((Finset.Ico s t).filter fun i => T ∈ boundaryProgress A i).filter fun i =>
        highCount (A.cycle T [] i) < K ∨ lowCount (A.cycle T [] i) < K).card ≤
      hi - lo + 2 * K + 1 := by
  apply count_root_boundary_of_drop hA hb N K T hst ht hH hlo hhi
  intro i _ hm he hP
  have hc : A.cycle T [] i ≠ [] := List.length_pos_iff.mp
    (by omega : 0 < (A.cycle T [] i).length)
  have hq := (root_height_increment hA
    (show 3 ≤ (A.cycle T [] i).length by omega)).choose_spec.choose_spec.2.2.2.1
  rcases hP with hP | hP
  · rw [floor_mean_eq_min hA hc, floor_mean_eq_min hA hq, he] at hP
    exact (lt_irrefl _ hP).elim
  · have hc' := (root_height_counts hA hc).1
    have hq' := (root_height_counts hA hq).1
    omega

private theorem boundaryProgress_of_omit_one_low {A : PeelingAlgorithm} (hA : A.IsLayers)
    {i : ℕ} {T : Triangulation} [Finite T.Dart] (hm : 4 ≤ (A.cycle T [] i).length)
    (he : rootEvent A i T = .split ((A.cycle T [] i).length - 2)) :
    T ∈ boundaryProgress A i := by
  have h := (root_height_increment hA
    (show 3 ≤ (A.cycle T [] i).length by omega)).choose_spec.choose_spec
  have hc : A.cycle T [] i ≠ [] := List.length_pos_iff.mp
    (by omega : 0 < (A.cycle T [] i).length)
  have hq := h.2.2.2.1
  by_cases heq : A.minHeight T (i + 1) = A.minHeight T i
  · have hl := lowCount_succ_of_rootEvent hA hm he heq
    have hc' := (root_height_counts hA hc).1
    have hq' := (root_height_counts hA hq).1
    exact Or.inr (by omega)
  · have hl := lt_of_le_of_ne h.2.2.2.2.1 (Ne.symm heq)
    have htop : A.minHeight T (i + 1) ≠ ⊤ := by
      obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hq
      exact ne_top_of_le_ne_top (by simp) (minOn_le hd)
    apply Or.inl
    rw [floor_mean_eq_min hA hc, floor_mean_eq_min hA hq]
    rw [← ENat.natCast_toNat (ne_top_of_lt hl), ← ENat.natCast_toNat htop] at hl
    exact_mod_cast hl

/-- Every active boundary visit has a uniform probability of producing observable progress
at the next step. The comparison uses a predictable event at the current peel. -/
theorem measure_activeBoundary_le_progress :
    ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, ∀ {A : PeelingAlgorithm} (_hA : A.IsLayers)
      {b : ℝ}, (M : ℝ) ≤ b → ∀ p i K : ℕ,
        ENNReal.ofReal c * boltzmann p (activeBoundary A b i K) ≤
          boltzmann p (activeBoundary A b i K ∩ boundaryProgress A i) := by
  obtain ⟨c, hc, M, hcM, h⟩ := measure_le_lintegral_root_omit_one_low
  refine ⟨c, hc, M, fun {A} hA {b} hb p i K => ?_⟩
  let S := activeBoundary A b i K
  have hS := measurableSet_activeBoundary hA b i K
  have hs := (rootFiltration hA).le _ _ hS
  have hP := measurableSet_boundaryProgress hA i
  have hlarge (T : Triangulation) (hT : T ∈ S) : M ≤ (A.cycle T [] i).length := by
    exact_mod_cast (hb.trans (hT.1 i le_rfl).le)
  refine (h hA p i hS hlarge).trans ?_
  rw [inter_comm, ← Measure.restrict_apply hP,
    ← one_mul ((boltzmann p).restrict S (boundaryProgress A i)),
    ← lintegral_indicator_const hP]
  apply lintegral_mono_ae
  apply (ae_restrict_iff' hs).mpr
  filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T ht hT
  let := ht.1
  by_cases he : rootEvent A i T = .split ((A.cycle T [] i).length - 2)
  · have hh := boundaryProgress_of_omit_one_low hA (hcM.trans (hlarge T hT)) he
    simp [he, Set.indicator_of_mem hh]
  · simp [he]

/-- The count of active boundary visits is the sum of their predictable indicators. -/
theorem boundaryVisits_eq_sum (A : PeelingAlgorithm) (b : ℝ) (N K : ℕ) (T : Triangulation) :
    (boundaryVisits A b N K T : ℝ≥0∞) = ∑ i ∈ Finset.range N,
      (activeBoundary A b i K).indicator (fun _ => (1 : ℝ≥0∞)) T := by
  simp only [Set.indicator]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_one]
  congr 1
  unfold boundaryVisits
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, activeBoundary, mem_inter_iff, mem_ofPred_eq]
  constructor
  · intro h
    have hi := h.1.trans_le (cutIndex_le A b N T)
    exact ⟨hi, (mem_aboveCutoff_iff_le_cutIndex hi).mpr h.1, h.2⟩
  · exact fun h => ⟨(mem_aboveCutoff_iff_le_cutIndex h.1).mp h.2.1, h.2.2⟩

/-- The expected boundary count is controlled by the expected number of active peels that
make progress from the boundary. All indicators of boundary visits are evaluated before peeling. -/
theorem lintegral_boundaryVisits_le_progress :
    ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, ∀ {A : PeelingAlgorithm} (_hA : A.IsLayers)
      {b : ℝ}, (M : ℝ) ≤ b → ∀ p N K : ℕ,
        ENNReal.ofReal c * (∫⁻ T, (boundaryVisits A b N K T : ℝ≥0∞) ∂boltzmann p) ≤
          ∑ i ∈ Finset.range N, boltzmann p (activeBoundary A b i K ∩ boundaryProgress A i) := by
  obtain ⟨c, hc, M, h⟩ := measure_activeBoundary_le_progress
  refine ⟨c, hc, M, fun {A} hA {b} hb p N K => ?_⟩
  have hm (i : ℕ) : MeasurableSet (activeBoundary A b i K) :=
    (rootFiltration hA).le i _ (measurableSet_activeBoundary hA b i K)
  simp_rw [boundaryVisits_eq_sum]
  rw [lintegral_finsetSum _ (fun i _ => measurable_const.indicator (hm i)), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [lintegral_indicator_const (hm i), one_mul]
  exact h hA hb p i K

/-- The count is measurable for measurable peeling by layers. -/
theorem measurable_boundaryVisits {A : PeelingAlgorithm} (hA : A.IsLayers)
    (b : ℝ) (N K : ℕ) : Measurable (fun T => (boundaryVisits A b N K T : ℝ≥0∞)) := by
  simp_rw [boundaryVisits_eq_sum]
  exact Finset.measurable_fun_sum _ fun i _ =>
    measurable_const.indicator ((rootFiltration hA).le i _ (measurableSet_activeBoundary hA b i K))

end Lemma13Geometry
end PlanarMapsGrowthFragmentations
