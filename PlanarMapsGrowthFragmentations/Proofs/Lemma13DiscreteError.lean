/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma13Additive
public import PlanarMapsGrowthFragmentations.Proofs.Lemma13Assembly
public import PlanarMapsGrowthFragmentations.Proofs.Lemma13LayersBound
public import PlanarMapsGrowthFragmentations.Proofs.Lemma13Mesh
public import PlanarMapsGrowthFragmentations.Proofs.Lemma13Variance
public import PlanarMapsGrowthFragmentations.Twigs.BallSizes

/-!
# From boundary visits to the stopped reciprocal approximation
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace Lemma13Geometry

open PeelingD2 Twigs

/-- Count the active peels for which at least one of the two height classes is small. -/
noncomputable def boundaryVisits (A : PeelingAlgorithm) (b : ℝ) (N K : ℕ)
    (T : Triangulation) : ℕ :=
  ((Finset.range (cutIndex A b N T)).filter fun i =>
    highCount (A.cycle T [] i) < K ∨ (A.cycle T [] i).length - highCount (A.cycle T [] i) < K).card

/-- A longer horizon includes all the boundary visits at the shorter horizon. -/
theorem boundaryVisits_mono (A : PeelingAlgorithm) (b : ℝ) (K : ℕ) (T : Triangulation) :
    Monotone fun N => boundaryVisits A b N K T := by
  intro i j hij
  apply Finset.card_le_card
  apply Finset.filter_subset_filter
  apply Finset.range_mono
  unfold cutIndex
  split
  · exact min_le_min_right _ hij
  · exact hij

/-- The guarded drift sum equals the sum up to the capped entrance. -/
theorem accumulatedRootDrift_eq (A : PeelingAlgorithm) (b : ℝ) (N : ℕ) (T : Triangulation) :
    accumulatedRootDrift A b N T =
      ∑ i ∈ Finset.range (cutIndex A b N T),
        drift (A.cycle T [] i).length (highCount (A.cycle T [] i)) := by
  have he : (Finset.range N).filter (fun i => T ∈ aboveCutoff A b i) =
      Finset.range (cutIndex A b N T) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => (mem_aboveCutoff_iff_le_cutIndex h.1).mp h.2, fun h =>
      ⟨h.trans_le (cutIndex_le A b N T),
        (mem_aboveCutoff_iff_le_cutIndex (h.trans_le (cutIndex_le A b N T))).mpr h⟩⟩
  unfold accumulatedRootDrift
  simp only [Set.indicator]
  rw [← Finset.sum_filter, he]
  rfl

/-- At each discrete horizon the additive error is bounded by the stopped martingale,
the drift tolerance, and the number of boundary visits. -/
theorem abs_root_discrete_error_le (A : PeelingAlgorithm) (hA : A.IsLayers) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → ∃ K : ℕ,
      ∀ (T : Triangulation) (b : ℝ), 2 ≤ b → ∀ N : ℕ,
        |((A.minHeight T (cutIndex A b N T)).toNat : ℝ) - (aTri : ℝ) *
          (∑ i ∈ Finset.range (cutIndex A b N T), 1 / ((A.cycle T [] i).length : ℝ))| ≤
          |centeredHeight A b N T| + 1 + η * N / b + C * boundaryVisits A b N K T / b := by
  obtain ⟨C, hC, h⟩ := abs_height_additive_error partitionFunction
  refine ⟨C, hC, fun η hη => ?_⟩
  obtain ⟨K, hK⟩ := h η hη
  refine ⟨K, fun T b hb N => ?_⟩
  let s := cutIndex A b N T
  have hb' : (0 : ℝ) < b := by linarith
  have hs (i : ℕ) (hi : i < s) : 3 ≤ (A.cycle T [] i).length ∧
      b ≤ ((A.cycle T [] i).length : ℝ) ∧ highCount (A.cycle T [] i) ≤ (A.cycle T [] i).length := by
    have hh := (mem_aboveCutoff_iff_le_cutIndex
      (hi.trans_le (cutIndex_le A b N T))).mpr hi
    have hm := large_of_aboveCutoff hb hh
    have hcounts := (root_height_counts hA (List.length_pos_iff.mp
      (by omega : 0 < (A.cycle T [] i).length))).1
    exact ⟨hm, (hh i le_rfl).le, by omega⟩
  have hstart : A.cycle T [] 0 ≠ [] := by
    change T.boundary ≠ []
    exact List.length_pos_iff.mp (by rw [length_boundary]; exact T.perimeter_pos)
  obtain ⟨hl, hh⟩ := root_height_gap hA (stopped_cycle_ne_nil hA hb N T)
  obtain ⟨hl₀, hh₀⟩ := root_height_gap hA hstart
  have hcomp := hK (fun i => (A.cycle T [] i).length) (fun i => highCount (A.cycle T [] i))
    s b hb' hs _ _ _ _ hl hh.le hl₀ hh₀.le
  rw [root_minHeight_zero A T, ENat.toNat_zero, Nat.cast_zero, sub_zero] at hcomp
  have he : meanHeight (A.cycle T [] s) - meanHeight (A.cycle T [] 0) -
      (∑ i ∈ Finset.range s, drift (A.cycle T [] i).length (highCount (A.cycle T [] i))) =
        centeredHeight A b N T := by
    rw [show meanHeight (A.cycle T [] s) =
      meanHeight (A.cycle T [] 0) + centeredHeight A b N T + accumulatedRootDrift A b N T
      from stopped_meanHeight_eq A b N T, accumulatedRootDrift_eq]
    ring
  rw [he] at hcomp
  refine hcomp.trans ?_
  have hN : (s : ℝ) ≤ N := by exact_mod_cast cutIndex_le A b N T
  have hηN := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN hη.le) hb'.le
  dsimp only [boundaryVisits]
  linarith

/-- A finite triangulation enters any positive perimeter cutoff at a finite index. -/
theorem exists_root_entrance {A : PeelingAlgorithm} (hA : A.IsLayers) (T : Triangulation)
    [Finite T.Dart] {b : ℝ} (hb : 0 ≤ b) :
    ∃ k, ((A.cycle T [] k).length : ℝ) ≤ b := by
  obtain ⟨k, hk⟩ := exists_cycle_eq_nil (ends_of_finite (T := T) reachableRegions hA) []
  exact ⟨k, by simpa [hk] using hb⟩

/-- The frozen discrete entrance is the first natural index satisfying the cutoff. -/
theorem rootEntranceIndex_eq_find (A : PeelingAlgorithm) (ε : ℝ) (p : ℕ) (T : Triangulation)
    (h : ∃ k, ((A.cycle T [] k).length : ℝ) ≤ ε * p) :
    rootEntranceIndex A ε p T = (Nat.find h : ℝ≥0∞) := by
  unfold rootEntranceIndex entrance
  exact le_antisymm (iInf_le_of_le _ (iInf_le_of_le (Nat.find_spec h) le_rfl))
    (le_iInf₂ fun k hk => by
      change (Nat.find h : ℝ≥0∞) ≤ (k : ℝ≥0∞)
      exact_mod_cast Nat.find_min' h hk)

/-- On a finite map, the frozen height coordinate is the capped height divided by
the square root of the perimeter parameter. -/
theorem rootStoppedHeight_eq_cutIndex (A : PeelingAlgorithm) (ε : ℝ) (p : ℕ)
    (T : Triangulation) (t : ℝ≥0)
    (h : ∃ k, ((A.cycle T [] k).length : ℝ) ≤ ε * p) :
    rootStoppedHeight A ε p T t =
      ((A.minHeight T (cutIndex A (ε * p) ⌊(p : ℝ) ^ (3 / 2 : ℝ) * t⌋₊ T)).toNat : ℝ) /
        √(p : ℝ) := by
  unfold rootStoppedHeight cutIndex
  rw [rootEntranceIndex_eq_find A ε p T h, dite_eq_left h]
  have he (n k : ℕ) : min (n : ℝ≥0∞) (k : ℝ≥0∞) = ((min n k : ℕ) : ℝ≥0∞) := by
    rcases le_total n k with h | h
    · rw [min_eq_left h, min_eq_left (by exact_mod_cast h)]
    · rw [min_eq_right h, min_eq_right (by exact_mod_cast h)]
  dsimp only
  rw [he, ENNReal.toReal_natCast, Nat.floor_natCast]

/-- The stopped reciprocal integral differs from the normalized stopped sum by at most
one mesh interval. -/
theorem abs_root_integral_mesh_error_le (A : PeelingAlgorithm) {ε : ℝ} (hε : 0 < ε)
    {p : ℕ} (hp : 0 < p) (T : Triangulation) (t : ℝ≥0)
    (h : ∃ k, ((A.cycle T [] k).length : ℝ) ≤ ε * p) :
    |stoppedReciprocal (rootPerimeterPath A p T) (rootEntranceMark A ε p T) t -
      (∑ i ∈ Finset.range (cutIndex A (ε * p) ⌊(p : ℝ) ^ (3 / 2 : ℝ) * t⌋₊ T),
        1 / ((A.cycle T [] i).length : ℝ)) / √(p : ℝ)| ≤
      1 / ε / (p : ℝ) ^ (3 / 2 : ℝ) := by
  let a := (p : ℝ) ^ (3 / 2 : ℝ)
  let τ := Nat.find h
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have ha : 0 < a := by dsimp [a]; positivity
  have hτ : ∀ i < τ, ε * p ≤ ((A.cycle T [] i).length : ℝ) :=
    fun i hi => (lt_of_not_ge (Nat.find_min h hi)).le
  have hm := abs_stopped_reciprocal_mesh_sub_le ha hp' hε
    (fun i => (A.cycle T [] i).length) τ hτ (NNReal.coe_nonneg t)
  have he : (p : ℝ) / a = 1 / √(p : ℝ) := by
    have hsplit : a = (p : ℝ) * √(p : ℝ) := by
      dsimp [a]
      rw [mul_comm, Real.sqrt_eq_rpow, ← Real.rpow_add_one hp'.ne']
      norm_num
    rw [hsplit]
    field_simp
  have hmark : rootEntranceMark A ε p T = ENNReal.ofReal ((τ : ℝ) / a) := by
    rw [rootEntranceMark, rootEntranceIndex_eq_find A ε p T h, ENNReal.ofReal_div_of_pos ha,
      ENNReal.ofReal_natCast]
  rw [stoppedReciprocal, hmark, ENNReal.toReal_min ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
    ENNReal.coe_toReal, ENNReal.toReal_ofReal (by positivity), cutIndex, dite_eq_left h]
  rw [he, one_div_mul_eq_div] at hm
  convert hm using 2
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards with u
  intro hu
  have hu' : 0 ≤ u := by
    have : 0 ≤ min (t : ℝ) ((τ : ℝ) / a) := by positivity
    exact (uIoc_of_le this ▸ hu).1.le
  simp [rootPerimeterPath, a, Real.coe_toNNReal _ hu']

end Lemma13Geometry
end PlanarMapsGrowthFragmentations
