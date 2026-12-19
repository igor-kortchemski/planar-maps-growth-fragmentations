/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.ResumeCycles
public import PlanarMapsGrowthFragmentations.Proofs.MartingaleInputs

/-!
# Cubic perimeter mass of the lost cycles
-/

@[expose] public section

open Set
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace Proposition15Node

open WithHoles PeelingD2

private theorem ncard_cycle {T : Triangulation} {H : WithHoles T.toRootedMap}
    (hH : H.Reachable) {c : List T.Dart} (hc : c ∈ H.holes) :
    {d | d ∈ c}.ncard = c.length := by
  obtain ⟨R, hr⟩ := reachableRegions T _ hH
  have he : {d | d ∈ c} = (c.toFinset : Set T.Dart) := by
    ext d
    simp
  rw [he, Set.ncard_coe_finset, List.toFinset_card_of_nodup (hr.simple c hc).nodup]

private theorem weighted_list {a : ℝ} (ha : 0 ≤ a)
    (hweight : ∀ ℓ : ℕ, 1 ≤ ℓ → a * (ℓ : ℝ) ^ 3 ≤ cycleWeight ℓ)
    (l : List ℕ) (hl : ∀ ℓ ∈ l, 1 ≤ ℓ) :
    ENNReal.ofReal a * (l.map fun (ℓ : ℕ) => (ℓ : ℝ≥0∞) ^ 3).sum ≤
      ENNReal.ofReal ((l.map cycleWeight).sum) := by
  induction l with
  | nil => simp
  | cons ℓ l ih =>
    have hℓ := hl ℓ List.mem_cons_self
    have hl' : ∀ j ∈ l, 1 ≤ j := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have h1 : 0 ≤ cycleWeight ℓ := (mul_nonneg ha (by positivity)).trans (hweight ℓ hℓ)
    have h2 : 0 ≤ (l.map cycleWeight).sum := by
      apply List.sum_nonneg
      rintro s hs
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
      exact (mul_nonneg ha (by positivity)).trans (hweight j (hl' j hj))
    simp only [List.map_cons, List.sum_cons, mul_add, ENNReal.ofReal_add h1 h2]
    refine add_le_add ?_ (ih hl')
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg ℓ),
      ← ENNReal.ofReal_mul ha]
    exact ENNReal.ofReal_le_ofReal (hweight ℓ hℓ)

/-- A positive cubic lower comparison transfers the cubic mass at a fixed level to the
martingale observable at the resumed crossing. -/
theorem lost_mass_le {A : PeelingAlgorithm} {b : ℝ} (hA : A.IsLayersFrozenBelow b)
    {T : Triangulation} [Finite T.Dart] {k : ℕ}
    (hk : ∀ i < k, A.next T (A.explore T i) ≠ none) (r : ℕ)
    {a : ℝ} (ha : 0 ≤ a)
    (hweight : ∀ ℓ : ℕ, 1 ≤ ℓ → a * (ℓ : ℝ) ^ 3 ≤ cycleWeight ℓ) :
    ∃ n ≥ k, ENNReal.ofReal a *
      (∑' c : T.lostCycles (A.explore T k) r, ((c : Set T.Dart).ncard : ℝ≥0∞) ^ 3) ≤
        ENNReal.ofReal ((resume A k).M n T) := by
  obtain ⟨n, hn, hsub⟩ := lostCycles_subset_holes hA hk r
  let J := (resume A k).explore T n
  let l := J.holes.map fun q => ({d | d ∈ q} : Set T.Dart)
  let f (D : Set T.Dart) : ℝ≥0∞ := (D.ncard : ℝ≥0∞) ^ 3
  have hh : J.Reachable := explore_reachable (resume A k) T n
  obtain ⟨R, hr⟩ := reachableRegions T _ hh
  let hv := valid_of_reachable hh
  have hsum : (∑' D : T.lostCycles (A.explore T k) r, f D.val) ≤ (l.map f).sum := by
    rw [← List.sum_toFinset f (hr.nodup_dartSets hv), tsum_subtype, sum_eq_tsum_indicator]
    apply ENNReal.tsum_le_tsum
    intro D
    by_cases hD : D ∈ T.lostCycles (A.explore T k) r
    · have hDl : D ∈ (l.toFinset : Set (Set T.Dart)) :=
        List.mem_toFinset.mpr (hsub D hD)
      rw [Set.indicator_of_mem hD, Set.indicator_of_mem hDl]
    · simp [Set.indicator_of_notMem hD]
  refine ⟨n, hn, (mul_le_mul_right hsum _).trans ?_⟩
  have hl : ∀ ℓ ∈ J.holes.map List.length, 1 ≤ ℓ := by
    rintro ℓ hℓ
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hℓ
    exact List.length_pos_iff.mpr (hv.nonempty c hc)
  have he : l.map f = (J.holes.map List.length).map (fun (ℓ : ℕ) => (ℓ : ℝ≥0∞) ^ 3) := by
    simp only [l, List.map_map]
    apply List.map_congr_left
    intro c hc
    simp [f, ncard_cycle hh hc]
  rw [he]
  simpa only [PeelingAlgorithm.M, List.map_map, Function.comp_def] using
    weighted_list ha hweight _ hl

end Proposition15Node
end PlanarMapsGrowthFragmentations
