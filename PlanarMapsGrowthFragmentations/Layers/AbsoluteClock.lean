/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.Activation
public import PlanarMapsGrowthFragmentations.Layers.TwigDistance
public import PlanarMapsGrowthFragmentations.Paths.InverseSamplingClockBasic

/-!
# Discrete clocks for the sizes at absolute heights

The absolute clock records the successive least heights of a twig and holds the last finite height
after death. At a split, the new state of the mother and the birth of the daughter use the same
integer layer.
-/

@[expose] public section

open scoped NNReal Classical

namespace PlanarMapsGrowthFragmentations.Corollary19Node

open Twigs K4InverseSampling

/-- The nondecreasing clock of absolute heights, held at its last finite value after death. -/
noncomputable def absoluteHeight (A : PeelingAlgorithm) (T : Triangulation) (u : List ℕ)
    (k : ℕ) : ℕ :=
  (Finset.range (k + 1)).sup fun j => (minOn T.toRootedMap (A.cycle T u j)).toNat

theorem absoluteHeight_mono (A : PeelingAlgorithm) (T : Triangulation) (u : List ℕ) :
    Monotone (absoluteHeight A T u) := by
  intro i j hij
  exact Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hij))

/-- The held clock agrees with the least height on every nonempty cycle. -/
theorem absoluteHeight_eq {A : PeelingAlgorithm} (hA : A.IsLayers) {T : Triangulation}
    {u : List ℕ} {k : ℕ} (hk : minOn T.toRootedMap (A.cycle T u k) ≠ ⊤) :
    absoluteHeight A T u k = (minOn T.toRootedMap (A.cycle T u k)).toNat := by
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    exact ENat.toNat_le_toNat (K13Geometry.minHeight_monotone hA T u
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) hk
  · exact Finset.le_sup (f := fun j => (minOn T.toRootedMap (A.cycle T u j)).toNat)
      (Finset.mem_range.mpr (Nat.lt_succ_self k))

private theorem firstLength_eq_sampled {A : PeelingAlgorithm} (hA : A.IsLayers)
    (T : Triangulation) (u : List ℕ) (p : ℕ) (c t : ℝ≥0) :
    (A.firstLength T u (fun q => (⌊c * t⌋₊ : ℕ∞) ≤ minOn T.toRootedMap q) : ℝ) / p =
      sampledPath c (absoluteHeight A T u) (fun k => ((A.cycle T u k).length : ℝ) / p) t := by
  let r := ⌊c * t⌋₊
  let M (k : ℕ) := minOn T.toRootedMap (A.cycle T u k)
  change _ = if ∃ k, (r : ℝ≥0) ≤ (absoluteHeight A T u k : ℝ≥0) then
    ((A.cycle T u (firstGE (fun k => (absoluteHeight A T u k : ℝ≥0)) r)).length : ℝ) / p
    else 0
  rw [← length_firstCycle]
  by_cases hr : ∃ k, (r : ℝ≥0) ≤ (absoluteHeight A T u k : ℝ≥0)
  · rw [ite_eq_left hr]
    let k := firstGE (fun k => (absoluteHeight A T u k : ℝ≥0)) r
    have hk : r ≤ absoluteHeight A T u k := by exact_mod_cast firstGE_spec hr
    have hreach : (r : ℕ∞) ≤ M k := by
      by_cases ht : M k = ⊤
      · exact ht ▸ le_top
      · rw [← ENat.natCast_toNat ht]
        rw [absoluteHeight_eq hA ht] at hk
        exact_mod_cast hk
    congr 3
    apply firstCycle_eq hreach
    intro i hi hMi
    have hib : absoluteHeight A T u i < r := by exact_mod_cast lt_firstGE hr hi
    by_cases ht : M i = ⊤
    · have hnot : absoluteHeight A T u k < r := by
        apply (Finset.sup_lt_iff (Nat.zero_le _ |>.trans_lt hib)).2
        intro j hj
        by_cases hij : i ≤ j
        · have hjtop : M j = ⊤ := top_le_iff.mp
            (ht ▸ K13Geometry.minHeight_monotone hA T u hij)
          change (M j).toNat < r
          simpa only [hjtop, ENat.toNat_top] using Nat.zero_le _ |>.trans_lt hib
        · have hjr : (M j).toNat ≤ absoluteHeight A T u i :=
            Finset.le_sup (f := fun j => (M j).toNat)
              (Finset.mem_range.mpr (by omega))
          exact hjr.trans_lt hib
      exact hk.not_gt hnot
    · change (r : ℕ∞) ≤ M i at hMi
      rw [← ENat.natCast_toNat ht] at hMi
      rw [absoluteHeight_eq hA ht] at hib
      exact hib.not_ge (by exact_mod_cast hMi)
  · rw [ite_eq_right hr]
    by_cases h : ∃ k, (r : ℕ∞) ≤ M k
    · rw [firstCycle_eq (Nat.find_spec h) (fun _ hi => Nat.find_min h hi)]
      have ht : M (Nat.find h) = ⊤ := by
        by_contra ht
        apply hr
        refine ⟨Nat.find h, ?_⟩
        have hle := Nat.find_spec h
        rw [← ENat.natCast_toNat ht] at hle
        rw [absoluteHeight_eq hA ht]
        exact_mod_cast hle
      rw [minOn_eq_top_iff.mp ht]
      simp
    · simp [firstCycle, r, M, h]

/-- At the root, absolute sizes are inverse sampling of the absolute clock. -/
theorem sizeAtHeight_root_eq_sampled {A : PeelingAlgorithm} (hA : A.IsLayers)
    (T : Triangulation) (p : ℕ) (c t : ℝ≥0) :
    (A.sizeAtHeight T [] ⌊c * t⌋₊ : ℝ) / p =
      sampledPath c (absoluteHeight A T []) (fun k => ((A.cycle T [] k).length : ℝ) / p) t := by
  rw [K13Geometry.sizeAtHeight_root hA]
  exact firstLength_eq_sampled hA T [] p c t

/-- The daughter turns on at the very layer that activates the mother's post-split state. -/
theorem sizeAtHeight_daughter_eq_sampled {A : PeelingAlgorithm} (hA : A.IsLayers)
    {T : Triangulation} {u : List ℕ} {j k : ℕ} (h : BornAt A T u j k)
    (hk : minOn T.toRootedMap (A.cycle T u k) ≠ ⊤) (p : ℕ) {c : ℝ≥0} (hc : 0 < c)
    (t : ℝ≥0) :
    (A.sizeAtHeight T (j :: u) ⌊c * t⌋₊ : ℝ) / p =
      if activationLevel c (absoluteHeight A T u) (k + 1) ≤ t then
        sampledPath c (absoluteHeight A T (j :: u))
          (fun i => ((A.cycle T (j :: u) i).length : ℝ) / p) t else 0 := by
  classical
  rw [K13Geometry.sizeAtHeight_daughter hA h]
  have hact : activationLevel c (absoluteHeight A T u) (k + 1) ≤ t ↔
      minOn T.toRootedMap (A.cycle T u k) < (⌊c * t⌋₊ : ℕ∞) := by
    simp only [activationLevel, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [div_le_iff₀ hc, mul_comm, ← Nat.le_floor_iff (zero_le : 0 ≤ c * t),
      absoluteHeight_eq hA hk, ← ENat.natCast_toNat hk, ENat.natCast_lt_natCast]
    exact Nat.succ_le_iff
  simp only [hact]
  split
  · exact firstLength_eq_sampled hA T (j :: u) p c t
  · simp

end PlanarMapsGrowthFragmentations.Corollary19Node
