/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Peeling.ReachableRegions
public import PlanarMapsGrowthFragmentations.Twigs.BallSizes
public import PlanarMapsGrowthFragmentations.Paths.InverseSamplingClockBasic

/-!
# The discrete height clock of the root twig
-/

@[expose] public section

open scoped NNReal Classical

namespace PlanarMapsGrowthFragmentations.Proposition12Node

open K4InverseSampling Twigs PeelingD2

/-- The root clock holds its last finite height after the root twig dies. -/
noncomputable def rootHeight (A : PeelingAlgorithm) (T : Triangulation) (k : ℕ) : ℕ :=
  (Finset.range (k + 1)).sup fun j => (A.minHeight T j).toNat

/-- The root clock is nondecreasing. -/
theorem rootHeight_mono (A : PeelingAlgorithm) (T : Triangulation) :
    Monotone (rootHeight A T) := by
  intro i j hij
  exact Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hij))

/-- Before death, the root clock agrees with the minimum height. -/
theorem rootHeight_eq {A : PeelingAlgorithm} (hA : A.IsLayers) {T : Triangulation} {k : ℕ}
    (hk : A.minHeight T k ≠ ⊤) : rootHeight A T k = (A.minHeight T k).toNat := by
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    have hsign := minHeight_mono reachableRegions hA T
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    exact ENat.toNat_le_toNat hsign hk
  · exact Finset.le_sup (f := fun j => (A.minHeight T j).toNat)
      (Finset.mem_range.mpr (Nat.lt_succ_self k))

private theorem firstGE_rootHeight_active {A : PeelingAlgorithm} (hA : A.IsLayers)
    {T : Triangulation} {r : ℕ} (hr : ∃ j, (r : ℝ≥0) ≤ (rootHeight A T j : ℝ≥0)) :
    (r : ℕ∞) ≤ A.minHeight T
      (firstGE (fun j => (rootHeight A T j : ℝ≥0)) (r : ℝ≥0)) := by
  let k := firstGE (fun j => (rootHeight A T j : ℝ≥0)) (r : ℝ≥0)
  by_cases hk : A.minHeight T k = ⊤
  · change (r : ℕ∞) ≤ A.minHeight T k
    simp [hk]
  · have hs : r ≤ rootHeight A T k := by exact_mod_cast firstGE_spec hr
    rw [rootHeight_eq hA hk] at hs
    change (r : ℕ∞) ≤ A.minHeight T k
    rw [← ENat.natCast_toNat hk]
    exact_mod_cast hs

/-- The rescaled relative-size path is first-entrance sampling of the root height clock. -/
theorem sampledPath_rootHeight {A : PeelingAlgorithm} (hA : A.IsLayers) (T : Triangulation)
    (p : ℕ) (c : ℝ≥0) (t : ℝ≥0) :
    sampledPath c (rootHeight A T) (fun k => ((A.cycle T [] k).length : ℝ) / p) t =
      (A.relativeSize T [] ⌊c * t⌋₊ : ℝ) / p := by
  let r := ⌊c * t⌋₊
  rw [Twigs.relativeSize_nil reachableRegions hA, Twigs.sizeAtHeight_nil reachableRegions hA]
  rw [← Twigs.length_firstCycle]
  change sampledPath c _ _ t = ((firstCycle A T [] (fun q =>
    (r : ℕ∞) ≤ minOn T.toRootedMap q)).length : ℝ) / p
  unfold sampledPath
  split
  · rename_i hr
    rw [firstCycle_eq (firstGE_rootHeight_active hA hr)]
    intro i hi h
    have htop : A.minHeight T i ≠ ⊤ := by
      intro hiTop
      have hprev : ∀ j ≤ i, rootHeight A T j < r := by
        intro j hj
        exact_mod_cast lt_firstGE hr (hj.trans_lt hi)
      -- If the twig has already died, its clock cannot reach a new level.
      have hmono := minHeight_mono reachableRegions hA T
      have hz : ∀ j ≥ i, (A.minHeight T j).toNat = 0 := fun j hj => by
        have hjTop : A.minHeight T j = ⊤ := top_le_iff.mp (hiTop ▸ hmono hj)
        simp [hjTop]
      have hbound : ∀ j, (A.minHeight T j).toNat < r := by
        intro j
        by_cases hj : i ≤ j
        · rw [hz j hj]
          exact (Nat.zero_le _).trans_lt (hprev i le_rfl)
        · exact (Finset.le_sup (f := fun j => (A.minHeight T j).toNat)
            (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans_lt
            (hprev j (Nat.le_of_not_ge hj))
      have hs : r ≤ rootHeight A T (firstGE (fun j => (rootHeight A T j : ℝ≥0)) r) := by
        exact_mod_cast firstGE_spec hr
      have hlt : rootHeight A T (firstGE (fun j => (rootHeight A T j : ℝ≥0)) r) < r := by
        apply (Finset.sup_lt_iff ((Nat.zero_le _).trans_lt (hprev i le_rfl))).2
        exact fun j _ => hbound j
      exact (not_lt_of_ge hs) hlt
    have hbelow := lt_firstGE hr hi
    have hreach : r ≤ rootHeight A T i := by
      rw [rootHeight_eq hA htop]
      change (r : ℕ∞) ≤ A.minHeight T i at h
      rw [← ENat.natCast_toNat htop] at h
      exact_mod_cast h
    exact (not_lt_of_ge (by exact_mod_cast hreach)) hbelow
  · rename_i hr
    by_cases hex : ∃ k, (r : ℕ∞) ≤ minOn T.toRootedMap (A.cycle T [] k)
    · rw [firstCycle_eq (Nat.find_spec hex) (fun _ hi => Nat.find_min hex hi)]
      have hk : A.minHeight T (Nat.find hex) = ⊤ := by
        by_contra ht
        apply hr
        refine ⟨Nat.find hex, ?_⟩
        have hs : (r : ℕ∞) ≤ A.minHeight T (Nat.find hex) := Nat.find_spec hex
        rw [← ENat.natCast_toNat ht] at hs
        rw [rootHeight_eq hA ht]
        exact_mod_cast hs
      have hn : A.cycle T [] (Nat.find hex) = [] := minOn_eq_top_iff.mp hk
      rw [hn]
      simp
    · simp [firstCycle, hex]

/-- Root sizes on a floor mesh form a càdlàg path. -/
theorem isCadlag_relativeSize_root {A : PeelingAlgorithm} (hA : A.IsLayers) (T : Triangulation)
    (p : ℕ) (c : ℝ≥0) :
    IsCadlag (fun t => (A.relativeSize T [] ⌊c * t⌋₊ : ℝ) / p) := by
  simp_rw [← sampledPath_rootHeight hA T p c]
  exact isCadlag_sampledPath _ _ _


/-- If two discrete clocks agree before a cutoff and all later sizes lie in `[0, δ]`,
their sampled paths differ by at most `δ` at every level. -/
theorem dist_sampledPath_le_of_agree_before {c : ℝ≥0} {h h' : ℕ → ℕ} {u : ℕ → ℝ}
    {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hagree : ∀ j < k, h j = h' j)
    (htail : ∀ j ≥ k, u j ∈ Set.Icc 0 δ) (t : ℝ≥0) :
    dist (sampledPath c h u t) (sampledPath c h' u t) ≤ δ := by
  let r : ℝ≥0 := (⌊c * t⌋₊ : ℕ)
  by_cases hex : ∃ j < k, r ≤ (h j : ℝ≥0)
  · obtain ⟨j, hj, hr⟩ := hex
    have hr' : r ≤ (h' j : ℝ≥0) := by rwa [← hagree j hj]
    have h1 : ∃ i, r ≤ (h i : ℝ≥0) := ⟨j, hr⟩
    have h2 : ∃ i, r ≤ (h' i : ℝ≥0) := ⟨j, hr'⟩
    have ha := (firstGE_le h1 hr).trans_lt hj
    have hb := (firstGE_le h2 hr').trans_lt hj
    have he : firstGE (fun i => (h i : ℝ≥0)) r = firstGE (fun i => (h' i : ℝ≥0)) r := by
      apply le_antisymm
      · apply firstGE_le h1
        rw [hagree _ hb]
        exact firstGE_spec h2
      · apply firstGE_le h2
        rw [← hagree _ ha]
        exact firstGE_spec h1
    unfold sampledPath
    rw [ite_eq_left h1, ite_eq_left h2, he, dist_self]
    exact hδ
  · have hb (g : ℕ → ℕ) (hg : ∀ j < k, g j = h j) :
        sampledPath c g u t ∈ Set.Icc 0 δ := by
      unfold sampledPath
      split
      · rename_i hgr
        apply htail
        by_contra! hlt
        apply hex
        exact ⟨_, hlt, by rw [← hg _ hlt]; exact firstGE_spec hgr⟩
      · exact ⟨le_rfl, hδ⟩
    obtain ⟨ha0, haδ⟩ := hb h (fun _ _ => rfl)
    obtain ⟨hb0, hbδ⟩ := hb h' (fun j hj => (hagree j hj).symm)
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith

end PlanarMapsGrowthFragmentations.Proposition12Node
