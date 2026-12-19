/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Defs.CellSystem
public import PlanarMapsGrowthFragmentations.Layers.TwigDistance
public import PlanarMapsGrowthFragmentations.Twigs.BallSizes
public import PlanarMapsGrowthFragmentations.Paths.InverseSamplingClockBasic

/-!
# The discrete relative-height clock of a left-twig
-/

@[expose] public section

open scoped NNReal ENNReal Classical

namespace PlanarMapsGrowthFragmentations.Corollary18Node

open K4InverseSampling Twigs

/-- The distance from the current cycle to the initial cycle of a twig. -/
noncomputable def twigDistance (A : PeelingAlgorithm) (T : Triangulation) (u : Ulam)
    (k : ℕ) : ℕ∞ :=
  T.cycleDist (A.cycle T u k) (A.cycle T u 0)

private theorem cycle_eq_nil_of_distance_top {A : PeelingAlgorithm} {T : Triangulation}
    {u : Ulam} {k : ℕ} (hk : twigDistance A T u k = ⊤) : A.cycle T u k = [] := by
  by_cases h0 : A.cycle T u 0 = []
  · cases h : twig A T u 0 with
    | none => exact cycle_of_twig_none (twig_none_of_le h (Nat.zero_le k))
    | some x =>
      have hr := twig_recorded h
      exact ((hole_ne_nil hr) ((cycle_of_twig h).symm.trans h0)).elim
  · by_contra hn
    obtain ⟨d, e, hd, he, h⟩ := exists_cycleDist_eq hn h0
    exact ENat.natCast_ne_top _ (h.symm.trans hk)

/-- The twig clock holds its last finite height after the twig dies. -/
noncomputable def twigHeight (A : PeelingAlgorithm) (T : Triangulation) (u : Ulam) (k : ℕ) : ℕ :=
  (Finset.range (k + 1)).sup fun j => (twigDistance A T u j).toNat

/-- The twig clock is nondecreasing. -/
theorem twigHeight_mono (A : PeelingAlgorithm) (T : Triangulation) (u : Ulam) :
    Monotone (twigHeight A T u) := by
  intro i j hij
  exact Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hij))

/-- Before death, the twig clock agrees with the relative distance. -/
theorem twigHeight_eq {A : PeelingAlgorithm} {T : Triangulation} {u : Ulam} {k : ℕ}
    (hk : twigDistance A T u k ≠ ⊤) : twigHeight A T u k = (twigDistance A T u k).toNat := by
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    have hsign := K13Geometry.cycleDist_monotone A T u
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    exact ENat.toNat_le_toNat hsign hk
  · exact Finset.le_sup (f := fun j => (twigDistance A T u j).toNat)
      (Finset.mem_range.mpr (Nat.lt_succ_self k))

private theorem distance_ne_top_of_cycle_ne_nil {A : PeelingAlgorithm} {T : Triangulation}
    {u : Ulam} {k : ℕ} (hk : A.cycle T u k ≠ []) : twigDistance A T u k ≠ ⊤ :=
  fun h => hk (cycle_eq_nil_of_distance_top h)

/-- The relative clock and the absolute height increment differ by at most one before death. -/
theorem twigHeight_compare {A : PeelingAlgorithm} (hA : A.IsLayers) {T : Triangulation}
    {u : Ulam} {k : ℕ} (hk : A.cycle T u k ≠ []) :
    let M := fun i => (minOn T.toRootedMap (A.cycle T u i)).toNat
    M 0 + twigHeight A T u k ≤ M k ∧ M k ≤ M 0 + twigHeight A T u k + 1 := by
  let M := fun i => minOn T.toRootedMap (A.cycle T u i)
  have hk' : M k ≠ ⊤ := fun ht => hk (minOn_eq_top_iff.mp ht)
  have h0 : M 0 ≠ ⊤ := fun ht =>
    hk' (top_le_iff.mp (ht ▸ K13Geometry.minHeight_monotone hA T u (Nat.zero_le k)))
  have hd := distance_ne_top_of_cycle_ne_nil hk
  obtain ⟨hl, hh⟩ := K13Geometry.minHeight_cycleDist_compare hA T u k
  change M 0 + twigDistance A T u k ≤ M k at hl
  change M k ≤ M 0 + twigDistance A T u k + 1 at hh
  have hsum : M 0 + twigDistance A T u k ≠ ⊤ := by simp [ENat.add_eq_top, h0, hd]
  have hlow := ENat.toNat_le_toNat hl hk'
  have hupp := ENat.toNat_le_toNat hh (by simp [ENat.add_eq_top, hsum])
  rw [ENat.toNat_add hsum (by simp), ENat.toNat_add h0 hd, ENat.toNat_one] at hupp
  rw [ENat.toNat_add h0 hd] at hlow
  rw [twigHeight_eq hd]
  exact ⟨hlow, hupp⟩

/-- At the mother's split the relative birth height is within two of the activation level
on the unscaled integer height grid. -/
theorem birthHeight_activation_error {A : PeelingAlgorithm} (hA : A.IsLayers)
    {T : Triangulation} {u : Ulam} {j k : ℕ} (h : BornAt A T u j k) :
    A.birthHeight T (j :: u) ≠ ⊤ ∧
      |((A.birthHeight T (j :: u)).toNat : ℝ) - (twigHeight A T u k + 1 : ℝ)| ≤ 2 := by
  have hm : A.cycle T u k ≠ [] := by
    obtain ⟨z, y, hz, hy, hs⟩ := h
    rw [cycle_of_twig hz]
    exact hole_ne_nil (twig_recorded hz)
  have hv : A.cycle T (j :: u) 0 ≠ [] := by
    obtain ⟨z, y, hz, hy, hs⟩ := h
    rw [cycle_of_twig ((twig_zero A T _).trans hs)]
    exact hole_ne_nil (twigStart_recorded hs)
  let M := fun i => minOn T.toRootedMap (A.cycle T u i)
  let V := minOn T.toRootedMap (A.cycle T (j :: u) 0)
  let B := A.birthHeight T (j :: u)
  have hk' : M k ≠ ⊤ := fun ht => hm (minOn_eq_top_iff.mp ht)
  have h0 : M 0 ≠ ⊤ := fun ht =>
    hk' (top_le_iff.mp (ht ▸ K13Geometry.minHeight_monotone hA T u (Nat.zero_le k)))
  have hV : V ≠ ⊤ := fun ht => hv (minOn_eq_top_iff.mp ht)
  obtain ⟨hb₁, hb₂⟩ := K13Geometry.minHeight_birthHeight_compare hA T u j
  change M 0 + B ≤ V at hb₁
  change V ≤ M 0 + B + 1 at hb₂
  have hB : B ≠ ⊤ := by
    intro ht
    apply hV
    simpa [ht] using hb₁
  have hsum : M 0 + B ≠ ⊤ := by simp [ENat.add_eq_top, h0, hB]
  obtain ⟨hs₁, hs₂⟩ := K13Geometry.minHeight_at_daughter_birth hA h
  change M k ≤ V at hs₁
  change V ≤ M k + 1 at hs₂
  have hb₁' := ENat.toNat_le_toNat hb₁ hV
  have hb₂' := ENat.toNat_le_toNat hb₂ (by simp [ENat.add_eq_top, hsum])
  have hs₁' := ENat.toNat_le_toNat hs₁ hV
  have hs₂' := ENat.toNat_le_toNat hs₂ (by simp [ENat.add_eq_top, hk'])
  rw [ENat.toNat_add h0 hB] at hb₁'
  rw [ENat.toNat_add hsum (by simp), ENat.toNat_add h0 hB, ENat.toNat_one] at hb₂'
  rw [ENat.toNat_add hk' (by simp), ENat.toNat_one] at hs₂'
  obtain ⟨hd₁, hd₂⟩ := twigHeight_compare hA hm
  change (M 0).toNat + twigHeight A T u k ≤ (M k).toNat at hd₁
  change (M k).toNat ≤ (M 0).toNat + twigHeight A T u k + 1 at hd₂
  refine ⟨hB, ?_⟩
  change |(B.toNat : ℝ) - (twigHeight A T u k + 1 : ℝ)| ≤ 2
  rw [abs_le]
  have hl : (-2 : ℤ) ≤ (B.toNat : ℤ) - (twigHeight A T u k + 1 : ℤ) := by omega
  have hh : (B.toNat : ℤ) - (twigHeight A T u k + 1 : ℤ) ≤ 2 := by omega
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hh⟩

private theorem firstGE_twigHeight_active {A : PeelingAlgorithm}
    {T : Triangulation} {u : Ulam} {r : ℕ} (hr : ∃ j, (r : ℝ≥0) ≤ (twigHeight A T u j : ℝ≥0)) :
    (r : ℕ∞) ≤ twigDistance A T u
      (firstGE (fun j => (twigHeight A T u j : ℝ≥0)) (r : ℝ≥0)) := by
  let k := firstGE (fun j => (twigHeight A T u j : ℝ≥0)) (r : ℝ≥0)
  by_cases hk : twigDistance A T u k = ⊤
  · change (r : ℕ∞) ≤ twigDistance A T u k
    simp [hk]
  · have hs : r ≤ twigHeight A T u k := by exact_mod_cast firstGE_spec hr
    rw [twigHeight_eq hk] at hs
    change (r : ℕ∞) ≤ twigDistance A T u k
    rw [← ENat.natCast_toNat hk]
    exact_mod_cast hs

/-- The rescaled relative-size path is first-entrance sampling of the twig distance clock. -/
theorem sampledPath_twigHeight {A : PeelingAlgorithm} (T : Triangulation) (u : Ulam)
    (p : ℕ) (c : ℝ≥0) (t : ℝ≥0) :
    sampledPath c (twigHeight A T u) (fun k => ((A.cycle T u k).length : ℝ) / p) t =
      (A.relativeSize T u ⌊c * t⌋₊ : ℝ) / p := by
  let r := ⌊c * t⌋₊
  unfold PeelingAlgorithm.relativeSize
  rw [← Twigs.length_firstCycle]
  change sampledPath c _ _ t = ((firstCycle A T u (fun q =>
    (r : ℕ∞) ≤ T.cycleDist q (A.cycle T u 0))).length : ℝ) / p
  unfold sampledPath
  split
  · rename_i hr
    rw [firstCycle_eq (firstGE_twigHeight_active hr)]
    intro i hi h
    have htop : twigDistance A T u i ≠ ⊤ := by
      intro hiTop
      have hprev : ∀ j ≤ i, twigHeight A T u j < r := by
        intro j hj
        exact_mod_cast lt_firstGE hr (hj.trans_lt hi)
      -- If the twig has already died, its clock cannot reach a new level.
      have hmono := K13Geometry.cycleDist_monotone A T u
      have hz : ∀ j ≥ i, (twigDistance A T u j).toNat = 0 := fun j hj => by
        have hjTop : twigDistance A T u j = ⊤ := top_le_iff.mp (hiTop ▸ hmono hj)
        simp [hjTop]
      have hbound : ∀ j, (twigDistance A T u j).toNat < r := by
        intro j
        by_cases hj : i ≤ j
        · rw [hz j hj]
          exact (Nat.zero_le _).trans_lt (hprev i le_rfl)
        · exact (Finset.le_sup (f := fun j => (twigDistance A T u j).toNat)
            (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans_lt
            (hprev j (Nat.le_of_not_ge hj))
      have hs : r ≤ twigHeight A T u (firstGE (fun j => (twigHeight A T u j : ℝ≥0)) r) := by
        exact_mod_cast firstGE_spec hr
      have hlt : twigHeight A T u (firstGE (fun j => (twigHeight A T u j : ℝ≥0)) r) < r := by
        apply (Finset.sup_lt_iff ((Nat.zero_le _).trans_lt (hprev i le_rfl))).2
        exact fun j _ => hbound j
      exact (not_lt_of_ge hs) hlt
    have hbelow := lt_firstGE hr hi
    have hreach : r ≤ twigHeight A T u i := by
      rw [twigHeight_eq htop]
      change (r : ℕ∞) ≤ twigDistance A T u i at h
      rw [← ENat.natCast_toNat htop] at h
      exact_mod_cast h
    exact (not_lt_of_ge (by exact_mod_cast hreach)) hbelow
  · rename_i hr
    by_cases hex : ∃ k, (r : ℕ∞) ≤ twigDistance A T u k
    · rw [firstCycle_eq (Nat.find_spec hex) (fun _ hi => Nat.find_min hex hi)]
      have hk : twigDistance A T u (Nat.find hex) = ⊤ := by
        by_contra ht
        apply hr
        refine ⟨Nat.find hex, ?_⟩
        have hs : (r : ℕ∞) ≤ twigDistance A T u (Nat.find hex) := Nat.find_spec hex
        rw [← ENat.natCast_toNat ht] at hs
        rw [twigHeight_eq ht]
        exact_mod_cast hs
      have hn : A.cycle T u (Nat.find hex) = [] := cycle_eq_nil_of_distance_top hk
      rw [hn]
      simp
    · change ¬ ∃ k, (r : ℕ∞) ≤ T.cycleDist (A.cycle T u k) (A.cycle T u 0) at hex
      rw [firstCycle, dite_eq_right hex]
      simp

/-- Relative sizes on a floor mesh form a càdlàg path. -/
theorem isCadlag_relativeSize {A : PeelingAlgorithm} (T : Triangulation) (u : Ulam)
    (p : ℕ) (c : ℝ≥0) :
    IsCadlag (fun t => (A.relativeSize T u ⌊c * t⌋₊ : ℝ) / p) := by
  simp_rw [← sampledPath_twigHeight T u p c]
  exact isCadlag_sampledPath _ _ _


end PlanarMapsGrowthFragmentations.Corollary18Node
