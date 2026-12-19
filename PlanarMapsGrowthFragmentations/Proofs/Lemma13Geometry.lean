/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.HeightDriftMean
public import PlanarMapsGrowthFragmentations.Twigs.Activation

/-!
# Height increments along the root twig

A step of the twig is identified with the first exploration step at which its current cycle
is peeled. This identifies the ordered event without including peels of other holes.
-/

@[expose] public section

open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace Lemma13Geometry

open WithHoles PeelingD2 Twigs

variable {A : PeelingAlgorithm} {T : Triangulation} {i : ℕ}

/-- The root twig is peeled at its corresponding exploration step, and its next cycle is
the first of the new cycles ordered by perimeter. -/
theorem root_step (hA : A.IsLayers) (hne : A.cycle T [] i ≠ []) :
    ∃ (n : ℕ) (d : T.Dart), let c := A.cycle T [] i
      c ∈ (A.explore T n).holes ∧ d ∈ c ∧ A.next T (A.explore T n) = some d ∧
        A.cycle T [] (i + 1) = ((newCycles d c)[0]?).getD [] := by
  cases hx : twig A T [] i with
  | none => exact (hne (cycle_of_twig_none hx)).elim
  | some x =>
    have hrec := twig_recorded hx
    rcases children_cases A x with ⟨n, d, hd, ha, hn, hchild⟩ | ⟨hnever, -⟩
    · refine ⟨n, d, ?_⟩
      simp only [cycle_of_twig hx]
      refine ⟨ha.mem_holes hrec, hd, hn, ?_⟩
      have hy := twig_succ_of hx
      rw [hchild, List.getElem?_map] at hy
      cases hq : (newCycles d x.2)[0]? with
      | none =>
        have hz : twig A T [] (i + 1) = none := by simpa [hq] using hy
        simp [cycle_of_twig_none hz]
      | some q =>
        have hz : twig A T [] (i + 1) = some (n + 1, q) := by simpa [hq] using hy
        simp [cycle_of_twig hz]
    · obtain ⟨m, hm⟩ := peeled_of_isLayers reachableRegions hA hrec
      exact (hnever m hm).elim

/-- Each living root cycle interpolates its minimum by adding the fraction of high vertices. -/
theorem root_meanHeight (hA : A.IsLayers) (hne : A.cycle T [] i ≠ []) :
    meanHeight (A.cycle T [] i) =
      (A.minHeight T i).toNat + (highCount (A.cycle T [] i) : ℝ) / (A.cycle T [] i).length := by
  obtain ⟨n, d, hc, hd, hn, -⟩ := root_step hA hne
  obtain ⟨j, r, hw⟩ := after_heights_of_isLayers hA hc hd hn
  have hp := profile_at_peel hd hw
  rw [hp.mean hne, (hp.counts (by omega)).2]
  rw [show A.minHeight T i = minOn T.toRootedMap (A.cycle T [] i) from rfl,
    hp.minOn (by omega), ENat.toNat_natCast]

/-- At every step of the root twig with old perimeter at least three, its interpolated height
has the creation or ordered-split increment determined by the current height counts.
The minimum rises by at most one, and the low count is nonincreasing within a layer. -/
theorem root_height_increment (hA : A.IsLayers) (hm : 3 ≤ (A.cycle T [] i).length) :
    ∃ (n : ℕ) (d : T.Dart),
      let c := A.cycle T [] i
      let q := A.cycle T [] (i + 1)
      let E := event d (after d c)
      c ∈ (A.explore T n).holes ∧ d ∈ c ∧ A.next T (A.explore T n) = some d ∧
      q ≠ [] ∧ A.minHeight T i ≤ A.minHeight T (i + 1) ∧
      A.minHeight T (i + 1) ≤ A.minHeight T i + 1 ∧
      (A.minHeight T (i + 1) = A.minHeight T i → lowCount q ≤ lowCount c) ∧
      match E with
      | .close => False
      | .grow => meanHeight q - meanHeight c = growIncrement c.length (highCount c)
      | .split k =>
        meanHeight q - meanHeight c = splitIncrement c.length (highCount c) k ∧
        |meanHeight q - meanHeight c| ≤ ((min k (c.length - k - 1) : ℕ) : ℝ) / c.length ∧
        (4 ≤ c.length → k = c.length - 2 → A.minHeight T (i + 1) = A.minHeight T i →
          lowCount q + 1 = lowCount c) := by
  have hne : A.cycle T [] i ≠ [] := List.length_pos_iff.mp (by omega)
  obtain ⟨n, d, hc, hd, hn, hq⟩ := root_step hA hne
  refine ⟨n, d, hc, hd, hn, ?_⟩
  let c := A.cycle T [] i
  let q := A.cycle T [] (i + 1)
  change q = ((newCycles d c)[0]?).getD [] at hq
  have hevents := peelHole_perimeters d (after d c)
  rw [Twigs.length_cons_after hd] at hevents
  cases he : event d (after d c) with
  | close =>
    have hcl : after d c = [T.edge d] := by
      unfold event at he
      split at he
      · assumption
      · split at he <;> cases he
    have hcLen := Twigs.length_cons_after hd
    rw [hcl] at hcLen
    simp at hcLen
    omega
  | grow =>
    rw [he] at hevents
    have hlen : (peelHole d (after d c)).length = 1 := by
      simpa using congrArg List.length hevents
    obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp hlen
    have hqeq : q = z := by simpa [newCycles, hz] using hq
    have hqmem : q ∈ peelHole d (after d c) := by simp [hqeq, hz]
    obtain ⟨j, r, hp, hprof, hg⟩ := grow_profile_of_isLayers hA hc hd hn he hqmem
    have hqne : q ≠ [] := List.length_pos_iff.mp (by rw [hprof.length]; omega)
    have hmin : minOn T.toRootedMap q = minOn T.toRootedMap c := by
      rw [hprof.minOn (by omega), hp.minOn (by omega)]
    have hl : lowCount q = lowCount c := by
      rw [(hprof.counts (by omega)).1, (hp.counts (by omega)).1]
    exact ⟨hqne, hmin.ge, hmin.le.trans le_self_add, fun _ => hl.le,
      (hp.counts (by omega)).2 ▸ hg⟩
  | split k =>
    rw [he] at hevents
    have hlen : (peelHole d (after d c)).length = 2 := by
      simpa using congrArg List.length hevents
    have hqopt : (newCycles d c)[0]? = some q := by
      have hp : (newCycles d c).length = 2 := (newCycles_perm d c).length_eq.trans hlen
      obtain ⟨a, b, hr⟩ := List.length_eq_two.mp hp
      rw [hr]
      simpa [hr] using congrArg some hq.symm
    have hqmem := mem_newCycles.mp (List.mem_of_getElem? hqopt)
    have hr := split_minOn_lowCount hA hc hd hn he hqmem
    have hδ := split_mean_of_isLayers hA hc hd hn he hqopt
    have hqne : q ≠ [] := by
      have h : q.length ∈ (peelHole d (after d c)).map List.length :=
        List.mem_map.mpr ⟨q, hqmem, rfl⟩
      rw [hevents] at h
      simp at h
      have hk := event_split_lt he
      rw [Twigs.length_cons_after hd] at hk
      intro hqnil
      simp [hqnil] at h
      omega
    exact ⟨hqne, hr.1, hr.2.1, hr.2.2, hδ.1, hδ.2,
      fun h₄ hₖ => split_omit_one_low hA hc hd hn h₄ (hₖ ▸ he) hqopt⟩

/-- The two height counts partition each living root cycle, and at least one vertex is at the
minimum. -/
theorem root_height_counts (hA : A.IsLayers) (hne : A.cycle T [] i ≠ []) :
    highCount (A.cycle T [] i) + lowCount (A.cycle T [] i) = (A.cycle T [] i).length ∧
      0 < lowCount (A.cycle T [] i) := by
  obtain ⟨n, d, hc, hd, hn, -⟩ := root_step hA hne
  obtain ⟨j, r, hw⟩ := after_heights_of_isLayers hA hc hd hn
  have hp := profile_at_peel hd hw
  obtain ⟨hl, hh⟩ := hp.counts (by omega)
  rw [hl, hh, hp.length]
  exact ⟨rfl, by omega⟩

/-- On a living root cycle, the interpolated height is within one unit of the minimum. -/
theorem root_height_gap (hA : A.IsLayers) (hne : A.cycle T [] i ≠ []) :
    ((A.minHeight T i).toNat : ℝ) ≤ meanHeight (A.cycle T [] i) ∧
      meanHeight (A.cycle T [] i) < ((A.minHeight T i).toNat : ℝ) + 1 := by
  rw [root_meanHeight hA hne]
  have hpos : (0 : ℝ) < (A.cycle T [] i).length := by
    exact_mod_cast List.length_pos_iff.mpr hne
  obtain ⟨hs, hp⟩ := root_height_counts hA hne
  have hlt : highCount (A.cycle T [] i) < (A.cycle T [] i).length := by omega
  have hlt' : (highCount (A.cycle T [] i) : ℝ) < (A.cycle T [] i).length := by exact_mod_cast hlt
  exact ⟨le_add_of_nonneg_right (by positivity),
    add_lt_add_right ((div_lt_one hpos).mpr hlt') _⟩

/-- The locally largest cycle starts at height zero. -/
theorem root_minHeight_zero (A : PeelingAlgorithm) (T : Triangulation) : A.minHeight T 0 = 0 := by
  have hb : A.cycle T [] 0 = T.boundary := rfl
  change minOn T.toRootedMap (A.cycle T [] 0) = 0
  rw [hb]
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil T.boundary (by
    apply List.length_pos_iff.mp
    rw [length_boundary]
    exact T.perimeter_pos)
  rw [minOn_eq_of_lowest hd (fun e he => by
    rw [height_boundary T.perimeter_pos hd]
    exact Nat.zero_le _), height_boundary T.perimeter_pos hd]
  rfl

end Lemma13Geometry
end PlanarMapsGrowthFragmentations
