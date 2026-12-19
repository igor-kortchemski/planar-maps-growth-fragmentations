/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition3FiniteStep
public import PlanarMapsGrowthFragmentations.Peeling.ReachableRegions

/-!
# Synchronizing a peel in a common ordinary filling

Selecting a hole with a common rooted filling exposes the same event in
both prefixes, even when their other fillings differ.
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus

open PeelingD2 WithHoles

/-- Two isomorphic explored states remain isomorphic after peeling a
corresponding dart in a hole with the same rooted filling. -/
theorem same_explore_succ_of_common_filling
    (P : PeelingAlgorithm) {T U : Triangulation} (n : ℕ) {f : T.Dart → U.Dart}
    (hf : IsIso f (P.explore T n) (P.explore U n))
    {c : List T.Dart} (hc : c ∈ (P.explore T n).holes)
    {i : ℕ} (hi : i < c.length) (hn : P.next T (P.explore T n) = some c[i])
    {s : Triangulation} (hT : T.IsFilling c s) (hU : U.IsFilling (c.map (across f)) s) :
    (P.explore T (n + 1)).Same (P.explore U (n + 1)) := by
  let H := P.explore T n
  let J := P.explore U n
  let c' := c.map (across f)
  let d := c[i]
  have hrH := explore_reachable P T n
  have hrJ := explore_reachable P U n
  have hc' : c' ∈ J.holes := mapped_hole_mem hf hc
  obtain ⟨R, hR⟩ := reachableRegions T H hrH
  obtain ⟨S, hS⟩ := reachableRegions U J hrJ
  have hE := hR.encloses (valid_of_reachable hrH).external hc
  have hE' := hS.encloses (valid_of_reachable hrJ).external hc'
  obtain ⟨G, hG⟩ := isFilling_iff.mp hT
  obtain ⟨F, hF⟩ := isFilling_iff.mp hU
  have hi' : i < c'.length := by simpa [c'] using hi
  have hmap : c'[i] = across f d := List.getElem_map ..
  have hcontour : contour s.toRootedMap i ∈ s.boundary :=
    (mem_boundary_iff s.perimeter_pos).mpr ⟨i, rfl⟩
  have h₁ := (hG.peelHole_eq hE hcontour).1
  have h₂ := (hF.peelHole_eq hE' hcontour).1
  rw [hG.contour_apply hi] at h₁
  rw [hF.contour_apply hi', hmap] at h₂
  have hn' : P.next U J = some (across f d) := by
    rw [P.next_eq T U _ _ f hrH hrJ hf, hn]
    rfl
  rw [Proposition3Finite.explore_succ_of_next P T n hn,
    Proposition3Finite.explore_succ_of_next P U n hn']
  exact (same_peel_iff_event reachableRegions hrH hrJ hf hc (List.getElem_mem hi)).mpr
    (h₁.trans h₂.symm)

end PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus
