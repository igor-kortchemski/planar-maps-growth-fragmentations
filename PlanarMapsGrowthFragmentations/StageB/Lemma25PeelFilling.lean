/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Peeling.FillingPeel
public import PlanarMapsGrowthFragmentations.Peeling.FillingVolume
public import PlanarMapsGrowthFragmentations.Peeling.ReachableRegions
public import PlanarMapsGrowthFragmentations.Proofs.Proposition3FiniteGeometry

/-!
# Continuing a peeling exploration inside a fresh filling
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

open PeelingD2 WithHoles

/-- An arbitrary reachable peel inside a filling agrees with the ambient peel
at the image dart, including when a trivial hole closes. -/
theorem peelHole_inside_filling {T t : Triangulation} {c : List T.Dart} {G : t.Dart → T.Dart}
    (hG : FillingMap c t G) (hc : Encloses T.toRootedMap c)
    {H : WithHoles t.toRootedMap} (hH : H.Reachable)
    {q : List t.Dart} (hq : q ∈ H.holes) {d : t.Dart} (hd : d ∈ q) :
    event (G d) (after (G d) (q.map G)) = event d (after d q) ∧
      peelHole (G d) (after (G d) (q.map G)) = (peelHole d (after d q)).map (List.map G) := by
  have hinj := hG.injective hc
  rw [after_map_of_injective hinj]
  apply peelHole_map_of_injective hinj hG.edge (fun x y => hG.origin_eq_iff hc)
  intro hnc
  have hei : t.leftFace d ≠ t.externalFace := by
    intro he
    apply hnc
    apply (after_eq_iff_mem_sides hH hq hd).mpr
    change t.leftFace d ∈ H.faces
    rw [he]
    exact (valid_of_reachable hH).external
  have hf := hG.face d hei
  exact ⟨hf, by rw [hG.face _ (by rwa [leftFace_face]), hf]⟩

/-- Continuing to explore within an original filling replaces exactly its block
of holes and contributes the same number of newly revealed internal vertices. -/
theorem peel_inside_filling_block {T t : Triangulation} {c : List T.Dart}
    {G : t.Dart → T.Dart} (hG : FillingMap c t G) (hc : Encloses T.toRootedMap c)
    {H : WithHoles t.toRootedMap} {J : WithHoles T.toRootedMap}
    (hH : H.Reachable) (hJ : J.Reachable)
    {L R : List (List T.Dart)} (hblock : J.holes = L ++ H.holes.map (List.map G) ++ R)
    {q : List t.Dart} (hq : q ∈ H.holes) {d : t.Dart} (hd : d ∈ q) :
    (J.peel (G d)).holes = L ++ (H.peel d).holes.map (List.map G) ++ R ∧
      (J.peel (G d)).innerVertices + H.innerVertices =
        J.innerVertices + (H.peel d).innerVertices := by
  obtain ⟨a, b, hab⟩ := List.append_of_mem hq
  have he := peelHole_inside_filling hG hc hH hq hd
  have hf : J.holes = (L ++ a.map (List.map G)) ++
      q.map G :: (b.map (List.map G) ++ R) := by
    simp [hblock, hab, List.append_assoc]
  have hqJ : q.map G ∈ J.holes :=
    hf ▸ List.mem_append_right _ List.mem_cons_self
  have hdJ : G d ∈ q.map G := List.mem_map_of_mem hd
  constructor
  · obtain ⟨F, hF⟩ := reachableRegions T J hJ
    obtain ⟨E, hE⟩ := reachableRegions t H hH
    rw [peel_holes_append hF hf hdJ, peel_holes_append hE hab hd, he.2]
    simp only [List.map_append, List.append_assoc]
  · rw [innerVertices_peel hJ hqJ hdJ, innerVertices_peel hH hq hd, he.1]
    omega

/-- Completely exposing a finite filling discovers all of its internal vertices. -/
theorem innerVertices_of_no_holes {T : Triangulation} [Finite T.Dart]
    {H : WithHoles T.toRootedMap} (hH : H.Reachable) (h : H.holes = []) :
    H.innerVertices = T.innerVertices := by
  obtain ⟨R, hR⟩ := reachableRegions T H hH
  have he := innerVertices_eq_add_sum hR (valid_of_reachable hH)
  simpa [h] using he.symm

/-- Revealing a whole daughter inside the ambient map adds exactly the daughter's
internal volume. The other holes are kept as the two fixed lists around its block. -/
theorem volume_after_exploring_filling {T t : Triangulation} [Finite t.Dart]
    {c : List T.Dart} {G : t.Dart → T.Dart} (hG : FillingMap c t G)
    (hc : Encloses T.toRootedMap c)
    (H : ℕ → WithHoles t.toRootedMap) (J : ℕ → WithHoles T.toRootedMap)
    (hH : ∀ i, (H i).Reachable) (hJ : ∀ i, (J i).Reachable)
    (hstart : H 0 = start t.toRootedMap)
    {L R : List (List T.Dart)} (hblock : (J 0).holes = L ++ c :: R)
    {n : ℕ} (hsteps : ∀ i < n, ∃ q ∈ (H i).holes, ∃ d ∈ q,
      H (i + 1) = (H i).peel d ∧ J (i + 1) = (J i).peel (G d))
    (hcomplete : (H n).holes = []) :
    (J n).holes = L ++ R ∧ (J n).innerVertices = (J 0).innerVertices + t.innerVertices := by
  have htrace (j : ℕ) (hj : j ≤ n) :
      (J j).holes = L ++ (H j).holes.map (List.map G) ++ R ∧
        (J j).innerVertices = (J 0).innerVertices + (H j).innerVertices := by
    induction j with
    | zero =>
      rw [hstart, start, List.map_singleton, hG.boundary]
      refine ⟨?_, ?_⟩
      · simpa [List.append_assoc] using hblock
      · change (J 0).innerVertices = (J 0).innerVertices + (start t.toRootedMap).innerVertices
        rw [Proposition3Finite.innerVertices_start, add_zero]
    | succ j ih =>
      obtain ⟨ha, hb⟩ := ih (by omega)
      obtain ⟨q, hq, d, hd, he, hf⟩ := hsteps j (by omega)
      obtain ⟨hholes, hvol⟩ := peel_inside_filling_block hG hc (hH j) (hJ j) ha hq hd
      rw [he, hf]
      exact ⟨hholes, by omega⟩
  obtain ⟨ha, hb⟩ := htrace n le_rfl
  rw [hcomplete, List.map_nil, List.append_nil] at ha
  exact ⟨ha, hb.trans (congrArg ((J 0).innerVertices + ·)
    (innerVertices_of_no_holes (hH n) hcomplete))⟩

end Lemma25Node
end PlanarMapsGrowthFragmentations
