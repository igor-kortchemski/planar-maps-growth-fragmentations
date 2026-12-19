/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Peeling.Filling
public import PlanarMapsGrowthFragmentations.Peeling.RegionsExist
public import PlanarMapsGrowthFragmentations.Counting.RootStepClose

/-!
# Geometry for the finite law in Proposition 3
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace Proposition3Finite

open PeelingD2 WithHoles Counting

/-- The initial unexplored hole is filled by the map itself. -/
theorem isFilling_boundary (T : Triangulation) : T.IsFilling T.boundary T := by
  obtain ⟨R, hr⟩ := isRegions_start T
  have hc : T.boundary ∈ (start T.toRootedMap).holes := List.mem_cons_self
  have he : T.externalFace ∈ (start T.toRootedMap).faces := rfl
  have hi : T.inside T.boundary = {F | F ≠ T.externalFace} := by
    rw [hr.inside_eq he hc]
    ext F
    constructor
    · intro h hF
      exact ((hr.cover F).mpr ⟨_, hc, h⟩) (hF ▸ he)
    · intro h
      obtain ⟨c, hc', hm⟩ := (hr.cover F).mp (by simpa [start] using h)
      have : c = T.boundary := List.mem_singleton.mp hc'
      simpa only [this] using hm
  refine ⟨id, List.map_id _, ?_, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩
  rw [hi]
  exact Set.bijOn_id _

/-- The external face carries no inner vertices at the start. -/
theorem innerVertices_start (T : RootedMap) : (start T).innerVertices = 0 := by
  have he : (start T).vertices = T.boundaryVertices := by
    ext x
    change (∃ d, T.leftFace d ∈ ({T.externalFace} : Set T.Face) ∧ T.origin d = x) ↔ _
    simp only [Set.mem_singleton_iff, RootedMap.boundaryVertices, Set.mem_ofPred_eq]
    exact exists_congr fun _ => and_comm
  simp [WithHoles.innerVertices, he]

/-- Initial states are isomorphic exactly when their boundary lengths coincide. -/
theorem start_same_iff (T U : Triangulation) :
    (start T.toRootedMap).Same (start U.toRootedMap) ↔ T.perimeter = U.perimeter := by
  constructor
  · intro h
    simpa [start, length_boundary] using same_perimeters h
  · intro hp
    let a (k : ℕ) := T.edge (contour T.toRootedMap k)
    let b (k : ℕ) := U.edge (contour U.toRootedMap k)
    have ha {i j : ℕ} : a i = a j ↔ i % T.perimeter = j % T.perimeter :=
      (T.edge.apply_eq_iff_eq).trans (contour_eq_iff T.perimeter_pos)
    have hb {i j : ℕ} : b i = b j ↔ i % T.perimeter = j % T.perimeter := by
      rw [hp]
      exact (U.edge.apply_eq_iff_eq).trans (contour_eq_iff U.perimeter_pos)
    have hT (d : T.Dart) : d ∈ (start T.toRootedMap).sides ↔ ∃ k, d = a k :=
      (external_iff_contour T.perimeter_pos)
    have hU (d : U.Dart) : d ∈ (start U.toRootedMap).sides ↔ ∃ k, d = b k :=
      (external_iff_contour U.perimeter_pos)
    let f (d : T.Dart) := if h : d ∈ (start T.toRootedMap).sides
      then b (Classical.choose ((hT d).mp h)) else U.edge U.root
    have hf (k : ℕ) : f (a k) = b k := by
      have hm := (hT (a k)).mpr ⟨k, rfl⟩
      simp only [f, dite_eq_left hm]
      exact hb.mpr (ha.mp (Classical.choose_spec ((hT (a k)).mp hm)).symm)
    refine ⟨f, ⟨⟨?_, ?_, ?_⟩, hf 0, ?_, ?_, ?_⟩⟩
    · intro d hd
      obtain ⟨k, rfl⟩ := (hT d).mp hd
      rw [hf]
      exact (hU _).mpr ⟨k, rfl⟩
    · intro d hd e he h
      obtain ⟨k, rfl⟩ := (hT d).mp hd
      obtain ⟨j, rfl⟩ := (hT e).mp he
      rw [hf, hf] at h
      exact ha.mpr (hb.mp h)
    · intro d hd
      obtain ⟨k, rfl⟩ := (hU d).mp hd
      exact ⟨a k, (hT _).mpr ⟨k, rfl⟩, hf k⟩
    · intro d hd
      obtain ⟨k, rfl⟩ := (hT d).mp hd
      change f (T.face (T.edge (contour _ k))) = _
      rw [face_edge_contour_eq T.perimeter_pos]
      change f (a (k + T.perimeter - 1)) = U.face (f (a k))
      rw [hf, hf]
      exact hp.symm ▸ (face_edge_contour_eq U.perimeter_pos k).symm
    · intro d hd hn
      exact (hn T.boundary List.mem_cons_self
        ((boundary_mem T.perimeter_pos _).mpr (by simpa [T.edge_edge, start, sides] using hd))).elim
    · change [U.boundary] = [T.boundary.map (across f)]
      congr 1
      apply List.ext_getElem
      · simp [length_boundary, hp]
      · intro k hk hk'
        rw [List.getElem_map, getElem_boundary, getElem_boundary]
        simp only [across]
        change _ = U.edge (f (a k))
        rw [hf, U.edge_edge]

end Proposition3Finite
end PlanarMapsGrowthFragmentations
