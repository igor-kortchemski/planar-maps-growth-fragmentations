/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.Height
public import PlanarMapsGrowthFragmentations.Peeling.FillingPeel
public import PlanarMapsGrowthFragmentations.Peeling.Vertices
public import PlanarMapsGrowthFragmentations.Peeling.ReachableRegions
public import PlanarMapsGrowthFragmentations.Counting.MapIso

/-!
# Distances to the revealed vertices
-/

@[expose] public section

open Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace T2b

open PeelingD2 WithHoles Counting

private def graphHom {U T : RootedMap} {i : U.Dart → T.Dart}
    (hi : ∀ {d e : U.Dart}, U.origin d = U.origin e ↔ T.origin (i d) = T.origin (i e))
    (he : ∀ d, i (U.edge d) = T.edge (i d)) : U.graph →g T.graph where
  toFun := Quotient.lift (fun d => T.origin (i d)) fun _ _ h => hi.mp (Quotient.sound h)
  map_rel' := by
    intro x y
    refine Quotient.inductionOn₂ x y fun d e h => ?_
    change T.graph.Adj (T.origin (i d)) (T.origin (i e))
    simp only [RootedMap.graph, SimpleGraph.fromRel_adj] at h ⊢
    refine ⟨fun hne => h.1 (hi.mpr hne), ?_⟩
    have hh (a b : U.Dart) (h : ∃ f : U.Dart, U.origin f = U.origin a ∧
        U.target f = U.origin b) :
        ∃ f : T.Dart, T.origin f = T.origin (i a) ∧ T.target f = T.origin (i b) := by
      obtain ⟨f, hf, hf'⟩ := h
      exact ⟨i f, hi.mp hf, by simpa only [RootedMap.target, he] using hi.mp hf'⟩
    exact h.2.imp (hh d e) (hh e d)

private theorem edist_graphHom_le {U T : RootedMap} (f : U.graph →g T.graph) (x y : U.Vertex) :
    T.graph.edist (f x) (f y) ≤ (U.graph.dist x y : ℕ∞) := by
  obtain ⟨p, hp⟩ := (graph_reachable (T := U) x y).exists_walk_length_eq_dist
  simpa only [SimpleGraph.Walk.length_map, hp] using T.graph.edist_le (p.map f)

/-- Every unrevealed vertex is at most the height of some vertex of a filling away from the
revealed vertex set. -/
theorem exists_dist_le_filling_height {T : Triangulation} [Finite T.Dart]
    {H : WithHoles T.toRootedMap} (hR : ReachableRegions) (hH : H.Reachable)
    {x : T.Vertex} (hx : x ∉ H.vertices) :
    ∃ c ∈ H.holes, ∃ t : Triangulation, T.IsFilling c t ∧
      ∃ (v : t.Vertex) (y : T.Vertex), y ∈ H.vertices ∧
        T.graph.edist x y ≤ (t.height v : ℕ∞) := by
  obtain ⟨d, rfl⟩ := Quotient.exists_rep x
  obtain ⟨R, hr⟩ := hR T H hH
  have hv := valid_of_reachable hH
  have hd : T.leftFace d ∉ H.faces := fun h => hx ⟨d, h, rfl⟩
  obtain ⟨c, hc, hdc⟩ := (hr.cover _).mp hd
  rw [← hr.inside_eq hv.external hc] at hdc
  have henc := hr.encloses hv.external hc
  obtain ⟨t, _, ht⟩ := henc.exists_filling_of_finite
  obtain ⟨G, hG⟩ := isFilling_iff.mp ht
  let f := graphHom (hG.origin_eq_iff henc) hG.edge
  obtain ⟨e, _, he⟩ := hG.bijOn.surjOn (show d ∈ {d | T.leftFace d ∈ T.inside c} from hdc)
  obtain ⟨u, hu, hdist⟩ := exists_height_eq (t.origin e)
  obtain ⟨b, hb, hbd⟩ := hu
  have hc' : G (t.edge (t.face.symm b)) ∈ c := by
    rw [← hG.boundary]
    apply List.mem_map_of_mem
    apply (boundary_mem t.perimeter_pos _).mpr
    rw [t.edge_edge, leftFace_face_symm, hbd]
  have hbu : t.origin (t.edge (t.face.symm b)) = u := by
    change t.target (t.face.symm b) = u
    rw [← origin_face_eq_target, Equiv.apply_symm_apply, hb]
  refine ⟨c, hc, t, ht, t.origin e, f u, ?_, ?_⟩
  · have hy := hv.origin_mem_vertices hc hc'
    rw [← hbu]
    exact hy
  · have hwalk := edist_graphHom_le f (t.origin e) u
    rw [← hdist] at hwalk
    change T.graph.edist (T.origin (G e)) (f u) ≤ _ at hwalk
    rwa [he] at hwalk

/-- A common height bound on the fillings bounds the Hausdorff distance to the revealed map. -/
theorem hausdorff_le_of_fillings {T : Triangulation} [Finite T.Dart]
    {H : WithHoles T.toRootedMap} (hR : ReachableRegions) (hH : H.Reachable) {N : ℕ}
    (h : ∀ c ∈ H.holes, ∀ t : Triangulation, T.IsFilling c t → ∀ v, t.height v ≤ N) :
    T.hausdorffDist univ H.vertices ≤ (N : ℕ∞) := by
  unfold RootedMap.hausdorffDist
  apply max_le
  · refine iSup_le fun x => iSup_le fun _ => ?_
    by_cases hx : x ∈ H.vertices
    · exact iInf_le_of_le x (iInf_le_of_le hx (by simp))
    · obtain ⟨c, hc, t, ht, v, y, hy, hv⟩ := exists_dist_le_filling_height hR hH hx
      exact iInf_le_of_le y (iInf_le_of_le hy (hv.trans (by exact_mod_cast h c hc t ht v)))
  · refine iSup_le fun y => iSup_le fun _ => ?_
    exact iInf_le_of_le y (iInf_le_of_le (mem_univ y) (by simp))

private theorem height_image_le {T U : RootedMap} (e : MapIso T U) (x : T.Vertex) :
    U.height (e.vertices x) ≤ T.height x := by
  let f := graphHom (fun {d b} => by
    rw [← e.vertices_origin, ← e.vertices_origin, e.vertices.apply_eq_iff_eq]) e.edge
  have hf (x : T.Vertex) : f x = e.vertices x := Quotient.inductionOn x fun _ => rfl
  obtain ⟨y, ⟨d, rfl, hd⟩, hdist⟩ := exists_height_eq x
  have hy : e.vertices (T.origin d) ∈ U.boundaryVertices :=
    ⟨e.darts d, (e.vertices_origin d).symm, (e.external_iff d).mp hd⟩
  apply (height_le_dist hy).trans
  have hw := edist_graphHom_le f x (T.origin d)
  rw [hf, hf, ← (graph_reachable (e.vertices x) (e.vertices (T.origin d))).coe_dist_eq_edist,
    ← hdist] at hw
  exact_mod_cast hw

/-- Rooted isomorphisms preserve the existence of a vertex above a height threshold. -/
theorem height_event_iso (h : ℝ) {T U : Triangulation} (hi : T.Iso U)
    (ht : ∃ x : T.Vertex, h ≤ (T.height x : ℝ)) :
    ∃ x : U.Vertex, h ≤ (U.height x : ℝ) := by
  obtain ⟨e⟩ := iso_mapIso (Triangulation.isoSetoid.iseqv.symm hi)
  obtain ⟨x, hx⟩ := ht
  exact ⟨e.vertices.symm x, hx.trans (by
    exact_mod_cast (show T.height x ≤ U.height (e.vertices.symm x) from by
      simpa only [Equiv.apply_symm_apply] using height_image_le e (e.vertices.symm x)))⟩

/-- A Hausdorff distance of at least `h` forces a filling with a vertex of height at least
`h`. -/
theorem exists_tall_filling {T : Triangulation} [Finite T.Dart] {H : WithHoles T.toRootedMap}
    (hH : H.Reachable) {h : ℝ} (hh : 0 < h)
    (he : ENNReal.ofReal h ≤ (T.hausdorffDist univ H.vertices : ℝ≥0∞)) :
    ∃ c ∈ H.holes, ∃ t : Triangulation, T.IsFilling c t ∧
      ∃ x : t.Vertex, h ≤ (t.height x : ℝ) := by
  by_contra! hno
  let N := ⌈h⌉₊ - 1
  have hn : (N : ℝ) < h := by
    have hh' : 0 < ⌈h⌉₊ := Nat.ceil_pos.mpr hh
    exact Nat.lt_ceil.mp (by dsimp [N]; omega)
  have hH' : T.hausdorffDist univ H.vertices ≤ (N : ℕ∞) := by
    apply hausdorff_le_of_fillings reachableRegions hH
    intro c hc t ht v
    have hv := Nat.lt_ceil.mpr (hno c hc t ht v)
    dsimp [N]
    omega
  have hb : (T.hausdorffDist univ H.vertices : ℝ≥0∞) ≤ (N : ℝ≥0∞) := by
    exact_mod_cast hH'
  have hn' : ENNReal.ofReal (N : ℝ) < ENNReal.ofReal h :=
    ENNReal.ofReal_lt_ofReal_iff hh |>.mpr hn
  rw [ENNReal.ofReal_natCast] at hn'
  exact (not_le_of_gt hn') (he.trans hb)

end T2b
end PlanarMapsGrowthFragmentations
