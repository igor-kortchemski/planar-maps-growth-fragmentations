/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.AnnulusConeDisk
public import PlanarMapsGrowthFragmentations.StageB.LemmaH3LayerHistory

/-!
# Distances before reaching the coned boundary

The added edges run from the old outer boundary to the apex. A walk from the
inner root that stays within the distance to the outer boundary uses only
old edges.
-/

@[expose] public section

open Set

namespace PlanarMapsGrowthFragmentations
namespace StageB.Corollary26.Annulus

open AnnulusCone Amplification

variable (A : Annulus)

/-- The old endpoints of a cone edge are the endpoints of the original dart. -/
theorem coneVertex_target (d : A.Dart) :
    A.coneVertex (A.target d) = A.coneDisk.target (old A.coneBase d) := rfl

theorem cone_spoke_origin (d : Rim A.coneBase) :
    A.coneDisk.origin (spoke A.coneBase d) = A.coneVertex (A.origin d.val) :=
  Quotient.sound (cone_vertex_spoke_old A.coneBase d)

theorem cone_centre_not_mem_range (d : Rim A.coneBase) :
    A.coneDisk.origin (centre A.coneBase d) ∉ Set.range A.coneVertex := by
  rintro ⟨x, hx⟩
  refine Quotient.inductionOn x (fun e he => ?_) hx
  exact cone_vertex_not_centre _ _ _ (Quotient.exact he)

/-- From an old vertex off the outer boundary, an edge of the disk is an old edge. -/
theorem cone_adj_of_not_boundary {x : A.Vertex} {y : A.coneDisk.Vertex}
    (hx : x ∉ A.boundaryVertices) (h : A.coneDisk.graph.Adj (A.coneVertex x) y) :
    ∃ z, A.graph.Adj x z ∧ A.coneVertex z = y := by
  have hh : ∃ d : A.ConeDart, A.coneDisk.origin d = A.coneVertex x ∧
      A.coneDisk.target d = y := by
    rw [RootedMap.graph, SimpleGraph.fromRel_adj] at h
    obtain ⟨_, hd | hd⟩ := h
    · exact hd
    · obtain ⟨d,hd,he⟩ := hd
      exact ⟨A.coneDisk.edge d, he, by simpa only [RootedMap.target, A.coneDisk.edge_edge] using hd⟩
  obtain ⟨(d | d) | d, hd, he⟩ := hh
  · change A.coneDisk.origin (old A.coneBase d) = _ at hd
    change A.coneDisk.target (old A.coneBase d) = _ at he
    rw [← A.coneVertex_origin] at hd
    rw [← A.coneVertex_target] at he
    refine ⟨A.target d, ?_, he⟩
    rw [RootedMap.graph, SimpleGraph.fromRel_adj]
    exact ⟨fun hh => h.ne (by rw [← he, hh]), Or.inl ⟨d, A.coneVertex.injective hd, rfl⟩⟩
  · change A.coneDisk.origin (spoke A.coneBase d) = _ at hd
    rw [A.cone_spoke_origin] at hd
    exact False.elim (hx ⟨d.val, A.coneVertex.injective hd,
      (A.coneBase_hole _).mp d.property⟩)
  · change A.coneDisk.origin (centre A.coneBase d) = _ at hd
    exact False.elim (A.cone_centre_not_mem_range d ⟨x, hd.symm⟩)

/-- An ordinary walk in the annulus also exists in the coned disk. -/
noncomputable def coneGraphHom : A.graph →g A.coneDisk.graph where
  toFun := A.coneVertex
  map_rel' := by
    intro x y h
    rw [RootedMap.graph, SimpleGraph.fromRel_adj] at h
    obtain ⟨hne, h | h⟩ := h
    all_goals
      obtain ⟨d, hd, he⟩ := h
      rw [RootedMap.graph, SimpleGraph.fromRel_adj]
      refine ⟨fun hh => hne (A.coneVertex.injective hh), ?_⟩
    · exact Or.inl ⟨old A.coneBase d,
        (A.coneVertex_origin d).symm.trans (congrArg A.coneVertex hd),
        (A.coneVertex_target d).symm.trans (congrArg A.coneVertex he)⟩
    · exact Or.inr ⟨old A.coneBase d,
        (A.coneVertex_origin d).symm.trans (congrArg A.coneVertex hd),
        (A.coneVertex_target d).symm.trans (congrArg A.coneVertex he)⟩

private theorem cone_walk_recovers {x : A.Vertex} {y : A.coneDisk.Vertex}
    (w : A.coneDisk.graph.Walk (A.coneVertex x) y)
    (h : ∀ z ∈ A.boundaryVertices, w.length ≤ A.graph.dist x z) :
    ∃ z, A.coneVertex z = y ∧ A.graph.dist x z ≤ w.length := by
  generalize he : A.coneVertex x = v at w
  induction w generalizing x with
  | nil => exact ⟨x, he, by simp⟩
  | @cons v u t ha w ih =>
    subst v
    have Hx : x ∉ A.boundaryVertices := by
      intro hx
      have hh := h x hx
      simp at hh
    obtain ⟨x', hadj, he⟩ := A.cone_adj_of_not_boundary Hx ha
    have hh (z : A.Vertex) (hz : z ∈ A.boundaryVertices) :
        w.length ≤ A.graph.dist x' z := by
      have htri := hadj.reachable.dist_triangle_left z
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at htri
      have hbound := h z hz
      simp only [SimpleGraph.Walk.length_cons] at hbound
      omega
    obtain ⟨z, hz, hl⟩ := ih he hh
    refine ⟨z, hz, ?_⟩
    have htri := hadj.reachable.dist_triangle_left z
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at htri
    rw [SimpleGraph.Walk.length_cons]
    omega

/-- Before any shortcut via the apex is possible, the root ball is exactly the
image of the root ball in the original annulus. -/
theorem cone_rootBall_eq {r : ℕ}
    (h : ∀ z ∈ A.boundaryVertices, r ≤ A.graph.dist (A.origin A.innerRoot) z) :
    vertexBall A.coneDisk.graph (A.coneDisk.origin A.coneDisk.root) r =
      A.coneVertex '' vertexBall A.graph (A.origin A.innerRoot) r := by
  rw [← A.coneVertex_root]
  ext y
  constructor
  · intro hy
    obtain ⟨w, hw⟩ :=
      (PeelingD2.graph_reachable (A.coneVertex (A.origin A.innerRoot)) y).exists_walk_length_eq_dist
    have hl : w.length ≤ r := hw.trans_le hy
    obtain ⟨z, hz, hz'⟩ := A.cone_walk_recovers w (fun z hz => hl.trans (h z hz))
    exact ⟨z, hz'.trans hl, hz⟩
  · rintro ⟨z, hz, rfl⟩
    change A.coneDisk.graph.dist (A.coneVertex (A.origin A.innerRoot)) (A.coneVertex z) ≤ r
    obtain ⟨w, hw⟩ :=
      (PeelingD2.graph_reachable (A.origin A.innerRoot) z).exists_walk_length_eq_dist
    exact (SimpleGraph.dist_le (w.map A.coneGraphHom)).trans
      (by rw [SimpleGraph.Walk.length_map, hw]; exact hz)

end StageB.Corollary26.Annulus
end PlanarMapsGrowthFragmentations
