/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaH3ConeHistory
public import PlanarMapsGrowthFragmentations.Peeling.Vertices

/-!
# Distance of the first outer vertex seen by layers

In the coned disk, an exploration that first encounters the old outer
boundary before the radius cutoff encounters it at its minimum annular
distance from the inner root.
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace StageB.Corollary26.Annulus

open AnnulusCone Amplification PeelingD2 WithHoles

private theorem explore_vertices_mono (B : PeelingAlgorithm) (T : Triangulation) :
    Monotone fun n => (B.explore T n).vertices := by
  intro i j hij x
  rintro ⟨d, hd, rfl⟩
  exact ⟨d, explore_sides_mono B T hij hd, rfl⟩

/-- The stopped history has no outer vertex precisely when the original
outer boundary is beyond the annular root-ball radius. -/
theorem avoids_outer_iff (A : Annulus) (B : PeelingAlgorithm) (hB : B.IsLayers)
    (h₁ : A.innerPerimeter = 1) (r : ℕ) :
    (∀ x ∈ A.boundaryVertices,
      A.coneVertex x ∉ (B.exploreAt A.coneDisk (B.theta r A.coneDisk)).vertices) ↔
      ∀ x ∈ A.boundaryVertices, r < A.graph.dist (A.origin A.innerRoot) x := by
  constructor
  · intro hn x hx
    by_contra! h
    apply hn x hx
    apply rootBall_subset_theta_vertices B hB _ (A.coneDisk_perimeter.trans h₁)
    change A.coneDisk.graph.dist (A.coneDisk.origin A.coneDisk.root) (A.coneVertex x) ≤ r
    rw [← A.coneVertex_root]
    obtain ⟨w, hw⟩ :=
      (graph_reachable (A.origin A.innerRoot) x).exists_walk_length_eq_dist
    exact (SimpleGraph.dist_le (w.map A.coneGraphHom)).trans
      (by rw [SimpleGraph.Walk.length_map, hw]; exact h)
  · intro h x hx
    rw [A.coneHistory_vertices B hB h₁ fun y hy => (h y hy).le]
    rintro ⟨y, hy, he⟩
    obtain rfl := A.coneVertex.injective he
    exact (h _ hx).not_ge hy

/-- A first outer vertex revealed by the radius cutoff has original annular
distance at most that radius. In fact it attains the minimum outer distance. -/
theorem first_touch_dist (A : Annulus) (B : PeelingAlgorithm) (hB : B.IsLayers)
    (h₁ : A.innerPerimeter = 1) {r n : ℕ} (hn : (n : WithTop ℕ) < B.theta r A.coneDisk)
    {x : A.Vertex} (hx : x ∈ A.boundaryVertices)
    (hnew : A.coneVertex x ∈ (B.explore A.coneDisk (n + 1)).vertices)
    (hold : ∀ z ∈ A.boundaryVertices, A.coneVertex z ∉ (B.explore A.coneDisk n).vertices) :
    A.graph.dist (A.origin A.innerRoot) x ≤ r ∧
      ∀ z ∈ A.boundaryVertices,
        A.graph.dist (A.origin A.innerRoot) x ≤ A.graph.dist (A.origin A.innerRoot) z := by
  have : Finite A.Vertex := Quotient.finite _
  let f := A.graph.dist (A.origin A.innerRoot)
  obtain ⟨y, hy, hmin⟩ := Set.exists_min_image A.boundaryVertices f (Set.toFinite _) ⟨x, hx⟩
  let m := f y
  have hlen : m ≤ r := by
    by_contra! h
    obtain ⟨k, hk, hs, _⟩ := ballState_theta reachableRegions hB A.coneDisk r
    rw [hk] at hn
    have hnk : n + 1 ≤ k := WithTop.coe_lt_coe.mp hn
    have hx' := explore_vertices_mono B A.coneDisk hnk hnew
    change A.coneVertex x ∈ (B.explore A.coneDisk k).vertices at hx'
    rw [← hs, A.coneHistory_vertices B hB h₁ (fun z hz => h.le.trans (hmin z hz))] at hx'
    obtain ⟨z, hz, he⟩ := hx'
    obtain rfl := A.coneVertex.injective he
    exact h.not_ge ((hmin _ hx).trans hz)
  obtain ⟨k, _, hs, _⟩ := ballState_theta reachableRegions hB A.coneDisk m
  have hmk : n < k := by
    by_contra! hkn
    apply hold y hy
    apply explore_vertices_mono B A.coneDisk hkn
    change A.coneVertex y ∈ (B.explore A.coneDisk k).vertices
    rw [← hs, A.coneHistory_vertices B hB h₁ hmin]
    exact ⟨y, show f y ≤ f y from le_rfl, rfl⟩
  have hx' := explore_vertices_mono B A.coneDisk hmk hnew
  change A.coneVertex x ∈ (B.explore A.coneDisk k).vertices at hx'
  rw [← hs, A.coneHistory_vertices B hB h₁ hmin] at hx'
  obtain ⟨z, hz, he⟩ := hx'
  obtain rfl := A.coneVertex.injective he
  exact ⟨hz.trans hlen, fun z hz' => hz.trans (hmin z hz')⟩

/-- The first outer vertex is the third vertex of the next peeled triangle. -/
theorem first_touch_eq_third (A : Annulus) (B : PeelingAlgorithm)
    {n : ℕ} {d : A.coneDisk.Dart} (hd : B.next A.coneDisk (B.explore A.coneDisk n) = some d)
    {x : A.Vertex} (hnew : A.coneVertex x ∈ (B.explore A.coneDisk (n + 1)).vertices)
    (hold : A.coneVertex x ∉ (B.explore A.coneDisk n).vertices) :
    A.coneVertex x = A.coneDisk.origin (A.coneDisk.face (A.coneDisk.face d)) := by
  obtain ⟨c, hc, hdc⟩ := B.mem_hole _ _ _ hd
  rw [explore_succ_of_some hd, vertices_peel (valid_of_reachable
    (explore_reachable B A.coneDisk n)) hc hdc] at hnew
  exact (Set.mem_insert_iff.mp hnew).resolve_right hold

/-- The first outer vertex is exposed by an original annular triangle.
The notation uses the dart of the annulus corresponding to the chosen hole dart. -/
theorem first_touch_old_triangle (A : Annulus) (B : PeelingAlgorithm)
    {n : ℕ} {d : A.coneDisk.Dart} (hd : B.next A.coneDisk (B.explore A.coneDisk n) = some d)
    {x : A.Vertex} (hx : x ∈ A.boundaryVertices)
    (hnew : A.coneVertex x ∈ (B.explore A.coneDisk (n + 1)).vertices)
    (hold : ∀ z ∈ A.boundaryVertices, A.coneVertex z ∉ (B.explore A.coneDisk n).vertices) :
    ∃ a : A.Dart, d = old A.coneBase a ∧ A.leftFace a ≠ A.externalFace ∧
      A.origin (A.face (A.face a)) = x := by
  obtain ⟨c, hc, hdc⟩ := B.mem_hole _ _ _ hd
  let T := A.coneDisk
  let H := B.explore T n
  have hv : Valid H := valid_of_reachable (explore_reachable B T n)
  have hsp (u : Rim A.coneBase) : T.origin (spoke A.coneBase u) ∉ H.vertices := by
    change A.coneDisk.origin (spoke A.coneBase u) ∉ H.vertices
    rw [A.cone_spoke_origin]
    exact hold _ ⟨u.val, rfl, (A.coneBase_hole _).mp u.property⟩
  have hdold : d ∈ Set.range (old A.coneBase) := by
    have casesDart (j : A.ConeDart) : (∃ a, j = old A.coneBase a) ∨
        (∃ a, j = spoke A.coneBase a) ∨ ∃ a, j = centre A.coneBase a := by
      rcases j with (a | a) | a
      · exact Or.inl ⟨a, rfl⟩
      · exact Or.inr (Or.inl ⟨a, rfl⟩)
      · exact Or.inr (Or.inr ⟨a, rfl⟩)
    obtain ⟨a, rfl⟩ | (⟨a, rfl⟩ | ⟨a, rfl⟩) := casesDart d
    · exact ⟨a, rfl⟩
    · exact False.elim (hsp a (hv.origin_mem_vertices hc hdc))
    · exact False.elim (hsp a ⟨spoke A.coneBase a, hv.right_side c hc _ hdc, rfl⟩)
  obtain ⟨a, rfl⟩ := hdold
  have ha : A.leftFace a ≠ A.externalFace := by
    intro he
    exact hold _ ⟨a, rfl, he⟩ ((A.coneVertex_origin a).symm ▸ hv.origin_mem_vertices hc hdc)
  have ht (b : A.Dart) (hb : A.leftFace b ≠ A.externalFace) :
      T.face (old A.coneBase b) = old A.coneBase (A.face b) := by
    change (cone A.coneBase).face (old A.coneBase b) = _
    rw [cone_face_old, dite_eq_right (mt (A.coneBase_hole b).mp hb)]
    rfl
  have he := A.first_touch_eq_third B hd hnew (hold x hx)
  rw [ht a ha, ht (A.face a) (by rwa [leftFace_face]), ← A.coneVertex_origin] at he
  exact ⟨a, rfl, ha, (A.coneVertex.injective he).symm⟩

end StageB.Corollary26.Annulus
end PlanarMapsGrowthFragmentations
