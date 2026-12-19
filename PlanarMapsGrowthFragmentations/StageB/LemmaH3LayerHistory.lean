/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaH3NoContact
public import PlanarMapsGrowthFragmentations.Results.BallEqLayers
public import PlanarMapsGrowthFragmentations.Layers.Intrinsic
public import PlanarMapsGrowthFragmentations.Layers.Theta
public import PlanarMapsGrowthFragmentations.Results.Proposition11

/-!
# Root balls determined by stopped layer histories

In a monogon, height is distance to the root. The revealed vertices at the
layer stopping time contain the graph ball, and state isomorphisms preserve
their cardinality.
-/

@[expose] public section

open Set MeasureTheory
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace StageB.Corollary26

open Amplification PeelingD2 WithHoles

/-- The boundary of a monogon consists of the root vertex alone. -/
theorem monogon_boundaryVertices (T : Triangulation) (hp : T.perimeter = 1) :
    T.boundaryVertices = {T.origin T.root} := by
  rw [boundaryVertices_eq T.perimeter_pos]
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    have hk : contour T.toRootedMap (k % T.perimeter) = contour T.toRootedMap k :=
      contour_mod T.perimeter_pos k
    rw [hp, Nat.mod_one] at hk
    simpa [contour] using congrArg T.origin hk.symm
  · intro hx
    exact ⟨0, hx.symm⟩

/-- Distance from the root and height agree in a monogon. -/
theorem monogon_height (T : Triangulation) (hp : T.perimeter = 1) (x : T.Vertex) :
    T.height x = T.graph.dist (T.origin T.root) x := by
  obtain ⟨y, hy, hx⟩ := exists_height_eq x
  rw [monogon_boundaryVertices T hp] at hy
  rw [hx, Set.mem_singleton_iff.mp hy, SimpleGraph.dist_comm]

/-- At the layer stopping time, all vertices in the root ball of a monogon
occur among the revealed vertices. -/
theorem rootBall_subset_theta_vertices (A : PeelingAlgorithm) (hA : A.IsLayers)
    (T : Triangulation) (hp : T.perimeter = 1) (r : ℕ) :
    vertexBall T.graph (T.origin T.root) r ⊆ (A.exploreAt T (A.theta r T)).vertices := by
  have hf := (ballEqLayers A hA T r).2.1
  intro x hx
  have hh : T.height x ≤ r := (monogon_height T hp x).trans_le hx
  by_cases hz : T.height x = 0
  · obtain ⟨d, hd, he⟩ := height_eq_zero_iff.mp hz
    exact ⟨d, by rw [WithHoles.sides, mem_ofPred_eq, hf, he]; exact Set.mem_insert _ _, hd⟩
  · obtain ⟨d, hd, hd'⟩ := exists_lower_dart
      (show T.height x = T.height x - 1 + 1 by omega)
    have hlt : T.height (T.origin (T.edge d)) < r := by
      change T.height (T.target d) < r
      omega
    refine ⟨T.face (T.edge d), ?_, ?_⟩
    · change T.leftFace (T.face (T.edge d)) ∈ (A.exploreAt T (A.theta r T)).faces
      rw [hf, leftFace_face]
      exact Or.inr ⟨T.edge d, rfl, hlt⟩
    · rw [origin_face_eq_target, RootedMap.target, T.edge_edge, hd]

/-- The layer stopping rule in a monogon reveals exactly the root-ball vertices. -/
theorem theta_vertices_eq_rootBall (A : PeelingAlgorithm) (hA : A.IsLayers)
    (T : Triangulation) (hp : T.perimeter = 1) (r : ℕ) :
    (A.exploreAt T (A.theta r T)).vertices = vertexBall T.graph (T.origin T.root) r := by
  refine Set.Subset.antisymm ?_ (rootBall_subset_theta_vertices A hA T hp r)
  have hf := (ballEqLayers A hA T r).2.1
  rintro x ⟨d, hd, rfl⟩
  change T.leftFace d ∈ (A.exploreAt T (A.theta r T)).faces at hd
  rw [hf] at hd
  change T.graph.dist (T.origin T.root) (T.origin d) ≤ r
  rw [← monogon_height T hp]
  by_cases he : T.leftFace d = T.externalFace
  · have hh : T.height (T.origin d) = 0 := height_eq_zero_iff.mpr ⟨d, rfl, he⟩
    omega
  · obtain ⟨e, he', hh⟩ := (Set.mem_insert_iff.mp hd).resolve_left he
    have hex : T.leftFace e ≠ T.externalFace := he' ▸ he
    rcases face_triangle T e d hex he'.symm with rfl | rfl | rfl
    · omega
    · rw [origin_face_eq_target]
      have h := height_origin_le (T.edge e)
      rw [RootedMap.target, T.edge_edge] at h
      change T.height (T.target e) ≤ T.height (T.origin e) + 1 at h
      omega
    · have h := height_origin_le (T.face (T.face e))
      rw [target_third hex] at h
      omega

/-- An isomorphism of reachable exploration states gives a bijection of
their revealed vertices. -/
noncomputable def historyVertexEquiv {T U : Triangulation}
    {H : WithHoles T.toRootedMap} {J : WithHoles U.toRootedMap}
    (hH : H.Reachable) (hJ : J.Reachable) (he : H.Same J) :
    H.vertices ≃ J.vertices := by
  let f := Classical.choose he
  have hf : IsIso f H J := Classical.choose_spec he
  have hR := (reachableRegions T H hH).choose_spec
  have hS := (reachableRegions U J hJ).choose_spec
  let repr (x : H.vertices) : T.Dart := x.property.choose
  have hr (x : H.vertices) : repr x ∈ H.sides ∧ T.origin (repr x) = x.val :=
    x.property.choose_spec
  let F (x : H.vertices) : J.vertices := ⟨U.origin (f (repr x)),
    ⟨f (repr x), hf.bijOn.mapsTo (hr x).1, rfl⟩⟩
  have horigin {d e : T.Dart} (hd : d ∈ H.sides) (he : e ∈ H.sides) :
      T.origin d = T.origin e ↔ U.origin (f d) = U.origin (f e) :=
    isIso_origin_eq_iff hf (valid_of_reachable hH) (valid_of_reachable hJ) hR hS hd he
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · intro x y hxy
    have hh := (horigin (hr x).1 (hr y).1).mpr (congrArg Subtype.val hxy)
    exact Subtype.ext ((hr x).2.symm.trans (hh.trans (hr y).2))
  · rintro ⟨y, d, hd, rfl⟩
    obtain ⟨d', hd', rfl⟩ := hf.bijOn.surjOn hd
    let x : H.vertices := ⟨T.origin d', ⟨d', hd', rfl⟩⟩
    exact ⟨x, Subtype.ext ((horigin (hr x).1 hd').mp (hr x).2)⟩

/-- If a reference history has sufficiently few revealed vertices, every
monogon with that stopped radius history has a small root ball. -/
theorem smallRootBall_of_same_theta {A : PeelingAlgorithm} (hA : A.IsLayers)
    {T U : Triangulation} [Finite T.Dart] (hp : U.perimeter = 1) {r s n : ℕ}
    (he : (A.explore T n).Same (A.exploreAt U (A.theta r U)))
    (hs : (A.explore T n).vertices.ncard ≤ s ^ 4) :
    U ∈ rootSmallBall r s := by
  obtain ⟨k, _, hk, _⟩ := ballState_theta reachableRegions hA U r
  have hv := historyVertexEquiv (explore_reachable A T n) (explore_reachable A U k) (hk ▸ he)
  have hc : (A.explore T n).vertices.ncard = (A.explore U k).vertices.ncard :=
    Nat.card_congr hv
  have hfin : (A.explore U k).vertices.Finite := by
    let : Finite T.Vertex := Quotient.finite _
    exact @Set.toFinite _ _ (Finite.of_equiv _ hv)
  have hb := rootBall_subset_theta_vertices A hA U hp r
  rw [hk] at hb
  exact (Set.ncard_le_ncard hb hfin).trans (hc ▸ hs)

/-- Stopping times for radius histories are available independently of the
choice of UIPT law. -/
theorem theta_isStoppingTime {A : PeelingAlgorithm} (hA : A.IsLayers) (r : ℕ) :
    IsStoppingTime A.filtration (A.theta r) := by
  obtain ⟨hθ, _, _⟩ := proposition11 A hA 1 (by decide)
  exact hθ r

end StageB.Corollary26
end PlanarMapsGrowthFragmentations
