/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Defs.Layers
public import PlanarMapsGrowthFragmentations.Peeling.FillingExists
public import PlanarMapsGrowthFragmentations.Uipt.AgreeUpTo

/-!
# Heights of the vertices

The height of a vertex is its distance to the boundary. Heights vary by at most one along an edge,
a vertex of positive height has a lower neighbour, and the balls are finite. A vertex strictly
inside a cycle is higher than the lowest vertex of the cycle (`Encloses.height_interior`).
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace PeelingD2

variable {T : RootedMap}

/-! ## Heights along the edges -/

theorem boundaryVertices_nonempty (T : RootedMap) : T.boundaryVertices.Nonempty :=
  ⟨_, T.edge T.root, rfl, rfl⟩

theorem graph_reachable (x y : T.Vertex) : T.graph.Reachable x y := by
  obtain ⟨d⟩ := x
  obtain ⟨e⟩ := y
  exact (UIPT.reachable_origin T d).symm.trans (UIPT.reachable_origin T e)

/-- The height is attained at a vertex of the boundary. -/
theorem exists_height_eq (x : T.Vertex) :
    ∃ y ∈ T.boundaryVertices, T.height x = T.graph.dist x y := by
  have : Nonempty T.boundaryVertices := (boundaryVertices_nonempty T).to_subtype
  obtain ⟨y, hy⟩ := Nat.sInf_mem
    (Set.range_nonempty fun y : T.boundaryVertices => T.graph.dist x y)
  exact ⟨y, y.2, hy.symm⟩

theorem height_le_dist {x y : T.Vertex} (hy : y ∈ T.boundaryVertices) :
    T.height x ≤ T.graph.dist x y :=
  Nat.sInf_le ⟨⟨y, hy⟩, rfl⟩

theorem height_eq_zero_iff {x : T.Vertex} : T.height x = 0 ↔ x ∈ T.boundaryVertices := by
  constructor
  · intro h
    obtain ⟨y, hy, he⟩ := exists_height_eq x
    rw [h] at he
    exact ((graph_reachable x y).dist_eq_zero_iff.mp he.symm) ▸ hy
  · intro h
    simpa using height_le_dist (x := x) h

/-- The height is a 1-Lipschitz function. -/
theorem height_le_add_dist (x y : T.Vertex) : T.height x ≤ T.height y + T.graph.dist x y := by
  obtain ⟨z, hz, he⟩ := exists_height_eq y
  have h := (graph_reachable x y).dist_triangle_left z
  have h' := height_le_dist (x := x) hz
  omega

theorem height_origin_le (d : T.Dart) : T.height (T.origin d) ≤ T.height (T.target d) + 1 :=
  (height_le_add_dist _ _).trans (Nat.add_le_add_left (UIPT.graph_dist_edge T d) _)

theorem height_target_le (d : T.Dart) : T.height (T.target d) ≤ T.height (T.origin d) + 1 := by
  have h := height_origin_le (T.edge d)
  rwa [show T.target (T.edge d) = T.origin d from congrArg T.origin (T.edge_edge d)] at h

/-- A vertex of height `k + 1` has a neighbour of height `k`. -/
theorem exists_lower_dart {x : T.Vertex} {k : ℕ} (hx : T.height x = k + 1) :
    ∃ d : T.Dart, T.origin d = x ∧ T.height (T.target d) = k := by
  obtain ⟨y, hy, he⟩ := exists_height_eq x
  obtain ⟨w, hw⟩ := (graph_reachable x y).exists_walk_length_eq_dist
  cases w with
  | nil =>
    rw [SimpleGraph.Walk.length_nil] at hw
    omega
  | cons hadj w =>
    obtain ⟨d, hd, hd'⟩ := UIPT.BallIso.adj_darts hadj
    refine ⟨d, hd, ?_⟩
    have h₁ : T.height (T.target d) ≤ w.length :=
      (height_le_dist hy).trans ((congrArg (T.graph.dist · y) hd').le.trans
        (SimpleGraph.dist_le w))
    have h₂ := height_origin_le d
    rw [hd, hx] at h₂
    rw [SimpleGraph.Walk.length_cons] at hw
    omega

/-- The boundary has height zero. -/
theorem height_boundary (hp : 0 < T.perimeter) {d : T.Dart} (hd : d ∈ T.boundary) :
    T.height (T.origin d) = 0 := by
  rw [height_eq_zero_iff]
  refine ⟨T.face (T.edge d), ?_, ?_⟩
  · rw [← vertex_eq_face_edge, origin_vertex_step]
  · rw [leftFace_face]
    exact (boundary_mem hp d).mp hd

/-! ## The balls are finite -/

private theorem finite_darts_of_vertices {V : Set T.Vertex} (hV : V.Finite) :
    {d : T.Dart | T.origin d ∈ V}.Finite := by
  have h : {d : T.Dart | T.origin d ∈ V} = ⋃ x ∈ V, {d | T.origin d = x} := by
    ext d
    simp
  rw [h]
  refine hV.biUnion fun x _ => ?_
  obtain ⟨a⟩ := x
  exact (T.locallyFinite a).subset fun d hd => Quotient.exact (Eq.symm hd)

theorem finite_height_le (hp : 0 < T.perimeter) (r : ℕ) : {x | T.height x ≤ r}.Finite := by
  induction r with
  | zero =>
    have hfin : {d : T.Dart | T.leftFace d = T.externalFace}.Finite :=
      Set.finite_of_ncard_ne_zero hp.ne'
    refine (hfin.image T.origin).subset fun x hx => ?_
    obtain ⟨d, hd, hd'⟩ := height_eq_zero_iff.mp (Nat.le_zero.mp hx)
    exact ⟨d, hd', hd⟩
  | succ r ih =>
    refine (ih.union ((finite_darts_of_vertices ih).image T.target)).subset fun x hx => ?_
    rcases Nat.le_succ_iff.mp (show T.height x ≤ r + 1 from hx) with h | h
    · exact Or.inl h
    · obtain ⟨d, hd, hd'⟩ := exists_lower_dart h
      refine Or.inr ⟨T.edge d, ?_, ?_⟩
      · exact hd'.le
      · exact (congrArg T.origin (T.edge_edge d)).trans hd

/-- Finitely many darts start below a given height. -/
theorem finite_darts_height_le (hp : 0 < T.perimeter) (r : ℕ) :
    {d : T.Dart | T.height (T.origin d) ≤ r}.Finite :=
  finite_darts_of_vertices (finite_height_le hp r)

/-- The balls have finitely many faces. -/
theorem finite_ballFaces (hp : 0 < T.perimeter) (r : ℕ) : (T.ballFaces r).Finite := by
  refine (((finite_darts_height_le hp r).image T.leftFace).insert T.externalFace).subset ?_
  refine Set.insert_subset_insert ?_
  rintro F ⟨d, rfl, hd⟩
  exact ⟨d, hd.le, rfl⟩

/-! ## Interior vertices of a cycle -/

/-- The vertex `x` is strictly inside the cycle `c`: it is a vertex of a face inside `c` and it is
not on `c`. -/
def IsInterior (c : List T.Dart) (x : T.Vertex) : Prop :=
  (∃ z, T.origin z = x ∧ T.leftFace z ∈ T.inside c) ∧ ∀ e ∈ c, T.origin e ≠ x

variable {c : List T.Dart}

/-- A vertex of a face inside a cycle is on the cycle or strictly inside it. -/
theorem mem_cycle_or_isInterior {z : T.Dart} (hz : T.leftFace z ∈ T.inside c) :
    (∃ e ∈ c, T.origin e = T.origin z) ∨ IsInterior c (T.origin z) := by
  by_cases h : ∃ e ∈ c, T.origin e = T.origin z
  · exact Or.inl h
  · exact Or.inr ⟨⟨z, rfl, hz⟩, fun e he ho => h ⟨e, he, ho⟩⟩

/-- All the faces around a vertex strictly inside a cycle are inside the cycle. -/
theorem Encloses.leftFace_of_isInterior (hc : Encloses T c) {x : T.Vertex} (hx : IsInterior c x)
    {z : T.Dart} (hz : T.origin z = x) : T.leftFace z ∈ T.inside c := by
  obtain ⟨⟨a, ha, hai⟩, hn⟩ := hx
  have hv (w : T.Dart) : T.leftFace (T.vertex w) = T.leftFace (T.edge w) := by
    rw [vertex_eq_face_edge, leftFace_face]
  refine (sameCycle_induction (f := T.vertex)
    (P := fun w => T.leftFace w ∈ T.inside c ∧ T.origin w = x) ?_ ?_
    (Quotient.exact (ha.trans hz.symm)) ⟨hai, ha⟩).1
  · rintro w ⟨hw, ho⟩
    refine ⟨?_, (origin_vertex_step w).trans ho⟩
    rw [hv]
    exact (hc.edge_inside_or_mem hw).resolve_right fun hm => hn w hm ho
  · intro y ⟨hy, ho⟩
    obtain ⟨w, rfl⟩ := T.vertex.surjective y
    rw [Equiv.symm_apply_apply]
    rw [origin_vertex_step] at ho
    rw [hv] at hy
    refine ⟨?_, ho⟩
    have h := (hc.edge_inside_or_mem hy).resolve_right fun hm => ?_
    · rwa [T.edge_edge] at h
    · refine hn _ (List.formPerm_apply_mem_of_mem hm) ?_
      rw [hc.simple.origin_formPerm hm]
      exact (congrArg T.origin (T.edge_edge w)).trans ho

/-- **A path from the inside of a cycle to the boundary meets the cycle.** Hence a vertex strictly
inside a cycle is higher than the lowest vertex of the cycle. -/
theorem Encloses.height_interior (hc : Encloses T c) {s : ℕ}
    (hs : ∀ e ∈ c, s ≤ T.height (T.origin e)) {x : T.Vertex} (hx : IsInterior c x) :
    s + 1 ≤ T.height x := by
  induction hk : T.height x generalizing x with
  | zero =>
    obtain ⟨d, hd, hd'⟩ := height_eq_zero_iff.mp hk
    have h := hc.leftFace_of_isInterior hx hd
    rw [hd'] at h
    exact (hc.external h).elim
  | succ k ih =>
    obtain ⟨d, hd, hd'⟩ := exists_lower_dart hk
    have hi := hc.leftFace_of_isInterior hx hd
    rw [← leftFace_face] at hi
    rcases mem_cycle_or_isInterior hi with ⟨e, he, ho⟩ | h
    · have := hs e he
      rw [ho, origin_face_eq_target, hd'] at this
      omega
    · have := ih h (by rw [origin_face_eq_target, hd'])
      omega

/-- A vertex strictly inside a hole is not revealed. -/
theorem IsRegions.isInterior_notMem_vertices {h : WithHoles T} {R} (hr : IsRegions h R)
    (hv : Valid h) (hc : c ∈ h.holes) {x : T.Vertex} (hx : IsInterior c x) : x ∉ h.vertices := by
  rintro ⟨d, hd, ho⟩
  have hi := (hr.encloses hv.external hc).leftFace_of_isInterior hx ho
  rw [hr.inside_eq hv.external hc] at hi
  exact (hr.cover _).mpr ⟨c, hc, hi⟩ hd

end PeelingD2
end PlanarMapsGrowthFragmentations
