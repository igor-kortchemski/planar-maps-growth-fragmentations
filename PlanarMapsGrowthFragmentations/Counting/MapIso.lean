/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Defs.Maps

/-!
# Isomorphisms of rooted dart maps and finite agreement
-/

@[expose] public section

open Set

namespace PlanarMapsGrowthFragmentations
namespace Counting
open Triangulation

/-- A dart equivalence respecting the root and both rotations. -/
structure MapIso (T U : RootedMap) where
  darts : T.Dart ≃ U.Dart
  root : darts T.root = U.root
  edge : ∀ d, darts (T.edge d) = U.edge (darts d)
  vertex : ∀ d, darts (T.vertex d) = U.vertex (darts d)

namespace MapIso

variable {T U : RootedMap} (e : MapIso T U)

private theorem permCongr_eq {D E : Type} (f : D ≃ E) {a : Equiv.Perm D} {b : Equiv.Perm E}
    (h : ∀ d, f (a d) = b (f d)) : Equiv.permCongr f a = b := by
  ext d
  simpa using h (f.symm d)

theorem cycle_iff {D E : Type} (f : D ≃ E) {a : Equiv.Perm D} {b : Equiv.Perm E}
    (h : ∀ d, f (a d) = b (f d)) (x y : D) : a.SameCycle x y ↔ b.SameCycle (f x) (f y) := by
  rw [← permCongr_eq f h]
  change (∃ i : ℤ, (a ^ i) x = y) ↔
    (∃ i : ℤ, ((Equiv.permCongr f a) ^ i) (f x) = f y)
  apply exists_congr
  intro i
  rw [← show (Equiv.permCongr f (a ^ i)) = (Equiv.permCongr f a) ^ i from
    map_zpow (Equiv.permCongrHom f) a i]
  simp

def cycles {D E : Type} (f : D ≃ E) {a : Equiv.Perm D} {b : Equiv.Perm E}
    (h : ∀ d, f (a d) = b (f d)) :
    Quotient (Equiv.Perm.SameCycle.setoid a) ≃ Quotient (Equiv.Perm.SameCycle.setoid b) :=
  Quotient.congr f (cycle_iff f h)

def vertices : T.Vertex ≃ U.Vertex := cycles e.darts e.vertex

def edges : T.Edge ≃ U.Edge := cycles e.darts e.edge

theorem face (d : T.Dart) : e.darts (T.face d) = U.face (e.darts d) := by
  change e.darts (T.vertex (T.edge d)) = U.vertex (U.edge (e.darts d))
  rw [e.vertex, e.edge]

def faces : T.Face ≃ U.Face := cycles e.darts e.face

theorem vertices_origin (d : T.Dart) :
    e.vertices (RootedMap.origin d) = RootedMap.origin (e.darts d) := rfl

theorem faces_leftFace (d : T.Dart) :
    e.faces (T.leftFace d) = U.leftFace (e.darts d) := rfl

theorem faces_externalFace : e.faces T.externalFace = U.externalFace := by
  rw [RootedMap.externalFace, e.faces_leftFace, e.edge, e.root]
  rfl

theorem external_iff (d : T.Dart) :
    T.leftFace d = T.externalFace ↔ U.leftFace (e.darts d) = U.externalFace := by
  rw [← e.faces_externalFace, ← e.faces_leftFace, e.faces.apply_eq_iff_eq]

include e in
/-- The perimeter is preserved under rooted isomorphism. -/
theorem perimeter : T.perimeter = U.perimeter :=
  Nat.card_congr (e.darts.subtypeEquiv e.external_iff)

include e in
/-- The number of interior vertices is preserved under rooted isomorphism. -/
theorem innerVertices : T.innerVertices = U.innerVertices := by
  apply Nat.card_congr (e.vertices.subtypeEquiv _)
  intro x
  change (¬ ∃ d, RootedMap.origin d = x ∧ T.leftFace d = T.externalFace) ↔
    (¬ ∃ d, RootedMap.origin d = e.vertices x ∧ U.leftFace d = U.externalFace)
  apply not_congr (e.darts.exists_congr ?_)
  intro d
  simp only [← e.vertices_origin, e.vertices.apply_eq_iff_eq, ← e.external_iff]

include e in
/-- The Euler identity and dart finiteness are preserved under rooted isomorphism. -/
theorem finitePlanar : T.IsFinitePlanar ↔ U.IsFinitePlanar := by
  unfold RootedMap.IsFinitePlanar
  rw [Nat.card_congr e.vertices, Nat.card_congr e.faces, Nat.card_congr e.edges]
  exact and_congr_left fun _ => ⟨fun _ => Finite.of_equiv _ e.darts,
    fun _ => Finite.of_equiv _ e.darts.symm⟩

private def graphIso : T.graph ≃g U.graph where
  toEquiv := e.vertices
  map_rel_iff' := by
    intro x y
    have h (a b : T.Vertex) :
        (∃ d, RootedMap.origin d = e.vertices a ∧ RootedMap.target d = e.vertices b) ↔
        (∃ d, RootedMap.origin d = a ∧ RootedMap.target d = b) := by
      symm
      apply e.darts.exists_congr
      intro d
      simp only [RootedMap.target, ← e.edge, ← e.vertices_origin, e.vertices.apply_eq_iff_eq]
    simp only [RootedMap.graph, SimpleGraph.fromRel_adj, h, ne_eq, e.vertices.apply_eq_iff_eq]

private theorem dist (x y : T.Vertex) :
    U.graph.dist (e.vertices x) (e.vertices y) = T.graph.dist x y := by
  let g := e.graphIso
  change U.graph.dist (g x) (g y) = T.graph.dist x y
  by_cases hr : T.graph.Reachable x y
  · obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
    have hr' : U.graph.Reachable (g x) (g y) := ⟨w.map g.toHom⟩
    obtain ⟨v, hv⟩ := hr'.exists_walk_length_eq_dist
    apply le_antisymm
    · simpa [hw] using SimpleGraph.dist_le (w.map g.toHom)
    · simpa [hv] using SimpleGraph.dist_le (v.map g.symm.toHom)
  · rw [SimpleGraph.dist_eq_zero_of_not_reachable hr,
      SimpleGraph.dist_eq_zero_of_not_reachable]
    rintro ⟨w⟩
    exact hr ⟨by simpa using w.map g.symm.toHom⟩

include e in
/-- Replacing the second map by an isomorphic map preserves the local agreement event. -/
theorem agreeUpTo_right (S : RootedMap) (r : ℕ) :
    RootedMap.AgreeUpTo r S T ↔ RootedMap.AgreeUpTo r S U := by
  have hn (d : T.Dart) :
      U.graph.dist (RootedMap.origin U.root) (RootedMap.origin (e.darts d)) ≤ r ↔
        T.graph.dist (RootedMap.origin T.root) (RootedMap.origin d) ≤ r := by
    rw [← e.root, ← e.vertices_origin, ← e.vertices_origin, e.dist]
  constructor
  · rintro ⟨f, hf, hr, hv, he⟩
    refine ⟨e.darts ∘ f, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · exact fun d hd => (hn _).2 (hf.mapsTo hd)
    · exact fun a ha b hb hab => hf.injOn ha hb (e.darts.injective hab)
    · intro d hd
      obtain ⟨a, ha, h⟩ := hf.surjOn ((hn (e.darts.symm d)).1 (by simpa using hd))
      exact ⟨a, ha, by simp [h]⟩
    · simpa [hr] using e.root
    · intro d hd
      simp only [Function.comp_apply, hv d hd, e.vertex]
    · intro d hd a ha
      simpa only [Function.comp_apply, ← e.edge, e.darts.apply_eq_iff_eq] using he d hd a ha
  · rintro ⟨f, hf, hr, hv, he⟩
    refine ⟨e.darts.symm ∘ f, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro d hd
      exact (hn _).1 (by simpa using hf.mapsTo hd)
    · exact fun a ha b hb hab => hf.injOn ha hb (e.darts.symm.injective hab)
    · intro d hd
      obtain ⟨a, ha, h⟩ := hf.surjOn ((hn _).2 hd)
      exact ⟨a, ha, by simp [h]⟩
    · simp [hr, ← e.root]
    · intro d hd
      apply e.darts.injective
      simpa only [Function.comp_apply, Equiv.apply_symm_apply, e.vertex] using hv d hd
    · intro d hd a ha
      rw [he d hd a ha]
      change _ ↔ T.edge (e.darts.symm (f d)) = e.darts.symm (f a)
      rw [← e.darts.apply_eq_iff_eq, e.edge]
      simp

end MapIso

/-- The identity on darts witnesses agreement at every radius. -/
theorem agreeUpTo_self (T : RootedMap) (r : ℕ) : T.AgreeUpTo r T :=
  ⟨id, bijOn_id _, rfl, fun _ _ => rfl, fun _ _ _ _ => Iff.rfl⟩

/-- Agreement at a radius containing every source dart determines the entire rooted map. -/
theorem mapIso_of_agreeUpTo {T U : RootedMap} {r : ℕ}
    (hr : ∀ d : T.Dart,
      T.graph.dist (RootedMap.origin T.root) (RootedMap.origin d) ≤ r)
    (h : T.AgreeUpTo r U) : Nonempty (MapIso T U) := by
  obtain ⟨f, hf, hroot, hv, he⟩ := h
  have hedge (d : T.Dart) : f (T.edge d) = U.edge (f d) :=
    ((he d (hr d) (T.edge d) (hr _)).1 rfl).symm
  have hvert (d : T.Dart) : f (T.vertex d) = U.vertex (f d) := hv d (hr d)
  have preserves (g : Equiv.Perm U.Dart) (hg : g ∈ Subgroup.closure {U.edge, U.vertex}) :
      ∀ d, d ∈ range f ↔ g d ∈ range f := by
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      simp only [mem_insert_iff, mem_singleton_iff] at hg
      obtain rfl | rfl := hg
      · intro d
        constructor
        · rintro ⟨a, rfl⟩
          exact ⟨T.edge a, hedge a⟩
        · rintro ⟨a, ha⟩
          exact ⟨T.edge a, by rw [hedge, ha, U.edge_edge]⟩
      · intro d
        constructor
        · rintro ⟨a, rfl⟩
          exact ⟨T.vertex a, hvert a⟩
        · rintro ⟨a, ha⟩
          refine ⟨T.vertex.symm a, U.vertex.injective ?_⟩
          rw [← hvert, Equiv.apply_symm_apply, ha]
    | one => exact fun _ => Iff.rfl
    | mul x y _ _ hx hy => exact fun d => (hy d).trans (hx (y d))
    | inv x _ hx =>
      intro d
      simpa using (hx (x.symm d)).symm
  have hsurj : Function.Surjective f := by
    intro d
    obtain ⟨g, hg, rfl⟩ := U.connected d
    exact (preserves g hg U.root).1 ⟨T.root, hroot⟩
  let e := Equiv.ofBijective f ⟨fun a b hab => hf.injOn (hr a) (hr b) hab, hsurj⟩
  exact ⟨⟨e, hroot, hedge, hvert⟩⟩

/-- A finite map has a radius containing every dart. -/
theorem exists_full_radius (T : RootedMap) [Finite T.Dart] :
    ∃ r, ∀ d : T.Dart, T.graph.dist (RootedMap.origin T.root) (RootedMap.origin d) ≤ r := by
  classical
  let := Fintype.ofFinite T.Dart
  let f (d : T.Dart) := T.graph.dist (RootedMap.origin T.root) (RootedMap.origin d)
  exact ⟨Finset.univ.sup f, fun d => Finset.le_sup (f := f) (Finset.mem_univ d)⟩

/-- Local planarity of a finite map gives its Euler identity. -/
theorem finitePlanar_of_isPlanar {T : RootedMap} [Finite T.Dart] (h : T.IsPlanar) :
    T.IsFinitePlanar := by
  obtain ⟨r, hr⟩ := exists_full_radius T
  obtain ⟨U, hU, hTU⟩ := h r
  obtain ⟨e⟩ := mapIso_of_agreeUpTo hr hTU
  exact e.finitePlanar.mpr hU

/-- The frozen triangulation isomorphism induces a rooted dart-map isomorphism. -/
theorem iso_mapIso {T U : Triangulation} (h : T.Iso U) :
    Nonempty (Counting.MapIso T.toRootedMap U.toRootedMap) := by
  obtain ⟨f, hroot, hf⟩ := h
  exact ⟨⟨f, hroot, fun d => (hf d).1, fun d => (hf d).2⟩⟩

/-- Membership in the census is characterized by the data of any representative. -/
theorem mk_mem_triangulations_iff (T : Triangulation) (n p : ℕ) :
    Quotient.mk isoSetoid T ∈ triangulations n p ↔
      Finite T.Dart ∧ T.perimeter = p ∧ T.innerVertices = n := by
  constructor
  · rintro ⟨U, ⟨hU, hp, hn⟩, h⟩
    obtain ⟨e⟩ := iso_mapIso (Quotient.exact h)
    exact ⟨Finite.of_equiv _ e.darts, e.perimeter.symm.trans hp, e.innerVertices.symm.trans hn⟩
  · exact fun h => ⟨T, h, rfl⟩

/-- The selected representative of a census class realizes its defining data. -/
theorem out_spec {n p : ℕ} (q : triangulations n p) :
    Finite (Quotient.out q.val).Dart ∧
      (Quotient.out q.val).perimeter = p ∧ (Quotient.out q.val).innerVertices = n :=
  (mk_mem_triangulations_iff _ _ _).mp (by rw [Quotient.out_eq]; exact q.property)

end Counting
end PlanarMapsGrowthFragmentations
