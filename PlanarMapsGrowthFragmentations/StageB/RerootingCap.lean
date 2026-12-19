/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptrees.Proofs.Shared.CapBall
public import PlanarMapsGrowthFragmentations.Counting.BGWTransport
public import PlanarMapsGrowthFragmentations.Counting.RootStepReroot
public import PlanarMapsGrowthFragmentations.Peeling.FillingSubmap

/-!
# The monogon encoding of a rooted sphere triangulation
-/

@[expose] public section

open BGW.RandomMaps Set
open PercolationLooptrees.Proofs
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace StageB.Rerooting

open Counting

/-- The two rotations and the root in the cap construction's representation. -/
def toCap (T : RootedMap) : Cap.AMap T.Dart := ⟨T.edge, T.vertex, T.root⟩

theorem toCap_valid (T : RootedMap) [Finite T.Dart] (hT : T.IsFinitePlanar) :
    (toCap T).Valid := by
  refine ⟨T.edge_edge, T.edge_ne, (Enumeration.rotationConnected_iff _ _ _).mpr T.connected, ?_⟩
  change 2 * (Nat.card T.Vertex + Nat.card T.Face) = Nat.card T.Dart + 4
  rw [hT.2, PeelingD2.card_dart]
  omega

def ofCap {D : Type} [Finite D] {M : Cap.AMap D} (hM : M.Valid) : RootedMap where
  Dart := D
  edge := M.edge
  vertex := M.vertex
  root := M.root
  edge_edge := hM.1
  edge_ne := hM.2.1
  connected := (Enumeration.rotationConnected_iff _ _ _).mp hM.2.2.1
  locallyFinite _ := Set.toFinite _

theorem ofCap_planar {D : Type} [Finite D] {M : Cap.AMap D} (hM : M.Valid) :
    (ofCap hM).IsFinitePlanar := by
  let : Finite (ofCap hM).Dart := ‹Finite D›
  refine ⟨inferInstance, ?_⟩
  have he := PeelingD2.card_dart (ofCap hM)
  have hp := hM.2.2.2
  change 2 * (Nat.card (ofCap hM).Vertex + Nat.card (ofCap hM).Face) = Nat.card D + 4 at hp
  change Nat.card D = 2 * Nat.card (ofCap hM).Edge at he
  omega

theorem perim_eq (T : RootedMap) : (toCap T).perim = T.perimeter := by
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight fun d => ?_
  exact ⟨fun h => Quotient.sound h.symm, fun h => (Quotient.exact h).symm⟩

private theorem inner_eq (T : RootedMap) : (toCap T).inner = T.innerVertices := by
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight fun v => ?_
  exact ⟨fun h ⟨d, hv, he⟩ => h d hv ((perim_pred T d).mpr he),
    fun h d hv he => h ⟨d, hv, (perim_pred T d).mp he⟩⟩
where
  perim_pred (T : RootedMap) (d : T.Dart) :
      (toCap T).IsExt d ↔ T.leftFace d = T.externalFace :=
    ⟨fun h => Quotient.sound h.symm, fun h => (Quotient.exact h).symm⟩

theorem tri_eq (T : RootedMap) : (toCap T).Tri ↔
    ∀ d, T.leftFace d ≠ T.externalFace →
      {e | T.leftFace e = T.leftFace d}.ncard = 3 := by
  constructor
  · intro h d hd
    exact h (T.leftFace d) hd
  · intro h q hq
    obtain ⟨d, rfl⟩ := Quotient.exists_rep q
    exact h d hq

/-- A sphere triangulation before attaching the monogon. -/
structure Sphere where
  map : RootedMap
  planar : map.IsFinitePlanar
  triangles : (toCap map).AllTri

instance (S : Sphere) : Finite S.map.Dart := S.planar.1

/-- Replace the distinguished sphere dart. -/
def Sphere.reroot (S : Sphere) (d : S.map.Dart) : Sphere where
  map := RootStep.rerootMap S.map d
  planar := S.planar
  triangles := S.triangles

/-- Attach the monogon at the origin of the distinguished sphere dart. -/
noncomputable def Sphere.monogon (S : Sphere) : Triangulation := by
  let X := toCap S.map
  let h := Cap.cap_valid X S.map.edge_edge S.map.edge_ne (toCap_valid _ S.planar)
  let T := ofCap h
  have hper : T.perimeter = 1 := (perim_eq T).symm.trans (Cap.cap_perim X S.map.edge_edge)
  refine ⟨T, by omega, ?_, ?_, fun r => ⟨T, ofCap_planar h, agreeUpTo_self T r⟩⟩
  · intro d hd e he _
    have hext (x : T.Dart) (hx : T.leftFace x = T.externalFace) : (Cap.cap X).IsExt x :=
      (Quotient.exact hx).symm
    exact Cap.cap_isExt_eq X S.map.edge_edge (hext d hd) (hext e he)
  · exact (tri_eq T).mp ((Cap.cap_tri_iff X S.map.edge_edge).mpr S.triangles)

/-- Capping adds two edges and therefore four darts. -/
theorem Sphere.monogon_card_dart (S : Sphere) :
    Nat.card S.monogon.Dart = Nat.card S.map.Dart + 4 := by
  change Nat.card (S.map.Dart ⊕ Fin 4) = _
  simp [Nat.card_sum]

/-- The external face of the cap is a monogon, and its sole vertex is an exterior vertex. -/
theorem Sphere.monogon_size (S : Sphere) :
    S.monogon.perimeter = 1 ∧ S.monogon.innerVertices + 1 = Nat.card S.map.Vertex := by
  constructor
  · exact (perim_eq S.monogon.toRootedMap).symm.trans (Cap.cap_perim (toCap S.map) S.map.edge_edge)
  · rw [← inner_eq S.monogon.toRootedMap]
    exact Cap.cap_inner (toCap S.map) S.map.edge_edge S.map.edge_ne

private theorem toCap_nV (T : Triangulation) [Finite T.Dart] :
    (toCap T.toRootedMap).nV = T.innerVertices + T.perimeter := by
  rw [(toCap T.toRootedMap).natCard_vertex, inner_eq, ← perim_eq T.toRootedMap]
  congr 1
  apply (Cap.AMap.simple_iff _).mpr
  intro d e hd he hde
  exact T.simple (Quotient.sound hd.symm) (Quotient.sound he.symm) (Quotient.sound hde)

/-- The vertex count is the sum of the boundary perimeter and the inner vertex count. -/
theorem card_vertices (T : Triangulation) [Finite T.Dart] :
    Nat.card T.Vertex = T.innerVertices + T.perimeter := toCap_nV T

/-- Every finite monogon with at least two inner vertices arises from a capped sphere. -/
theorem exists_monogon_iso (T : Triangulation) [Finite T.Dart] (hp : T.perimeter = 1)
    (hn : 2 ≤ T.innerVertices) : ∃ S : Sphere, S.monogon.Iso T := by
  let X := toCap T.toRootedMap
  have hnV : 3 ≤ X.nV := by
    change 3 ≤ (toCap T.toRootedMap).nV
    rw [toCap_nV, hp]
    omega
  obtain ⟨D, hfin, dec, Z, hval, htri, _, e⟩ := Cap.cap_inverse X
    (toCap_valid _ (finitePlanar_of_isPlanar T.planar)) ((perim_eq _).trans hp)
    ((tri_eq _).mpr T.triangle) hnV
  have hdec : dec = (Classical.decEq D) := Subsingleton.elim _ _
  subst dec
  let S : Sphere := ⟨ofCap hval, ofCap_planar hval, htri⟩
  refine ⟨S, ?_⟩
  obtain ⟨e, he, hv, hr⟩ := Cap.AIso.symm e
  exact ⟨e, hr, fun d => ⟨he d, hv d⟩⟩

/-- Rooted sphere isomorphisms extend across the cap gadget. -/
theorem Sphere.monogon_iso {S U : Sphere} (e : MapIso S.map U.map) :
    ∃ f : MapIso S.monogon.toRootedMap U.monogon.toRootedMap,
      ∀ d : S.map.Dart, f.darts (Sum.inl d) = Sum.inl (e.darts d) := by
  let E := Equiv.sumCongr e.darts (Equiv.refl (Fin 4))
  have hsw (x : S.map.Dart ⊕ Fin 4) :
      E (Equiv.swap (Sum.inl (S.map.edge S.map.root)) (Sum.inr 1) x) =
        Equiv.swap (Sum.inl (U.map.edge U.map.root)) (Sum.inr 1) (E x) := by
    simpa [E, e.edge, e.root] using (E.injective.swap_apply
      (Sum.inl (S.map.edge S.map.root)) (Sum.inr 1) x).symm
  have hedge (x : S.map.Dart ⊕ Fin 4) :
      E ((Cap.cap (toCap S.map)).edge x) = (Cap.cap (toCap U.map)).edge (E x) := by
    change E (Cap.glueEdge (toCap S.map) Cap.capαG 1 x) =
      Cap.glueEdge (toCap U.map) Cap.capαG 1 (E x)
    have hmap (y : S.map.Dart ⊕ Fin 4) :
        E (Sum.map S.map.edge Cap.capαG y) = Sum.map U.map.edge Cap.capαG (E y) := by
      cases y <;> simp [E, e.edge]
    simp only [Cap.glueEdge_apply]
    change E (Equiv.swap (Sum.inl (S.map.edge S.map.root)) (Sum.inr 1)
      (Sum.map S.map.edge Cap.capαG
        (Equiv.swap (Sum.inl (S.map.edge S.map.root)) (Sum.inr 1) x))) = _
    rw [hsw, hmap, hsw]
    rfl
  refine ⟨⟨E, rfl, hedge, fun x => ?_⟩, fun _ => rfl⟩
  have hface (y : S.map.Dart ⊕ Fin 4) :
      E (Equiv.Perm.sumCongr S.map.face Cap.capφG y) =
        Equiv.Perm.sumCongr U.map.face Cap.capφG (E y) := by
    cases y <;> simp [E, e.face]
  change E (Equiv.Perm.sumCongr S.map.face Cap.capφG ((Cap.cap (toCap S.map)).edge x)) =
    Equiv.Perm.sumCongr U.map.face Cap.capφG ((Cap.cap (toCap U.map)).edge (E x))
  exact (hface ((Cap.cap (toCap S.map)).edge x)).trans (congrArg _ (hedge x))

/-- A rooted isomorphism of monogons induces a rooted isomorphism of their uncapped spheres. -/
theorem Sphere.iso_of_monogon_iso {S U : Sphere} (h : S.monogon.Iso U.monogon) :
    Nonempty (MapIso S.map U.map) := by
  obtain ⟨f, hf, hi⟩ := h
  have h' : Cap.AIso (Cap.cap (toCap S.map)) (Cap.cap (toCap U.map)) :=
    ⟨f, fun d => (hi d).1, fun d => (hi d).2, hf⟩
  obtain ⟨e, he, hv, hr⟩ := Cap.aiso_of_cap_aiso (X := toCap S.map) (Y := toCap U.map)
    S.map.edge_edge S.map.edge_ne U.map.edge_edge U.map.edge_ne h'
  exact ⟨⟨e, hr, he, hv⟩⟩

private theorem sameVertex_iff {D : Type} [Finite D] (X : Cap.AMap D) (a b : D) :
    (CapBall.toPeeling X).toDartMap.SameVertex a b ↔ X.vertex.SameCycle a b := by
  constructor
  · rintro ⟨k, hk⟩
    change (⇑X.vertex)^[k] a = b at hk
    exact ⟨k, by simpa only [zpow_natCast, Equiv.Perm.coe_pow] using hk⟩
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    change ∃ k : ℕ, (⇑X.vertex)^[k] a = b
    exact ⟨k, by simpa only [Equiv.Perm.coe_pow] using hk⟩

theorem cap_cycle_lift (S : Sphere) {a b : S.map.Dart}
    (h : S.map.vertex.SameCycle a b) :
    S.monogon.vertex.SameCycle (Sum.inl a) (Sum.inl b) :=
  (sameVertex_iff (Cap.cap (toCap S.map)) _ _).mp
    (CapBall.UP12b.cap_sameVertex_lift_up (toCap S.map) S.map.edge_edge S.map.edge_ne
      ((sameVertex_iff (toCap S.map) _ _).mpr h))

theorem cap_cycle_proj (S : Sphere) {a b : S.map.Dart ⊕ Fin 4}
    (h : S.monogon.vertex.SameCycle a b) :
    S.map.vertex.SameCycle (CapBall.capProj (toCap S.map) a)
      (CapBall.capProj (toCap S.map) b) :=
  (sameVertex_iff (toCap S.map) _ _).mp
    (CapBall.UP12b.cap_sameVertex_proj_up (toCap S.map) S.map.edge_edge S.map.edge_ne
      ((sameVertex_iff (Cap.cap (toCap S.map)) _ _).mpr h))

/-- The vertex bijection sends a sphere dart's origin to the origin of its copy in the cap. -/
noncomputable def Sphere.capVertices (S : Sphere) : S.map.Vertex ≃ S.monogon.Vertex := by
  let f : S.map.Vertex → S.monogon.Vertex := Quotient.lift
    (fun d => S.monogon.origin (Sum.inl d)) (fun _ _ h => Quotient.sound (cap_cycle_lift S h))
  refine Equiv.ofBijective f ?_
  have hi : Function.Injective f := by
    intro a b
    induction a using Quotient.inductionOn with
    | _ d =>
      induction b using Quotient.inductionOn with
      | _ e =>
        intro h
        have hs : S.monogon.vertex.SameCycle (Sum.inl d) (Sum.inl e) := Quotient.exact h
        exact Quotient.sound (cap_cycle_proj S hs)
  have hcard : Nat.card S.monogon.Vertex ≤ Nat.card S.map.Vertex :=
    (Cap.cap_nV (toCap S.map) S.map.edge_edge S.map.edge_ne).le
  let : Finite S.monogon.Dart := (inferInstance : Finite (S.map.Dart ⊕ Fin 4))
  let : Finite S.monogon.Vertex := Quotient.finite _
  exact hi.bijective_of_nat_card_le hcard

/-- The cap leaves the origin of each original dart unchanged under the vertex bijection. -/
theorem Sphere.capVertices_origin (S : Sphere) (d : S.map.Dart) :
    S.capVertices (S.map.origin d) = S.monogon.origin (Sum.inl d) := rfl

private theorem capVertices_proj (S : Sphere) (d : S.map.Dart ⊕ Fin 4) :
    S.capVertices (S.map.origin (CapBall.capProj (toCap S.map) d)) = S.monogon.origin d := by
  obtain ⟨x, hx⟩ := S.capVertices.surjective (S.monogon.origin d)
  obtain ⟨e, rfl⟩ := Quotient.exists_rep x
  refine Eq.trans (congrArg S.capVertices ?_) hx
  have he : S.monogon.origin (Sum.inl e) = S.monogon.origin d := hx
  exact Quotient.sound (cap_cycle_proj S (Quotient.exact he.symm))

/-- The origin of the cap's boundary loop represents the sphere's root vertex. -/
theorem Sphere.capVertices_root (S : Sphere) :
    S.capVertices (S.map.origin S.map.root) = S.monogon.origin S.monogon.root :=
  capVertices_proj S (Sum.inr 2)

/-- The graph is unchanged when the root edge is doubled and the boundary loop is inserted. -/
noncomputable def Sphere.capGraph (S : Sphere) : S.map.graph ≃g S.monogon.graph where
  toEquiv := S.capVertices
  map_rel_iff' := by
    intro x y
    have hlift (a b : S.map.Vertex) :
        (∃ d : S.map.Dart, S.map.origin d = a ∧ S.map.target d = b) →
        ∃ d : S.monogon.Dart, S.monogon.origin d = S.capVertices a ∧
          S.monogon.target d = S.capVertices b := by
      rintro ⟨d, rfl, rfl⟩
      refine ⟨Sum.inl d, (S.capVertices_origin d).symm, ?_⟩
      exact Quotient.sound ((sameVertex_iff (Cap.cap (toCap S.map)) _ _).mp
        (CapBall.UP12b.cap_edge_sameVertex_up (toCap S.map) S.map.edge_edge S.map.edge_ne d))
    have hproj (a b : S.map.Vertex) (hne : a ≠ b) :
        (∃ d : S.monogon.Dart, S.monogon.origin d = S.capVertices a ∧
          S.monogon.target d = S.capVertices b) →
        ∃ d : S.map.Dart, S.map.origin d = a ∧ S.map.target d = b := by
      rintro ⟨d, ha, hb⟩
      let π := CapBall.capProj (toCap S.map)
      have ha' : S.map.origin (π d) = a := S.capVertices.injective
        ((capVertices_proj S d).trans ha)
      have hb' : S.map.origin (π (S.monogon.edge d)) = b := S.capVertices.injective
        ((capVertices_proj S (S.monogon.edge d)).trans hb)
      rcases CapBall.UP12b.cap_edge_proj_up (toCap S.map) S.map.edge_edge S.map.edge_ne d with h | h
      · exact ⟨π d, ha', (congrArg S.map.origin h).symm.trans hb'⟩
      · exact (hne (ha'.symm.trans ((congrArg S.map.origin h).symm.trans hb'))).elim
    change S.monogon.graph.Adj (S.capVertices x) (S.capVertices y) ↔ S.map.graph.Adj x y
    simp only [RootedMap.graph, SimpleGraph.fromRel_adj, ne_eq, Equiv.apply_eq_iff_eq]
    exact ⟨fun ⟨hne, h⟩ => ⟨hne, h.imp (hproj x y hne) (hproj y x (Ne.symm hne))⟩,
      fun ⟨hne, h⟩ => ⟨hne, h.imp (hlift x y) (hlift y x)⟩⟩

end StageB.Rerooting
end PlanarMapsGrowthFragmentations
