/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Counting.BGWTransport
public import PlanarMapsGrowthFragmentations.Uipt.AgreeUpTo
public import PercolationLooptrees.Proofs.Shared.CapBall
import all PercolationLooptrees.Proofs.Shared.BallIso

/-!
# Comparing the two finite ball conventions

The package's ball at radius `r + 1` contains all darts originating at distance at most `r`.
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations.UIPT.SphereBall

open BGW.RandomMaps PercolationLooptrees Counting
open PercolationLooptrees.Proofs.SubmapPlanar

/-- View the underlying rotations of a rooted map as an undecorated dart map. -/
def darts (T : RootedMap) : DartMap T.Dart Unit :=
  ⟨univ, T.edge, T.vertex, fun _ => (), some T.root⟩

private theorem sameVertex_iff (T : RootedMap) [Finite T.Dart] (d e : T.Dart) :
    (darts T).SameVertex d e ↔ RootedMap.origin d = RootedMap.origin e := by
  constructor
  · rintro ⟨k, hk⟩
    exact Quotient.sound ⟨k, by simpa [darts, Equiv.Perm.coe_pow] using hk⟩
  · intro h
    obtain ⟨k, hk⟩ := (show T.vertex.SameCycle d e from Quotient.exact h).exists_nat_pow_eq
    exact ⟨k, by simpa [darts, Equiv.Perm.coe_pow] using hk⟩

/-- Reachability in the dart model agrees with graph distance in the rooted map. -/
theorem reach_eq_near (T : RootedMap) [Finite T.Dart] (r : ℕ) :
    (darts T).reach r = near T r := by
  apply Subset.antisymm
  · induction r with
    | zero =>
      intro d hd
      obtain ⟨_, ρ, hρ, hd⟩ := (mem_reach_zero _ _).mp hd
      have h : T.root = ρ := Option.some.inj hρ
      subst ρ
      have he := (sameVertex_iff T _ _).mp hd
      simp [near, ← he]
    | succ r ih =>
      intro d hd
      rcases (mem_reach_succ _ _ _).mp hd with hd | ⟨_, e, he, hd⟩
      · exact near_mono (Nat.le_succ _) (ih hd)
      · have ho := (sameVertex_iff T (T.edge e) d).mp hd
        have hdist := edge_near_succ (ih he)
        simpa only [near, mem_ofPred_eq, ho] using hdist
  · have mono {k j : ℕ} (h : k ≤ j) : (darts T).reach k ⊆ (darts T).reach j := by
      induction j, h using Nat.le_induction with
      | base => exact Subset.rfl
      | succ _ _ ih => exact fun d hd => (mem_reach_succ _ _ _).mpr (Or.inl (ih hd))
    intro d hd
    have walkReach {x y : T.Vertex} (w : T.graph.Walk x y)
        (hx : x = RootedMap.origin T.root) {a : T.Dart} (ha : RootedMap.origin a = y) :
        a ∈ (darts T).reach w.length := by
      induction w using SimpleGraph.Walk.concatRec generalizing a with
      | Hnil =>
        exact (mem_reach_zero _ _).mpr
          ⟨trivial, T.root, rfl, (sameVertex_iff T _ _).mpr (hx.symm.trans ha.symm)⟩
      | Hconcat w h ih =>
        obtain ⟨e, he, he'⟩ := BallIso.adj_darts h
        rw [SimpleGraph.Walk.length_concat]
        exact (mem_reach_succ _ _ _).mpr
          (Or.inr ⟨trivial, e, ih hx he, (sameVertex_iff T _ _).mpr (he'.trans ha.symm)⟩)
    obtain ⟨w, hw⟩ := (reachable_origin T d).exists_walk_length_eq_dist
    exact mono (hw.trans_le hd) (walkReach w rfl rfl)

private theorem wellFormed (T : RootedMap) [Finite T.Dart] : (darts T).IsWellFormed where
  root_mem := fun _ _ => trivial
  darts_subset_reach := by
    intro d _
    refine mem_iUnion.mpr ⟨T.graph.dist (RootedMap.origin T.root) (RootedMap.origin d), ?_⟩
    rw [reach_eq_near]
    exact Nat.le_refl _
  edge_mem := fun _ _ => trivial
  edge_edge := fun d _ => T.edge_edge d
  edge_ne := fun d _ => T.edge_ne d
  vertex_mem := fun _ _ => trivial
  vertex_periodic := by
    intro d _
    refine ⟨orderOf T.vertex, orderOf_pos _, ?_⟩
    simp [darts, ← Equiv.Perm.coe_pow]

private theorem vertex_ball (T : RootedMap) [Finite T.Dart] {r : ℕ} {d : T.Dart}
    (hd : d ∈ near T r) : ((darts T).ball (r + 1)).vertex d = T.vertex d := by
  change firstReturn (darts T).vertex ((darts T).ballDarts (r + 1)) d = _
  apply firstReturn_eq_iterate (k := 1) (by omega)
  · apply (mem_ballDarts _ _ _).mpr
    exact ⟨trivial, r, Nat.lt_succ_self r, Or.inl (by
      rw [reach_eq_near]
      simpa only [Function.iterate_one, darts] using vertex_near hd)⟩
  · omega

/-- Agreement of the package balls gives agreement of the complete vertex rotations within the
smaller radius. -/
theorem agree_of_ball_iso {T U : RootedMap} [Finite T.Dart] [Finite U.Dart] (r : ℕ)
    (h : ((darts T).ball (r + 1)).IsIsomorphic ((darts U).ball (r + 1))) :
    T.AgreeUpTo r U := by
  obtain ⟨f, hf, hr, hc⟩ := h
  have hclosed := (wellFormed T).isClosed.ball (r + 1)
  have he := PercolationLooptrees.Proofs.BallIso.reach_image hf hr hc hclosed r
  rw [DartMap.reach_ball_eq (wellFormed T) (Nat.lt_succ_self r),
    DartMap.reach_ball_eq (wellFormed U) (Nat.lt_succ_self r), reach_eq_near, reach_eq_near] at he
  have hmem {d : T.Dart} (hd : d ∈ near T r) : d ∈ ((darts T).ball (r + 1)).darts :=
    ⟨trivial, r, Nat.lt_succ_self r, Or.inl (by simpa only [reach_eq_near] using hd)⟩
  have hmaps : MapsTo f (near T r) (near U r) :=
    fun d hd => he ▸ mem_image_of_mem f hd
  refine ⟨f, ⟨hmaps, fun d hd e he' hde => hf.injOn (hmem hd) (hmem he') hde, ?_⟩,
    ?_, ?_, ?_⟩
  · exact he.ge
  · simpa [DartMap.ball, DartMap.restrict, darts] using hr
  · intro d hd
    simpa only [vertex_ball T hd, vertex_ball U (hmaps hd)] using (hc d (hmem hd)).2.1
  · intro d hd e he'
    have hedge : f (T.edge d) = U.edge (f d) := (hc d (hmem hd)).1
    rw [← hedge]
    refine ⟨congrArg f, hf.injOn ?_ (hmem he')⟩
    exact hclosed.edge_mem d (hmem hd)

/-- The finite rooted map chosen by the census has the same local balls as the package
representative of its BGW triangulation. -/
theorem census_agree {n m p r : ℕ}
    (T : SimpleBoundaryTriangulation n p) (U : SimpleBoundaryTriangulation m p)
    (h : ((Peeling.rep T.1.1).toDartMap.ball (r + 1)).IsIsomorphic
      ((Peeling.rep U.1.1).toDartMap.ball (r + 1))) :
    (Quotient.out ((Enumeration.equivBGW n p) T).val).toRootedMap.AgreeUpTo r
      (Quotient.out ((Enumeration.equivBGW m p) U).val).toRootedMap := by
  let V {k : ℕ} (X : SimpleBoundaryTriangulation k p) :=
    Enumeration.ofRaw (Enumeration.representative X) (Enumeration.representative_simple X)
      (Enumeration.representative_triangle X)
  have iso {k : ℕ} (X : SimpleBoundaryTriangulation k p) :
      (darts (V X).toRootedMap).IsIsomorphic (Peeling.rep X.1.1).toDartMap := by
    obtain ⟨e, he, hv, hr⟩ := BoundaryMap.ofRaw_eq_iff.mp
      ((Enumeration.representative_eq X).trans (Peeling.ofRaw_repRaw X.1.1.2).symm)
    exact ⟨e, e.bijective.bijOn_univ, congrArg some hr, fun d _ => ⟨he d, hv d, rfl⟩⟩
  have out_iso {k : ℕ} (X : SimpleBoundaryTriangulation k p) :
      Nonempty (MapIso (V X).toRootedMap
        (Quotient.out ((Enumeration.equivBGW k p) X).val).toRootedMap) := by
    apply Counting.iso_mapIso
    apply Quotient.exact (s := Triangulation.isoSetoid)
    exact (Enumeration.equivBGW_val X).symm.trans (Quotient.out_eq _).symm
  let _ : Finite (V T).Dart := inferInstanceAs (Finite (Fin (2 * T.1.1.1)))
  let _ : Finite (V U).Dart := inferInstanceAs (Finite (Fin (2 * U.1.1.1)))
  let _ : Nonempty (V U).Dart := ⟨(V U).root⟩
  have hWT := wellFormed (V T).toRootedMap
  have hWU := wellFormed (V U).toRootedMap
  have hball := (iso T).ball hWT.isClosed (r + 1) |>.trans
    (h.trans (((iso U).ball hWU.isClosed (r + 1)).symm (hWU.isClosed.ball (r + 1))))
  have hab := agree_of_ball_iso r hball
  obtain ⟨eT⟩ := out_iso T
  obtain ⟨eU⟩ := out_iso U
  have eqv := agreeUpTo_equivalence r
  exact eqv.symm ((eT.agreeUpTo_right _ r).mp
    ((eU.agreeUpTo_right _ r).mp hab |> eqv.symm))

end PlanarMapsGrowthFragmentations.UIPT.SphereBall
