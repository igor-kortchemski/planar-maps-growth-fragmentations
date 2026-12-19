/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.AnnulusOpening
public import PlanarMapsGrowthFragmentations.StageB.Amplification
public import PlanarMapsGrowthFragmentations.Layers.Height
public import PlanarMapsGrowthFragmentations.StageB.LemmaF

/-!
# Ball volumes at a first-contact cut

The opened disk maps to the original annulus. This map can shorten paths,
and the two copies of the contact vertex account for a loss of at most
one vertex in any subset.
-/

@[expose] public section

open Set Equiv.Perm PercolationLooptrees.Peeling
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace StageB.Corollary26.Annulus

open StageB.Amplification

variable {A : Annulus} (h : A.FirstContact)

/-- The vertex projection identifies the copies created by opening the contact. -/
noncomputable def contactProjection : (A.openContact h).Vertex → A.Vertex := by
  let : Fintype A.Dart := Fintype.ofFinite _
  exact Quotient.lift (fun d : A.Remaining => A.origin d.val) fun x y hxy =>
    Quotient.sound ((A.deleted_vertex x y).mp (split_imp
      ((A.deleted_vertex _ _).mpr h.sameVertex) hxy))

theorem contactProjection_origin (d : A.Remaining) :
    contactProjection h ((A.openContact h).origin d) = A.origin d.val := rfl

theorem contactProjection_target (d : A.Remaining) :
    contactProjection h ((A.openContact h).target d) = A.target d.val := rfl

private theorem surviving_origin (d : A.Dart) :
    ∃ x : A.Remaining, A.origin x.val = A.origin d := by
  let M := A.innerCarrier
  have h₁ : ∃ x : A.Remaining, A.origin x.val = A.origin (A.edge A.innerRoot) := by
    refine ⟨⟨M.face M.root, dP_t1 A.innerDeleteHyp⟩, ?_⟩
    change A.origin (A.vertex (A.edge A.innerRoot)) = A.origin (A.edge A.innerRoot)
    exact Quotient.sound (sc_step _ _).symm
  by_cases hd : d = A.innerRoot
  · subst d
    have hv : A.origin (A.vertex A.innerRoot) = A.origin A.innerRoot :=
      Quotient.sound (sc_step _ _).symm
    by_cases hr : A.vertex A.innerRoot = A.edge A.innerRoot
    · obtain ⟨d, hvd⟩ := h₁
      exact ⟨d, hvd.trans (hr ▸ hv)⟩
    · have hne : A.vertex A.innerRoot ≠ A.innerRoot := by
        intro he
        apply A.innerRoot_not_inner
        have hface : A.face (A.edge A.innerRoot) = A.innerRoot := by
          change A.vertex (A.edge (A.edge A.innerRoot)) = _
          rw [A.edge_edge, he]
        change A.face.SameCycle (A.edge A.innerRoot) A.innerRoot
        have hs := sc_step A.face (A.edge A.innerRoot)
        rwa [hface] at hs
      exact ⟨⟨A.vertex A.innerRoot, ⟨hne, hr⟩⟩, hv⟩
  · by_cases hr : d = A.edge A.innerRoot
    · exact hr.symm ▸ h₁
    · exact ⟨⟨d, ⟨hd, hr⟩⟩, rfl⟩

/-- Deleting the peeled edge and opening the cut does not remove any vertex
from the image. -/
theorem contactProjection_surjective : Function.Surjective (contactProjection h) := by
  intro x
  obtain ⟨d, rfl⟩ := Quotient.exists_rep x
  obtain ⟨y, hy⟩ := surviving_origin d
  exact ⟨(A.openContact h).origin y, hy⟩

private theorem contactProjection_adj {x y : (A.openContact h).Vertex}
    (he : (A.openContact h).graph.Adj x y) :
    A.graph.dist (contactProjection h x) (contactProjection h y) ≤ 1 := by
  rw [RootedMap.graph, SimpleGraph.fromRel_adj] at he
  rcases he.2 with ⟨d, hd, he⟩ | ⟨d, hd, he⟩
  · rw [← hd, ← he]
    change A.graph.dist (A.origin d.val) (A.target d.val) ≤ 1
    exact UIPT.graph_dist_edge A.toRootedMap d.val
  · rw [← hd, ← he, SimpleGraph.dist_comm]
    change A.graph.dist (A.origin d.val) (A.target d.val) ≤ 1
    exact UIPT.graph_dist_edge A.toRootedMap d.val

/-- A path in the opened disk projects to endpoints at no greater distance. -/
theorem contactProjection_dist_le (x y : (A.openContact h).Vertex) :
    A.graph.dist (contactProjection h x) (contactProjection h y) ≤
      (A.openContact h).graph.dist x y := by
  let T := A.openContact h
  have hreach : T.graph.Reachable x y := PeelingD2.graph_reachable x y
  obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_dist
  rw [← hw]
  clear hw hreach
  change _ ≤ w.length
  induction w with
  | nil => simp
  | @cons x z y hd w ih =>
    have htriangle := (PeelingD2.graph_reachable (contactProjection h z)
      (contactProjection h y)).dist_triangle_right (contactProjection h x)
    simpa [Nat.add_comm] using htriangle.trans (Nat.add_le_add (contactProjection_adj h hd) ih)

/-- Any subset of the opened disk loses at most one vertex under projection. -/
theorem contactProjection_ncard_le (S : Set (A.openContact h).Vertex) :
    S.ncard ≤ (contactProjection h '' S).ncard + 1 := by
  let : Finite (A.openContact h).Dart := inferInstanceAs (Finite A.Remaining)
  let : Finite (A.openContact h).Vertex := Quotient.finite _
  let : Finite A.Vertex := Quotient.finite _
  let f := contactProjection h
  have hsurj := contactProjection_surjective h
  have hwhole : (f '' S ∪ f '' Sᶜ).ncard = Nat.card A.Vertex := by
    rw [← image_union, union_compl_self, image_univ, hsurj.range_eq, ncard_univ]
  have hu := Set.ncard_union_le (f '' S) (f '' Sᶜ)
  have hc := Set.ncard_image_le (s := Sᶜ) (f := f)
  have hs := Set.ncard_union_eq (disjoint_compl_right : Disjoint S Sᶜ)
  rw [union_compl_self, ncard_univ] at hs
  have hv := (A.openContact_euler_counts h).1
  change S.ncard ≤ (f '' S).ncard + 1
  omega

/-- The origin of the dart opposite the opened disk root is one copy of the contact. -/
theorem contactProjection_boundary :
    contactProjection h ((A.openContact h).origin
      ((A.openContact h).edge (A.openContact h).root)) = A.origin A.deleted.t2.val := rfl

/-- An opened ball around the contact lies in an annular ball of the radius
increased by the distance to the contact. Its volume can exceed that ball's
volume by at most one. -/
theorem contact_ball_ncard_le (x : A.Vertex) (r R : ℕ)
    (hd : A.graph.dist x (A.origin A.deleted.t2.val) + r ≤ R) :
    (vertexBall (A.openContact h).graph
      ((A.openContact h).origin ((A.openContact h).edge (A.openContact h).root)) r).ncard ≤
      (vertexBall A.graph x R).ncard + 1 := by
  let T := A.openContact h
  let o := T.origin (T.edge T.root)
  let S := vertexBall T.graph o r
  let : Finite A.Vertex := Quotient.finite _
  have hs : contactProjection h '' S ⊆ vertexBall A.graph x R := by
    rintro y ⟨z, hz, rfl⟩
    have hdist := contactProjection_dist_le h o z
    have ho : contactProjection h o = A.origin A.deleted.t2.val := contactProjection_boundary h
    change T.graph.dist o z ≤ r at hz
    change A.graph.dist x (contactProjection h z) ≤ R
    have ht := (PeelingD2.graph_reachable (contactProjection h o)
      (contactProjection h z)).dist_triangle_right x
    rw [ho] at ht
    exact ht.trans ((Nat.add_le_add_left ((ho ▸ hdist).trans hz) _).trans hd)
  exact (contactProjection_ncard_le h S).trans (Nat.add_le_add_right (Set.ncard_le_ncard hs) 1)

/-- If the annular ball is small and the contact is within the available distance
budget, the opened disk has a small ball at boundary index one. -/
theorem contact_boundarySmallBall (x : A.Vertex) {r R s : ℕ} (hs : 1 ≤ s)
    (hd : A.graph.dist x (A.origin A.deleted.t2.val) + r ≤ R)
    (hb : (vertexBall A.graph x R).ncard ≤ s ^ 4)
    (hp : 1 < (A.openContact h).perimeter) :
    A.openContact h ∈ LemmaF.boundarySmallBall 1 r (2 * s) := by
  let T := A.openContact h
  let d := T.vertex.symm (T.edge T.root)
  have he : T.origin d = T.origin (T.edge T.root) := by
    have hh := sc_step T.vertex d
    have hv : T.vertex d = T.edge T.root := Equiv.apply_symm_apply _ _
    rw [hv] at hh
    exact Quotient.sound hh
  have hn : (vertexBall T.graph (T.origin (T.edge T.root)) r).ncard ≤ s ^ 4 + 1 :=
    (contact_ball_ncard_le h x r R hd).trans (Nat.add_le_add_right hb 1)
  have hscale : s ^ 4 + 1 ≤ (2 * s) ^ 4 := by
    have hs' : 1 ≤ s ^ 4 := Nat.one_le_pow _ _ hs
    rw [mul_pow]
    omega
  have hi : 1 < T.boundary.length := by simpa [RootedMap.boundary] using hp
  refine ⟨d, ?_, ?_⟩
  · rw [List.getElem?_eq_getElem hi]
    congr 1
    rw [show T.boundary[1] = (fun x => T.vertex.symm (T.edge x))^[1] T.root by
      exact PeelingD2.getElem_boundary hi]
    rfl
  · change (vertexBall T.graph (T.origin d) r).ncard ≤ _
    rw [he]
    exact hn.trans hscale

end StageB.Corollary26.Annulus
end PlanarMapsGrowthFragmentations
