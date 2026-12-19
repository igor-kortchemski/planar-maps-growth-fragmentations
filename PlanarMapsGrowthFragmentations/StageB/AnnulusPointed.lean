/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.AnnulusCounting
public import PercolationLooptrees.Proofs.Shared.CapBall

/-!
# Opening a pointed disk at an interior dart

Slit the marked edge and insert the monogon gadget. The old outer boundary
and its root are preserved.
-/

@[expose] public section

open Set Equiv Equiv.Perm BGW.RandomMaps PercolationLooptrees.Proofs
open PercolationLooptrees.Peeling
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace StageB.Corollary26

/-- A finite rooted disk together with a dart whose origin is interior. -/
structure PointedDisk where
  disk : Triangulation
  finite : Finite disk.Dart
  mark : disk.Dart
  interior : disk.origin mark ∉ disk.boundaryVertices

namespace PointedDisk

variable (P : PointedDisk)

instance : Finite P.disk.Dart := P.finite

/-- The carrier used for the slit construction at the marked dart. -/
def slitCarrier : Cap.AMap P.disk.Dart := ⟨P.disk.edge, P.disk.vertex, P.mark⟩

theorem slitCarrier_valid : P.slitCarrier.Valid :=
  RootStep.carrier_valid P.disk

/-- The cap, retaining the original disk root as outer root. -/
noncomputable def capCarrier : AMap (P.disk.Dart ⊕ Fin 4) :=
  let X := Cap.cap P.slitCarrier
  ⟨X.edge, X.vertex, Sum.inl P.disk.root⟩

theorem capCarrier_valid : P.capCarrier.Valid :=
  Cap.cap_valid P.slitCarrier P.disk.edge_edge P.disk.edge_ne P.slitCarrier_valid

private theorem mark_ne_root : P.mark ≠ P.disk.root := by
  intro h
  apply P.interior
  have he : P.disk.face (P.disk.edge P.disk.root) = P.disk.vertex P.disk.root := by
    change P.disk.vertex (P.disk.edge (P.disk.edge P.disk.root)) = _
    rw [P.disk.edge_edge]
  have hv : P.disk.origin (P.disk.vertex P.disk.root) = P.disk.origin P.disk.root :=
    Quotient.sound (sc_step _ _).symm
  exact ⟨P.disk.vertex P.disk.root, hv.trans (congrArg P.disk.origin h.symm),
    he ▸ PeelingD2.leftFace_face (P.disk.edge P.disk.root)⟩

private theorem mark_ne_reverse_root : P.mark ≠ P.disk.edge P.disk.root := by
  intro h
  exact P.interior ⟨P.disk.edge P.disk.root, congrArg P.disk.origin h.symm, rfl⟩

/-- The dart opposite the outer root is unchanged by the slit. -/
theorem cap_outer_root_reverse : P.capCarrier.edge P.capCarrier.root =
    Sum.inl (P.disk.edge P.disk.root) := by
  change Cap.glueEdge P.slitCarrier Cap.capαG 1 (Sum.inl P.disk.root) = _
  apply Cap.glueEdge_inl_other
  · exact P.mark_ne_root.symm
  · intro h
    apply P.mark_ne_reverse_root
    exact (P.disk.edge_edge P.mark).symm.trans (congrArg P.disk.edge h.symm)

theorem cap_face :
    P.capCarrier.face = Perm.sumCongr P.disk.face Cap.capφG :=
  Cap.cap_face P.slitCarrier P.disk.edge_edge

/-- The original outer boundary darts are exactly the old darts in the outer face
of the capped map. -/
theorem cap_outer_iff (d : P.disk.Dart ⊕ Fin 4) :
    P.capCarrier.IsExt d ↔ ∃ e, d = Sum.inl e ∧ P.disk.leftFace e = P.disk.externalFace := by
  unfold AMap.IsExt
  rw [P.cap_outer_root_reverse, P.cap_face, Cap.sumCongr_sameCycle_inl]
  exact exists_congr fun e => and_congr_right fun _ =>
    ⟨fun h => Quotient.sound h.symm, fun h => (Quotient.exact h).symm⟩

/-- The cap's inner root has the new monogon on its right. -/
theorem cap_inner_root_reverse : P.capCarrier.edge (Sum.inr 2) = Sum.inr 3 :=
  Cap.cap_edge_inr2 P.slitCarrier

theorem cap_inner_iff (d : P.disk.Dart ⊕ Fin 4) :
    P.capCarrier.face.SameCycle (Sum.inr 3) d ↔ d = Sum.inr 3 := by
  rw [P.cap_face, Cap.sumCongr_sameCycle_inr]
  have hfix : Cap.capφG 3 = 3 := by decide
  exact ⟨fun ⟨e, he, hs⟩ => he.trans (congrArg Sum.inr (hs.eq_of_left hfix).symm),
    fun he => ⟨3, he, SameCycle.refl _ _⟩⟩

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

/-- Projection from the slit preserves vertex-orbit membership. -/
theorem cap_vertex_proj {a b : P.disk.Dart ⊕ Fin 4}
    (h : P.capCarrier.vertex.SameCycle a b) :
    P.disk.vertex.SameCycle (CapBall.capProj P.slitCarrier a)
      (CapBall.capProj P.slitCarrier b) :=
  (sameVertex_iff P.slitCarrier _ _).mp
    (CapBall.UP12b.cap_sameVertex_proj_up P.slitCarrier P.disk.edge_edge P.disk.edge_ne
      ((sameVertex_iff (Cap.cap P.slitCarrier) _ _).mpr h))

/-- The slit preserves the vertex orbits of original darts. -/
theorem cap_vertex_lift {a b : P.disk.Dart} (h : P.disk.vertex.SameCycle a b) :
    P.capCarrier.vertex.SameCycle (Sum.inl a) (Sum.inl b) :=
  (sameVertex_iff (Cap.cap P.slitCarrier) _ _).mp
    (CapBall.UP12b.cap_sameVertex_lift_up P.slitCarrier P.disk.edge_edge P.disk.edge_ne
      ((sameVertex_iff P.slitCarrier _ _).mpr h))

/-- Rooted map underlying the annulus obtained by opening the pointed disk. -/
noncomputable def cappedMap : RootedMap := RootStep.realizeMap P.capCarrier P.capCarrier_valid

theorem cappedMap_finitePlanar : P.cappedMap.IsFinitePlanar := by
  let : Finite P.cappedMap.Dart := inferInstanceAs (Finite (P.disk.Dart ⊕ Fin 4))
  refine ⟨inferInstance, ?_⟩
  have h := P.capCarrier_valid.2.2.2
  change 2 * (Nat.card P.cappedMap.Vertex + Nat.card P.cappedMap.Face) =
    Nat.card P.cappedMap.Dart + 4 at h
  rw [PeelingD2.card_dart] at h
  omega

/-- All faces of the cap other than its two boundaries are triangles. -/
theorem cap_tri (d : P.disk.Dart ⊕ Fin 4) (hout : ¬ P.capCarrier.IsExt d)
    (hin : d ≠ Sum.inr 3) : Nat.card {e // P.capCarrier.face.SameCycle d e} = 3 := by
  rw [P.cap_face]
  rcases d with d | i
  · have hn : P.disk.leftFace d ≠ P.disk.externalFace :=
      fun h => hout ((P.cap_outer_iff _).mpr ⟨d, rfl, h⟩)
    have hc := P.disk.triangle d hn
    have hcard : Nat.card {e // P.disk.face.SameCycle d e} = 3 := by
      rw [← hc]
      exact Nat.card_congr (Equiv.subtypeEquivRight
        (fun _ => ⟨fun h => Quotient.sound h.symm, fun h => (Quotient.exact h).symm⟩))
    rw [← hcard, ← card_inl_class (β := Fin 4) (fun e => P.disk.face.SameCycle d e)]
    exact Nat.card_congr (Equiv.subtypeEquivRight
      (Cap.sumCongr_sameCycle_inl P.disk.face Cap.capφG d))
  · rw [Cap.card_sameCycle_eq_three_iff]
    fin_cases i <;> first
      | exact (hin rfl).elim
      | (refine ⟨?_, ?_, ?_⟩ <;> simp only [Perm.sumCongr_apply, _root_.Sum.map_inr,
          ne_eq, Sum.inr.injEq] <;> decide)

/-- Open the marked disk into an annulus with the cap monogon as inner boundary. -/
noncomputable def toAnnulus : Annulus := by
  let M := P.cappedMap
  have hout (d : M.Dart) :
      M.leftFace d = M.externalFace ↔ P.capCarrier.IsExt d :=
    ⟨fun h => (Quotient.exact h).symm, fun h => Quotient.sound h.symm⟩
  have hin (d : M.Dart) :
      M.leftFace d = M.leftFace (M.edge (Sum.inr 2)) ↔ d = Sum.inr 3 := by
    change M.leftFace d = M.leftFace (P.capCarrier.edge (Sum.inr 2)) ↔ _
    rw [P.cap_inner_root_reverse]
    exact ⟨fun h => (P.cap_inner_iff d).mp (Quotient.exact h).symm,
      fun h => Quotient.sound ((P.cap_inner_iff d).mpr h).symm⟩
  refine ⟨M, P.cappedMap_finitePlanar, Sum.inr 2, ?_, ?_, ?_, ?_⟩
  · apply Set.disjoint_left.mpr
    rintro v ⟨d, rfl, hd⟩ ⟨e, he, hde⟩
    obtain ⟨f, rfl, hf⟩ := (P.cap_outer_iff d).mp ((hout d).mp hd)
    obtain rfl := (hin e).mp he
    have hs : P.capCarrier.vertex.SameCycle (Sum.inr 3) (Sum.inl f) := Quotient.exact hde
    have hproj := P.cap_vertex_proj hs
    exact P.interior ⟨f, Quotient.sound hproj.symm, hf⟩
  · intro d hd e he hde
    obtain ⟨a, rfl, ha⟩ := (P.cap_outer_iff d).mp ((hout d).mp hd)
    obtain ⟨b, rfl, hb⟩ := (P.cap_outer_iff e).mp ((hout e).mp he)
    exact congrArg Sum.inl (P.disk.simple ha hb (Quotient.sound
      (P.cap_vertex_proj (Quotient.exact hde))))
  · intro d hd e he _
    exact ((hin d).mp hd).trans ((hin e).mp he).symm
  · intro F h₁ h₂
    obtain ⟨d, rfl⟩ := Quotient.exists_rep F
    have hd₁ : ¬ P.capCarrier.IsExt d := fun h => h₁ ((hout d).mpr h)
    have hd₂ : d ≠ Sum.inr 3 := fun h => h₂ ((hin d).mpr h)
    rw [← P.cap_tri d hd₁ hd₂]
    exact Nat.card_congr (Equiv.subtypeEquivRight
      (fun _ => ⟨fun h => (Quotient.exact h).symm, fun h => Quotient.sound h.symm⟩))

/-- Opening adds an inner monogon, preserving the old perimeter and reducing
the weighted volume by one. -/
theorem toAnnulus_size :
    P.toAnnulus.innerPerimeter = 1 ∧ P.toAnnulus.perimeter = P.disk.perimeter ∧
      P.toAnnulus.volume + 1 = P.disk.innerVertices := by
  let A := P.toAnnulus
  have hp : A.perimeter = P.disk.perimeter := by
    rw [← RootStep.carrier_perim A.toRootedMap]
    change P.capCarrier.perim = Nat.card {d // P.disk.leftFace d = P.disk.externalFace}
    rw [← card_inl_class (β := Fin 4) (fun d => P.disk.leftFace d = P.disk.externalFace)]
    exact Nat.card_congr (Equiv.subtypeEquivRight P.cap_outer_iff)
  have hi : A.innerPerimeter = 1 := by
    change Nat.card {d // A.leftFace d = A.leftFace (A.edge A.innerRoot)} = 1
    have hset : ∀ d : A.Dart, A.leftFace d = A.leftFace (A.edge A.innerRoot) ↔ d = Sum.inr 3 := by
      intro d
      change A.leftFace d = A.leftFace (P.capCarrier.edge (Sum.inr 2)) ↔ _
      rw [P.cap_inner_root_reverse]
      exact ⟨fun h => (P.cap_inner_iff d).mp (Quotient.exact h).symm,
        fun h => Quotient.sound ((P.cap_inner_iff d).mpr h).symm⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight hset)]
    exact Set.ncard_singleton _
  have hv : Nat.card A.Vertex = Nat.card P.disk.Vertex :=
    Cap.cap_nV P.slitCarrier P.disk.edge_edge P.disk.edge_ne
  have hc := (RootStep.carrier P.disk.toRootedMap).card_vertex_eq
    ((RootStep.carrier_simple P.disk.toRootedMap).mpr P.disk.simple)
  rw [RootStep.carrier_inner, RootStep.carrier_perim] at hc
  change Nat.card P.disk.Vertex = P.disk.innerVertices + P.disk.perimeter at hc
  have ha := A.card_vertices
  refine ⟨hi, hp, ?_⟩
  change A.volume + 1 = P.disk.innerVertices
  omega

/-- The vertex bijection sends a dart's origin to the origin of its copy after the slit. -/
noncomputable def capVertices : P.disk.Vertex ≃ P.toAnnulus.Vertex := by
  let f : P.disk.Vertex → P.toAnnulus.Vertex := Quotient.lift
    (fun d => P.toAnnulus.origin (Sum.inl d)) (fun _ _ h => Quotient.sound (P.cap_vertex_lift h))
  refine Equiv.ofBijective f ?_
  have hi : Function.Injective f := by
    intro x y
    induction x using Quotient.inductionOn with
    | _ d =>
      induction y using Quotient.inductionOn with
      | _ e =>
        intro h
        exact Quotient.sound (P.cap_vertex_proj (Quotient.exact h))
  have hcard : Nat.card P.toAnnulus.Vertex ≤ Nat.card P.disk.Vertex :=
    (Cap.cap_nV P.slitCarrier P.disk.edge_edge P.disk.edge_ne).le
  let : Finite P.disk.Vertex := Quotient.finite _
  let : Finite P.toAnnulus.Vertex := Quotient.finite _
  exact hi.bijective_of_nat_card_le hcard

/-- The vertex bijection identifies the new dart's origin with that of its projected dart. -/
theorem capVertices_proj (d : P.toAnnulus.Dart) :
    P.capVertices (P.disk.origin (CapBall.capProj P.slitCarrier d)) = P.toAnnulus.origin d := by
  obtain ⟨x, hx⟩ := P.capVertices.surjective (P.toAnnulus.origin d)
  obtain ⟨e, rfl⟩ := Quotient.exists_rep x
  have he : P.toAnnulus.origin (Sum.inl e) = P.toAnnulus.origin d := hx
  exact (congrArg P.capVertices (Quotient.sound (P.cap_vertex_proj
    (Quotient.exact he.symm)))).trans hx

/-- The inner root of the annulus lies at the original marked vertex. -/
theorem capVertices_innerRoot :
    P.capVertices (P.disk.origin P.mark) = P.toAnnulus.origin P.toAnnulus.innerRoot :=
  P.capVertices_proj (Sum.inr 2)

/-- Slitting the marked edge and adding the monogon preserves the simple graph. -/
noncomputable def capGraph : P.disk.graph ≃g P.toAnnulus.graph where
  toEquiv := P.capVertices
  map_rel_iff' := by
    intro x y
    have hlift (a b : P.disk.Vertex) :
        (∃ d : P.disk.Dart, P.disk.origin d = a ∧ P.disk.target d = b) →
        ∃ d : P.toAnnulus.Dart, P.toAnnulus.origin d = P.capVertices a ∧
          P.toAnnulus.target d = P.capVertices b := by
      rintro ⟨d, rfl, rfl⟩
      refine ⟨Sum.inl d, rfl, ?_⟩
      exact Quotient.sound ((sameVertex_iff (Cap.cap P.slitCarrier) _ _).mp
        (CapBall.UP12b.cap_edge_sameVertex_up P.slitCarrier P.disk.edge_edge P.disk.edge_ne d))
    have hproj (a b : P.disk.Vertex) (hne : a ≠ b) :
        (∃ d : P.toAnnulus.Dart, P.toAnnulus.origin d = P.capVertices a ∧
          P.toAnnulus.target d = P.capVertices b) →
        ∃ d : P.disk.Dart, P.disk.origin d = a ∧ P.disk.target d = b := by
      rintro ⟨d, ha, hb⟩
      let π := CapBall.capProj P.slitCarrier
      have ha' : P.disk.origin (π d) = a := P.capVertices.injective
        ((P.capVertices_proj d).trans ha)
      have hb' : P.disk.origin (π (P.toAnnulus.edge d)) = b := P.capVertices.injective
        ((P.capVertices_proj (P.toAnnulus.edge d)).trans hb)
      rcases CapBall.UP12b.cap_edge_proj_up P.slitCarrier P.disk.edge_edge P.disk.edge_ne d
        with h | h
      · exact ⟨π d, ha', (congrArg P.disk.origin h).symm.trans hb'⟩
      · exact (hne (ha'.symm.trans ((congrArg P.disk.origin h).symm.trans hb'))).elim
    change P.toAnnulus.graph.Adj (P.capVertices x) (P.capVertices y) ↔ P.disk.graph.Adj x y
    simp only [RootedMap.graph, SimpleGraph.fromRel_adj, ne_eq, Equiv.apply_eq_iff_eq]
    exact ⟨fun ⟨hne, h⟩ => ⟨hne, h.imp (hproj x y hne) (hproj y x (Ne.symm hne))⟩,
      fun ⟨hne, h⟩ => ⟨hne, h.imp (hlift x y) (hlift y x)⟩⟩

/-- An isomorphism of the two rooted cap annuli recovers a rooted isomorphism
of the original disks preserving the marked dart. -/
theorem iso_of_toAnnulus_iso {P Q : PointedDisk} (h : P.toAnnulus.Iso Q.toAnnulus) :
    ∃ f : Counting.MapIso P.disk.toRootedMap Q.disk.toRootedMap, f.darts P.mark = Q.mark := by
  obtain ⟨e, he⟩ := h
  let E : P.disk.Dart ⊕ Fin 4 ≃ Q.disk.Dart ⊕ Fin 4 := e.darts
  have he₂ : E (Sum.inr 2) = Sum.inr 2 := he
  have hface (x : P.disk.Dart ⊕ Fin 4) :
      E (P.capCarrier.face x) = Q.capCarrier.face (E x) := e.face x
  have hedge (x : P.disk.Dart ⊕ Fin 4) :
      E (P.capCarrier.edge x) = Q.capCarrier.edge (E x) := e.edge x
  have he₀ : E (Sum.inr 0) = Sum.inr 0 := by
    have hh := hface (Sum.inr 2)
    rw [he₂, P.cap_face, Q.cap_face] at hh
    exact hh
  have he₁ : E (Sum.inr 1) = Sum.inr 1 := by
    have hh := hface (Sum.inr 0)
    rw [he₀, P.cap_face, Q.cap_face] at hh
    exact hh
  have he₃ : E (Sum.inr 3) = Sum.inr 3 := by
    have hh := hedge (Sum.inr 2)
    rwa [he₂, P.cap_inner_root_reverse, Q.cap_inner_root_reverse] at hh
  have hG (i : Fin 4) : E (Sum.inr i) = Sum.inr i := by
    fin_cases i <;> assumption
  have hleft (x : P.disk.Dart) : ∃ y, E (Sum.inl x) = Sum.inl y := by
    cases hh : E (Sum.inl x) with
    | inl y => exact ⟨y, rfl⟩
    | inr i => exact (Sum.inl_ne_inr (E.injective (hh.trans (hG i).symm))).elim
  choose f hf using hleft
  have hfinj : Function.Injective f := by
    intro x y heq
    exact Sum.inl_injective (E.injective ((hf x).trans ((congrArg Sum.inl heq).trans (hf y).symm)))
  have hfsurj : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := E.surjective (Sum.inl y)
    rcases x with x | i
    · exact ⟨x, Sum.inl_injective ((hf x).symm.trans hx)⟩
    · exact (Sum.inl_ne_inr (hx.symm.trans (hG i))).elim
  have hmark (S : PointedDisk) : S.capCarrier.edge (Sum.inr 1) = Sum.inl S.mark :=
    Cap.glueEdge_inr_g₀ S.slitCarrier Cap.capαG 1 (S.disk.edge_edge _) (S.disk.edge_ne _)
  have hrev (S : PointedDisk) :
      S.capCarrier.edge (Sum.inr 0) = Sum.inl (S.disk.edge S.mark) := by
    have hh := Cap.glueEdge_inr_αG S.slitCarrier Cap.capαG 1
      (Cap.capαG_invol 1) (Cap.capαG_ne 1)
    rw [show Cap.capαG 1 = 0 by decide] at hh
    exact hh
  have hfm : f P.mark = Q.mark := by
    have hh := hedge (Sum.inr 1)
    rw [he₁, hmark P, hmark Q, hf] at hh
    exact Sum.inl_injective hh
  have hfr : f (P.disk.edge P.mark) = Q.disk.edge Q.mark := by
    have hh := hedge (Sum.inr 0)
    rw [he₀, hrev P, hrev Q, hf] at hh
    exact Sum.inl_injective hh
  have hroot : f P.disk.root = Q.disk.root :=
    Sum.inl_injective ((hf P.disk.root).symm.trans e.root)
  have hfedge (x : P.disk.Dart) : f (P.disk.edge x) = Q.disk.edge (f x) := by
    by_cases hm : x = P.mark
    · rw [hm, hfm, hfr]
    by_cases hr : x = P.disk.edge P.mark
    · rw [hr, hfr, P.disk.edge_edge, Q.disk.edge_edge, hfm]
    have hkeep (S : PointedDisk) (d : S.disk.Dart)
        (ha : d ≠ S.mark) (hb : d ≠ S.disk.edge S.mark) :
        S.capCarrier.edge (Sum.inl d) = Sum.inl (S.disk.edge d) :=
      Cap.glueEdge_inl_other S.slitCarrier Cap.capαG 1 ha hb
    have hh := hedge (Sum.inl x)
    rw [hf, hkeep P x hm hr,
      hkeep Q (f x) (hfm ▸ hfinj.ne hm) (hfr ▸ hfinj.ne hr), hf] at hh
    exact Sum.inl_injective hh
  have hfface (x : P.disk.Dart) : f (P.disk.face x) = Q.disk.face (f x) := by
    have hh := hface (Sum.inl x)
    rw [P.cap_face, Q.cap_face, hf] at hh
    change E (Sum.inl (P.disk.face x)) = Sum.inl (Q.disk.face (f x)) at hh
    exact Sum.inl_injective ((hf (P.disk.face x)).symm.trans hh)
  have hfvertex (x : P.disk.Dart) : f (P.disk.vertex x) = Q.disk.vertex (f x) := by
    have hh := hfface (P.disk.edge x)
    change f (P.disk.vertex (P.disk.edge (P.disk.edge x))) =
      Q.disk.vertex (Q.disk.edge (f (P.disk.edge x))) at hh
    rwa [hfedge, P.disk.edge_edge, Q.disk.edge_edge] at hh
  exact ⟨⟨Equiv.ofBijective f ⟨hfinj, hfsurj⟩, hroot, hfedge, hfvertex⟩, hfm⟩

end PointedDisk
end StageB.Corollary26
end PlanarMapsGrowthFragmentations
