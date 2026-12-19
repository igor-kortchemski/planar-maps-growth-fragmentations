/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.AnnulusUnconePeel
public import PlanarMapsGrowthFragmentations.StageB.LemmaH3ContactRegion
public import PlanarMapsGrowthFragmentations.StageB.LemmaH3Contact
public import PlanarMapsGrowthFragmentations.StageB.LemmaH1Encoding

/-!
# The opened polygon at an actual first contact

The layer exploration exposes the contact in its annular hole. Rooting
that annulus at the selected dart and opening it gives the polygon used
for the terminal H1 code.
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus

open AnnulusCone PeelingD2 WithHoles Amplification

/-- At first contact the selected dart is the inner root of an annular
filling, whose third vertex maps to the exposed outer vertex. -/
theorem first_touch_annular_root (A : Annulus) (B : PeelingAlgorithm)
    {n : ℕ} {d : A.coneDisk.Dart} (hd : B.next A.coneDisk (B.explore A.coneDisk n) = some d)
    {x : A.Vertex} (hx : x ∈ A.boundaryVertices)
    (hnew : A.coneVertex x ∈ (B.explore A.coneDisk (n + 1)).vertices)
    (hn : ∀ z ∈ A.boundaryVertices, A.coneVertex z ∉ (B.explore A.coneDisk n).vertices) :
    ∃ c ∈ (B.explore A.coneDisk n).holes, ∃ D : Annulus,
      D.perimeter = A.perimeter ∧ D.innerPerimeter = c.length ∧
        ∃ (e : D.graph →g A.graph), Function.Injective e ∧
          e (D.origin D.deleted.t2.val) = x ∧ Nonempty D.FirstContact := by
  let T := A.coneDisk
  let H := B.explore T n
  obtain ⟨c, hc, hdc, K, hcut⟩ := A.first_touch_coneRegion B hd hx hnew hn
  obtain ⟨a, rfl, ha, hx'⟩ := A.first_touch_old_triangle B hd hx hnew hn
  let da : ConeRegion.Old A c := ⟨a, K.encloses.mem_fillDarts hdc⟩
  let D := K.uncapped hcut
  have he : D.leftFace (D.edge da) = D.innerFace := by
    change K.uncappedMap.leftFace (K.oldEdge da) =
      K.uncappedMap.leftFace (K.oldEdge K.innerRoot)
    apply (K.innerFace_iff (K.oldEdge da)).mpr
    change old A.coneBase (A.edge (A.edge a)) ∈ c
    rwa [A.edge_edge]
  let U := D.rerootInner da he
  have hs := D.rerootInner_size da he
  have hf : ¬ T.edge (old A.coneBase a) ∈ c := by
    intro hf
    have hv := valid_of_reachable (explore_reachable B T n)
    have hside := hv.right_side c hc _ hf
    rw [T.edge_edge (show T.Dart from old A.coneBase a)] at hside
    have hsame := vertices_peel_of_side hside
    have hn' := hn x hx
    apply hn'
    change _ ∈ H.vertices
    rw [← hsame, ← explore_succ_of_some hd]
    exact hnew
  have hi : T.leftFace (old A.coneBase a) ∈ T.inside c :=
    leftFace_mem_inside hdc hf
  have hnr : ¬ Hole A.coneBase a := mt (A.coneBase_hole _).mp ha
  have hd₁ : (K.oldFace da).val = A.face a := K.oldFace_val_of_inside da hnr hi
  have hnr' : ¬ Hole A.coneBase (K.oldFace da).val := by
    rw [hd₁]
    exact mt (hole_face _ _).mp hnr
  have hi' : T.leftFace (old A.coneBase (K.oldFace da).val) ∈ T.inside c := by
    rw [hd₁]
    have hh := leftFace_face (T := T.toRootedMap) (old A.coneBase a)
    change T.leftFace ((cone A.coneBase).face (old A.coneBase a)) = _ at hh
    rw [cone_face_old, dite_eq_right hnr] at hh
    exact hh.symm ▸ hi
  have hd₂ := K.oldFace_val_of_inside (K.oldFace da) hnr' hi'
  rw [hd₁] at hd₂
  have hdU : U.deleted.t2.val = K.oldFace (K.oldFace da) := by
    rw [U.deleted_t2_val]
    change K.carrier.face (K.carrier.face da) = _
    rw [K.carrier_face]
  have hproject : K.vertexEmbedding (U.origin U.deleted.t2.val) = x := by
    rw [hdU]
    change A.origin (K.oldFace (K.oldFace da)).val = x
    rwa [hd₂]
  have hcontact : U.origin U.deleted.t2.val ∈ U.boundaryVertices := by
    obtain ⟨z, hz, hz'⟩ := hx
    let y := K.rimDart ⟨z, (A.coneBase_hole _).mpr hz'⟩
    refine ⟨y, ?_, (K.exterior_iff y).mpr hz'⟩
    apply K.vertexEmbedding.injective
    change A.origin z = K.vertexEmbedding (U.origin U.deleted.t2.val)
    exact hz.trans hproject.symm
  have hlen : D.innerPerimeter = c.length := by
    obtain ⟨G, hG, _⟩ := K.uncapped_isFilling hcut
    exact D.coneDisk_perimeter.symm.trans hG.length.symm
  exact ⟨c, hc, U, hs.2.1.trans (K.uncapped_perimeter hcut), hs.1.trans hlen, K.graphHom,
    K.vertexEmbedding.injective, hproject, firstContact_of_outer U hcontact⟩

/-- The opened terminal polygon has a small ball when the original bad ball
contains all vertices within the remaining radius of the contact. -/
theorem contact_smallBall_of_embedding {A D : Annulus} (h : D.FirstContact)
    (e : D.graph →g A.graph) (he : Function.Injective e)
    (x : A.Vertex) {R r s : ℕ} (hs : 1 ≤ s)
    (hbudget : A.graph.dist x (e (D.origin D.deleted.t2.val)) + r ≤ R)
    (hball : (vertexBall A.graph x R).ncard ≤ s ^ 4)
    (hp : 1 < (D.openContact h).perimeter) :
    D.openContact h ∈ LemmaF.boundarySmallBall 1 r (2 * s) := by
  let T := D.openContact h
  let o := T.origin (T.edge T.root)
  let S := vertexBall T.graph o r
  let f := contactProjection h
  have : Finite A.Vertex := Quotient.finite _
  have hem (z v : D.Vertex) : A.graph.dist (e z) (e v) ≤ D.graph.dist z v := by
    obtain ⟨w, hw⟩ := (graph_reachable z v).exists_walk_length_eq_dist
    exact (SimpleGraph.dist_le (w.map e)).trans_eq (by rw [SimpleGraph.Walk.length_map, hw])
  have hsub : e '' (f '' S) ⊆ vertexBall A.graph x R := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hl := (hem (f o) (f z)).trans (contactProjection_dist_le h o z)
    change T.graph.dist o z ≤ r at hz
    have hh := (graph_reachable (e (f o)) (e (f z))).dist_triangle_right x
    have hfo : f o = D.origin D.deleted.t2.val := contactProjection_boundary h
    rw [hfo] at hh
    exact hh.trans ((Nat.add_le_add_left (hl.trans hz) _).trans (hfo.symm ▸ hbudget))
  have hcnt := (Set.ncard_le_ncard hsub).trans hball
  rw [Set.ncard_image_of_injective _ he] at hcnt
  have hvol := (contactProjection_ncard_le h S).trans (Nat.add_le_add_right hcnt 1)
  have hscale : s ^ 4 + 1 ≤ (2 * s) ^ 4 := by
    have hs' : 1 ≤ s ^ 4 := Nat.one_le_pow _ _ hs
    rw [mul_pow]
    omega
  let d := T.vertex.symm (T.edge T.root)
  have hd : T.origin d = o := by
    have hh := origin_vertex_step (T := T.toRootedMap) d
    change T.origin (T.vertex (T.vertex.symm (T.edge T.root))) = T.origin d at hh
    rw [Equiv.apply_symm_apply] at hh
    exact hh.symm
  have hlen : 1 < T.boundary.length := by simpa [RootedMap.boundary] using hp
  refine ⟨d, ?_, ?_⟩
  · rw [List.getElem?_eq_getElem hlen]
    congr 1
    exact getElem_boundary hlen
  · change (vertexBall T.graph (T.origin d) r).ncard ≤ _
    rw [hd]
    exact hvol.trans hscale

/-- An actual first-contact peel before the layer cutoff gives a terminal
polygon whose index-one ball is small at half the original radius. -/
theorem first_touch_small_terminal (A : Annulus) (B : PeelingAlgorithm) (hB : B.IsLayers)
    (h₁ : A.innerPerimeter = 1) {n R s : ℕ} (hR : 6 ≤ R) (hs : 1 ≤ s)
    (hball : (vertexBall A.graph (A.origin A.innerRoot) R).ncard ≤ s ^ 4)
    (hcutoff : (n : WithTop ℕ) < B.theta (R / 3) A.coneDisk)
    {d : A.coneDisk.Dart} (hd : B.next A.coneDisk (B.explore A.coneDisk n) = some d)
    {x : A.Vertex} (hx : x ∈ A.boundaryVertices)
    (hnew : A.coneVertex x ∈ (B.explore A.coneDisk (n + 1)).vertices)
    (hn : ∀ z ∈ A.boundaryVertices, A.coneVertex z ∉ (B.explore A.coneDisk n).vertices) :
    ∃ c ∈ (B.explore A.coneDisk n).holes, ∃ (D : Annulus) (hD : D.FirstContact),
      D.perimeter = A.perimeter ∧ D.innerPerimeter = c.length ∧
        D.openContact hD ∈ LemmaF.boundarySmallBall 1 (R / 2) (2 * s) := by
  obtain ⟨c, hc, D, hDp, hDk, e, he, hx', ⟨hD⟩⟩ :=
    A.first_touch_annular_root B hd hx hnew hn
  have hdist := (A.first_touch_dist B hB h₁ hcutoff hx hnew hn).1
  have hb : A.graph.dist (A.origin A.innerRoot) (e (D.origin D.deleted.t2.val)) + R / 2 ≤ R := by
    rw [hx']
    omega
  have hper : 1 < (D.openContact hD).perimeter := by
    have hh := valid_of_reachable (explore_reachable B A.coneDisk n)
    have hc' := List.length_pos_iff.mpr (hh.nonempty c hc)
    rw [D.openContact_perimeter hD, hDk]
    omega
  exact ⟨c, hc, D, hD, hDp, hDk,
    contact_smallBall_of_embedding hD e he _ hs hb hball hper⟩


/-- If the layer cutoff does reach the outer boundary, there is a first peel
before that cutoff which exposes an outer vertex. -/
theorem exists_first_touch (A : Annulus) (B : PeelingAlgorithm) (hB : B.IsLayers)
    (h₁ : A.innerPerimeter = 1) {r : ℕ}
    (h : ¬ ∀ z ∈ A.boundaryVertices, r < A.graph.dist (A.origin A.innerRoot) z) :
    ∃ (n : ℕ) (d : A.coneDisk.Dart) (x : A.Vertex),
      (n : WithTop ℕ) < B.theta r A.coneDisk ∧
        B.next A.coneDisk (B.explore A.coneDisk n) = some d ∧ x ∈ A.boundaryVertices ∧
          A.coneVertex x ∈ (B.explore A.coneDisk (n + 1)).vertices ∧
          ∀ z ∈ A.boundaryVertices, A.coneVertex z ∉ (B.explore A.coneDisk n).vertices := by
  let T := A.coneDisk
  obtain ⟨k, hk, he, _⟩ := ballState_theta reachableRegions hB T r
  let P (n : ℕ) := ∃ x ∈ A.boundaryVertices, A.coneVertex x ∈ (B.explore T n).vertices
  have hP : P k := by
    by_contra hn
    apply h
    apply (A.avoids_outer_iff B hB h₁ r).mp
    rw [he]
    exact fun x hx hx' => hn ⟨x, hx, hx'⟩
  have hex : ∃ n, P n := ⟨k, hP⟩
  let j := Nat.find hex
  have hj : P j := Nat.find_spec hex
  have hjk : j ≤ k := Nat.find_min' hex hP
  have hzero : ¬ P 0 := by
    rintro ⟨x, hx, y, hy, he'⟩
    change T.leftFace y ∈ ({T.externalFace} : Set T.Face) at hy
    have hh : T.origin y ∈ T.boundaryVertices :=
      ⟨y, rfl, Set.mem_singleton_iff.mp hy⟩
    have hb := monogon_boundaryVertices T (A.coneDisk_perimeter.trans h₁)
    rw [hb, Set.mem_singleton_iff, ← A.coneVertex_root] at hh
    have heq := A.coneVertex.injective (he'.symm.trans hh)
    have hroot : A.origin A.innerRoot ∈ A.innerBoundaryVertices := by
      refine ⟨A.vertex A.innerRoot, ?_, origin_vertex_step A.innerRoot⟩
      change A.leftFace (A.vertex A.innerRoot) = A.leftFace (A.edge A.innerRoot)
      rw [vertex_eq_face_edge, leftFace_face]
    exact Set.disjoint_left.mp A.disjoint hx (heq.symm ▸ hroot)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (fun he' => hzero (he' ▸ hj))
  have hold : ¬ P n := Nat.find_min hex (by omega)
  have hnew : P (n + 1) := by simpa only [hn, Nat.succ_eq_add_one] using hj
  obtain ⟨x, hx, hx'⟩ := hnew
  have hnk' : n < k := by omega
  have hnk : (n : WithTop ℕ) < B.theta r T := by
    rw [hk]
    exact WithTop.coe_lt_coe.mpr hnk'
  cases hd : B.next T (B.explore T n) with
  | none =>
    have hah : B.explore T (n + 1) = B.explore T n := by simp [PeelingAlgorithm.explore, hd]
    exact False.elim (hold ⟨x, hx, hah ▸ hx'⟩)
  | some d =>
    exact ⟨n, d, x, hnk, hd, hx, hx', fun z hz hh => hold ⟨z, hz, hh⟩⟩


end PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus
