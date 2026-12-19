/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.AnnulusConeGeometry
public import PlanarMapsGrowthFragmentations.Peeling.RegionsUse
public import PlanarMapsGrowthFragmentations.Peeling.Filling

/-!
# The annulus marker in the layer history

If the annular outer boundary is beyond the stopped radius, the cone star lies
in a unique unrevealed region. The revealed vertex count agrees with the
annular root-ball count.
-/

@[expose] public section

open Set Equiv Equiv.Perm

namespace PlanarMapsGrowthFragmentations
namespace StageB.Corollary26.Annulus

open AnnulusCone Amplification PeelingD2 WithHoles

variable (A : Annulus)

/-- The stopped history of the coned monogon reveals exactly the old root ball. -/
theorem coneHistory_vertices (B : PeelingAlgorithm) (hB : B.IsLayers)
    (h₁ : A.innerPerimeter = 1) {r : ℕ}
    (h : ∀ z ∈ A.boundaryVertices, r ≤ A.graph.dist (A.origin A.innerRoot) z) :
    (B.exploreAt A.coneDisk (B.theta r A.coneDisk)).vertices =
      A.coneVertex '' vertexBall A.graph (A.origin A.innerRoot) r := by
  rw [theta_vertices_eq_rootBall B hB _ (A.coneDisk_perimeter.trans h₁), A.cone_rootBall_eq h]

/-- Every monogon with the same stopped history has a small root ball if the
original annular root ball was small. -/
theorem smallRootBall_of_coneHistory (B : PeelingAlgorithm) (hB : B.IsLayers)
    (h₁ : A.innerPerimeter = 1) {r s : ℕ}
    (h : ∀ z ∈ A.boundaryVertices, r ≤ A.graph.dist (A.origin A.innerRoot) z)
    (hb : (vertexBall A.graph (A.origin A.innerRoot) r).ncard ≤ s ^ 4)
    {U : Triangulation} (hp : U.perimeter = 1)
    (he : (B.exploreAt A.coneDisk (B.theta r A.coneDisk)).Same
      (B.exploreAt U (B.theta r U))) :
    U ∈ rootSmallBall r s := by
  obtain ⟨k, _, hk, _⟩ := ballState_theta reachableRegions hB A.coneDisk r
  have : Finite A.coneDisk.Dart := inferInstanceAs (Finite A.ConeDart)
  refine smallRootBall_of_same_theta hB hp (hk ▸ he) ?_
  rw [← hk, A.coneHistory_vertices B hB h₁ h, Set.ncard_image_of_injective _ A.coneVertex.injective]
  exact hb

/-- All apex triangles are in the same unique hole before contact. -/
theorem coneHistory_existsUnique_region (B : PeelingAlgorithm) (hB : B.IsLayers)
    (h₁ : A.innerPerimeter = 1) {r : ℕ}
    (h : ∀ z ∈ A.boundaryVertices, r < A.graph.dist (A.origin A.innerRoot) z) :
    let H := B.exploreAt A.coneDisk (B.theta r A.coneDisk)
    ∀ {R : List A.ConeDart → Set A.coneDisk.Face}, IsRegions H R →
      ∃! c, c ∈ H.holes ∧
        ∀ d : Rim A.coneBase, A.coneDisk.leftFace (centre A.coneBase d) ∈ R c := by
  dsimp only
  intro R hR
  let T := A.coneDisk
  let H := B.exploreAt T (B.theta r T)
  have he := A.coneHistory_vertices B hB h₁ (fun z hz => (h z hz).le)
  have hvc (d : Rim A.coneBase) : T.origin (centre A.coneBase d) ∉ H.vertices := by
    change T.origin (centre A.coneBase d) ∉ (B.exploreAt T (B.theta r T)).vertices
    rw [he]
    rintro ⟨z, _, hz⟩
    exact A.cone_centre_not_mem_range d ⟨z, hz⟩
  have hvalid : Valid H := by
    obtain ⟨k, _, hk, _⟩ := ballState_theta reachableRegions hB T r
    change Valid (B.exploreAt T (B.theta r T))
    rw [hk]
    exact valid_of_reachable (explore_reachable B T k)
  let d₀ : Rim A.coneBase := ⟨A.edge A.root, (A.coneBase_hole _).mpr rfl⟩
  have hf : T.leftFace (centre A.coneBase d₀) ∉ H.faces :=
    fun hd => hvc d₀ ⟨_, hd, rfl⟩
  obtain ⟨c, hc, hstart⟩ := (hR.cover _).mp hf
  have hstep (d : Rim A.coneBase)
      (hd : T.leftFace (centre A.coneBase d) ∈ R c) :
      T.leftFace (centre A.coneBase (rimFace A.coneBase d)) ∈ R c := by
    let e : T.Dart := spoke A.coneBase (rimFace A.coneBase d)
    have hface : T.leftFace e = T.leftFace (centre A.coneBase d) := by
      rw [← leftFace_face (T := T.toRootedMap) e]
      change T.leftFace (centre A.coneBase ((rimFace A.coneBase).symm
        (rimFace A.coneBase d))) = _
      rw [Equiv.symm_apply_apply]
    have hed : T.edge e = centre A.coneBase (rimFace A.coneBase d) := rfl
    by_contra hn
    have hbound := (hR.bound c hc e).mp ⟨hface ▸ hd, by rwa [hed]⟩
    have hside := hvalid.right_side c hc e hbound.1
    change T.leftFace (T.edge e) ∈ H.faces at hside
    rw [hed] at hside
    exact hvc _ ⟨_, hside, rfl⟩
  have hall (d : Rim A.coneBase) : T.leftFace (centre A.coneBase d) ∈ R c := by
    have hs : (rimFace A.coneBase).SameCycle d₀ d :=
      (sameCycle_subtypePerm).mpr (d₀.property.symm.trans d.property)
    obtain ⟨n, hn⟩ := hs.exists_nat_pow_eq
    rw [← hn]
    clear hn
    induction n with
    | zero => exact hstart
    | succ n ih =>
      rw [pow_succ', mul_apply]
      exact hstep _ ih
  refine ⟨c, ⟨hc, hall⟩, ?_⟩
  rintro c' ⟨hc', h'⟩
  by_contra hn
  exact Set.disjoint_left.mp (hR.disjoint c' hc' c hc hn) (h' d₀) hstart

/-- The selected hole has a finite disk filling, with a unique interior dart
mapping to the original cone mark. -/
theorem coneHistory_marked_filling (B : PeelingAlgorithm) (hB : B.IsLayers)
    (h₁ : A.innerPerimeter = 1) {r : ℕ}
    (h : ∀ z ∈ A.boundaryVertices, r < A.graph.dist (A.origin A.innerRoot) z) :
    let T := A.coneDisk
    let H := B.exploreAt T (B.theta r T)
    ∃ c ∈ H.holes, ∃ t : Triangulation, Finite t.Dart ∧
      ∃ G : t.Dart → T.Dart, FillingMap c t G ∧
        ∃! d, t.leftFace d ≠ t.externalFace ∧ G d = A.coneMark := by
  dsimp only
  let T := A.coneDisk
  let H := B.exploreAt T (B.theta r T)
  obtain ⟨k, _, hk, _⟩ := ballState_theta reachableRegions hB T r
  have hh : H.Reachable := by
    change (B.exploreAt T (B.theta r T)).Reachable
    rw [hk]
    exact explore_reachable B T k
  obtain ⟨R, hR⟩ := reachableRegions T H hh
  obtain ⟨c, ⟨hc, hc'⟩, _⟩ := A.coneHistory_existsUnique_region B hB h₁ h hR
  obtain ⟨t, ht, _, _, hfin, _⟩ := exists_filling_unique reachableRegions hh hc
  obtain ⟨G, hG⟩ := isFilling_iff.mp ht
  have hmark : T.leftFace A.coneMark ∈ T.inside c := by
    rw [hR.inside_eq (valid_of_reachable hh).external hc]
    exact hc' ⟨A.edge A.root, (A.coneBase_hole _).mpr rfl⟩
  obtain ⟨d, hd, he⟩ := hG.bijOn.surjOn (show A.coneMark ∈ {d | T.leftFace d ∈ T.inside c}
    from hmark)
  refine ⟨c, hc, t, hfin (inferInstanceAs (Finite A.ConeDart)), G, hG, d, ⟨hd, he⟩, ?_⟩
  rintro a ⟨ha, he'⟩
  exact hG.bijOn.injOn ha hd (he'.trans he.symm)

end StageB.Corollary26.Annulus
end PlanarMapsGrowthFragmentations
