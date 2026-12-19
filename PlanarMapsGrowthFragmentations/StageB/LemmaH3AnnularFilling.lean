/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.AnnulusUncone
public import PlanarMapsGrowthFragmentations.StageB.LemmaH3ConeHistory

/-!
# The annular filling before contact

The outer boundary lies wholly inside the selected hole of the coned disk.
The cone construction and its inverse identify the marked filling as a
rooted annulus whose inner perimeter is the hole length.
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus

open AnnulusCone Amplification PeelingD2 WithHoles

/-- At the no-contact stopping radius one of the disk fillings is the cone
of an annulus with the original outer perimeter and the original apex mark. -/
theorem coneHistory_annular_filling (A : Annulus) (B : PeelingAlgorithm) (hB : B.IsLayers)
    (h₁ : A.innerPerimeter = 1) {r : ℕ}
    (h : ∀ z ∈ A.boundaryVertices, r < A.graph.dist (A.origin A.innerRoot) z) :
    let T := A.coneDisk
    let H := B.exploreAt T (B.theta r T)
    ∃ c ∈ H.holes, ∃ D : Annulus, D.perimeter = A.perimeter ∧ D.innerPerimeter = c.length ∧
      ∃ G : D.coneDisk.Dart → T.Dart, FillingMap c D.coneDisk G ∧ G D.coneMark = A.coneMark := by
  dsimp only
  let T := A.coneDisk
  let H := B.exploreAt T (B.theta r T)
  obtain ⟨k, _, hk, _⟩ := ballState_theta reachableRegions hB T r
  have hh : H.Reachable := by
    change (B.exploreAt T (B.theta r T)).Reachable
    rw [hk]
    exact explore_reachable B T k
  have hv := valid_of_reachable hh
  obtain ⟨R, hR⟩ := reachableRegions T H hh
  obtain ⟨c, ⟨hc, hstar⟩, _⟩ := A.coneHistory_existsUnique_region B hB h₁ h hR
  have hout (a : A.Dart) (ha : A.leftFace a = A.externalFace) :
      A.coneVertex (A.origin a) ∉ H.vertices := by
    change A.coneVertex (A.origin a) ∉ (B.exploreAt T (B.theta r T)).vertices
    rw [A.coneHistory_vertices B hB h₁ (fun z hz => (h z hz).le)]
    rintro ⟨x, hx, he⟩
    have hh := A.coneVertex.injective he
    rw [hh] at hx
    exact (h _ ⟨a, rfl, ha⟩).not_ge hx
  have hsp (d : Rim A.coneBase) : T.origin (spoke A.coneBase d) ∉ H.vertices := by
    change A.coneDisk.origin (spoke A.coneBase d) ∉ H.vertices
    rw [A.cone_spoke_origin]
    exact hout _ ((A.coneBase_hole _).mp d.property)
  have hcOld (d : A.ConeDart) (hd : d ∈ c) : ∃ a : A.Dart, d = old A.coneBase a := by
    rcases d with (a | a) | a
    · exact ⟨a, rfl⟩
    · exact False.elim (hsp a (hv.origin_mem_vertices hc hd))
    · exact False.elim (hsp a ⟨spoke A.coneBase a, hv.right_side c hc _ hd, rfl⟩)
  let K : A.ConeRegion c :=
    ⟨hR.encloses hv.external hc, fun d => by
      rw [hR.inside_eq hv.external hc]
      exact hstar d, hcOld⟩
  have haway (a : A.Dart) (ha : old A.coneBase (A.edge a) ∈ c) :
      A.origin a ∉ A.boundaryVertices := by
    intro hn
    obtain ⟨d, he, hd⟩ := hn
    apply hout d hd
    rw [he, A.coneVertex_origin]
    have hs := hv.right_side c hc _ ha
    change T.leftFace (old A.coneBase (A.edge (A.edge a))) ∈ H.faces at hs
    rw [A.edge_edge] at hs
    exact ⟨old A.coneBase a, hs, rfl⟩
  let D := K.uncapped haway
  obtain ⟨G, hG, hm⟩ := K.uncapped_isFilling haway
  exact ⟨c, hc, D, K.uncapped_perimeter haway, D.coneDisk_perimeter.symm.trans hG.length.symm,
    G, hG, hm⟩

end PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus
