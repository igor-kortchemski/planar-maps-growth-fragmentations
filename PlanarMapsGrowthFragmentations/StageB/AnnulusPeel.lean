/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.AnnulusContact

/-!
# Root-edge deletion on an annulus

Root-edge deletion exposes the adjacent triangle on the inner boundary. The outer
face remains distinguished by its original root.
-/

@[expose] public section

open Set Equiv.Perm BGW.RandomMaps PercolationLooptrees.Peeling
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace StageB.Corollary26.Annulus

variable (A : Annulus)

/-- The annular rotations with the inner boundary serving as the external face
for root-edge deletion. -/
def innerCarrier : AMap A.Dart := ⟨A.edge, A.vertex, A.innerRoot⟩

theorem innerCarrier_valid : A.innerCarrier.Valid := by
  refine ⟨A.edge_edge, A.edge_ne, RootStep.carrier_connected A.toRootedMap, ?_⟩
  change 2 * (Nat.card A.Vertex + Nat.card A.Face) = Nat.card A.Dart + 4
  rw [A.euler, PeelingD2.card_dart A.toRootedMap]
  omega

theorem innerCarrier_simple : A.innerCarrier.Simple := by
  apply (AMap.simple_iff _).mpr
  intro x y hx hy hxy
  exact A.innerSimple (Quotient.sound hx.symm) (Quotient.sound hy.symm) (Quotient.sound hxy)

/-- The inner root cannot have the inner face on both sides. -/
theorem innerRoot_not_inner : ¬ A.innerCarrier.IsExt A.innerCarrier.root := by
  let M := A.innerCarrier
  intro hext
  have ha : M.IsExt (M.edge M.root) := M.isExt_edge_root
  have hinj := (AMap.simple_iff M).mp A.innerCarrier_simple
  have hv (d : A.Dart) (hd : M.IsExt d) (he : M.IsExt (M.edge d)) :
      M.vertex d = d := by
    have hh := (M.isExt_face_iff (M.edge d)).mpr he
    rw [M.face_apply] at hh
    change M.IsExt (A.vertex (A.edge (A.edge d))) at hh
    rw [A.edge_edge] at hh
    exact hinj _ _ hh hd (sameCycle_apply_right.mpr (SameCycle.refl _ _)).symm
  have hclosed : Closed M.edge M.vertex (fun d => d = M.root ∨ d = M.edge M.root) := by
    rintro d (rfl | rfl)
    · exact ⟨Or.inr rfl, Or.inl (hv _ hext ha)⟩
    · have hi : M.edge (M.edge M.root) = M.root := A.edge_edge _
      exact ⟨Or.inl hi, Or.inr (hv _ ha (hi.symm ▸ hext))⟩
  have hall := (rc_iff _ _).mp A.innerCarrier_valid.2.2.1 _ hclosed
    M.root (Or.inl rfl) (A.edge A.root)
  have h : M.IsExt (A.edge A.root) := hall.elim (fun h => h.symm ▸ hext)
    (fun h => h.symm ▸ ha)
  exact A.externalFace_ne_innerFace (Quotient.sound h.symm)

/-- The left of the inner root cannot be the outer face. -/
theorem innerRoot_not_outer : A.leftFace A.innerRoot ≠ A.externalFace := by
  intro h
  have heq : A.face (A.edge A.innerRoot) = A.vertex A.innerRoot := by
    change A.vertex (A.edge (A.edge A.innerRoot)) = _
    rw [A.edge_edge]
  have hnext : A.leftFace (A.vertex A.innerRoot) = A.innerFace := by
    rw [← heq]
    exact PeelingD2.leftFace_face _
  have horigin : A.origin (A.vertex A.innerRoot) = A.origin A.innerRoot :=
    Quotient.sound (sameCycle_apply_right.mpr (SameCycle.refl _ _)).symm
  exact Set.disjoint_left.mp A.disjoint ⟨A.innerRoot, rfl, h⟩
    ⟨A.vertex A.innerRoot, hnext, horigin⟩

/-- The inner root has a triangle on its left, even for an inner monogon or digon. -/
theorem innerRoot_triangle :
    {d | A.leftFace d = A.leftFace A.innerRoot}.ncard = 3 := by
  exact A.triangle _ A.innerRoot_not_outer (fun h => A.innerRoot_not_inner (Quotient.exact h).symm)

/-- The hypotheses of root-edge deletion hold before any test for first contact. -/
theorem innerDeleteHyp : DelHyp A.innerCarrier := by
  have hcard : Nat.card {d // A.face.SameCycle A.innerRoot d} = 3 := by
    rw [← A.innerRoot_triangle]
    exact Nat.card_congr (Equiv.subtypeEquivRight
      (fun _ => ⟨fun h => Quotient.sound h.symm, fun h => (Quotient.exact h).symm⟩))
  obtain ⟨h₁, h₂, h₃, h₄⟩ := deg_three A.face A.innerRoot hcard
  exact ⟨A.edge_edge, A.edge_ne, A.innerRoot_not_inner, h₁, h₂, h₃, h₄⟩

end StageB.Corollary26.Annulus
end PlanarMapsGrowthFragmentations
