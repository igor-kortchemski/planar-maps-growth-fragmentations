/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Counting.RootStepCarrier
public import PlanarMapsGrowthFragmentations.Peeling.FillingSubmap

/-!
# Finite triangulations with two disjoint simple boundaries

The root determines the outer boundary as for a disk. A second dart has the inner
boundary on its right. Both boundary faces participate in the spherical Euler count.
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace StageB.Corollary26

/-- A finite planar map with two distinguished, disjoint, simple boundary faces and
triangular remaining faces. The roots have their respective boundary faces on the right. -/
structure Annulus extends RootedMap where
  finitePlanar : toRootedMap.IsFinitePlanar
  innerRoot : Dart
  disjoint : Disjoint toRootedMap.boundaryVertices
    (toRootedMap.origin '' {d | toRootedMap.leftFace d = toRootedMap.leftFace (edge innerRoot)})
  outerSimple : InjOn toRootedMap.origin {d | toRootedMap.leftFace d = toRootedMap.externalFace}
  innerSimple : InjOn toRootedMap.origin
    {d | toRootedMap.leftFace d = toRootedMap.leftFace (edge innerRoot)}
  triangle : ∀ F : toRootedMap.Face, F ≠ toRootedMap.externalFace →
    F ≠ toRootedMap.leftFace (edge innerRoot) → {d | toRootedMap.leftFace d = F}.ncard = 3

namespace Annulus

instance (A : Annulus) : Finite A.Dart := A.finitePlanar.1

variable (A : Annulus)

/-- The face on the right of the inner root. -/
def innerFace : A.Face := A.leftFace (A.edge A.innerRoot)

/-- The vertices incident to the inner boundary. -/
def innerBoundaryVertices : Set A.Vertex := A.origin '' {d | A.leftFace d = A.innerFace}

/-- The length of the inner boundary. -/
noncomputable def innerPerimeter : ℕ := {d | A.leftFace d = A.innerFace}.ncard

/-- The volume counts vertices on neither of the two boundaries. -/
noncomputable def volume : ℕ := (A.boundaryVertices ∪ A.innerBoundaryVertices)ᶜ.ncard

/-- Disjoint boundaries belong to distinct face orbits. -/
theorem externalFace_ne_innerFace : A.externalFace ≠ A.innerFace := by
  intro h
  let d := A.edge A.innerRoot
  exact Set.disjoint_left.mp A.disjoint
    ⟨d, rfl, h.symm⟩ ⟨d, rfl, rfl⟩

/-- Every vertex is counted by the volume or by exactly one of the boundary lengths. -/
theorem card_vertices : Nat.card A.Vertex = A.volume + A.perimeter + A.innerPerimeter := by
  let : Finite A.Vertex := Quotient.finite _
  let B : Set A.Vertex := A.boundaryVertices ∪ A.innerBoundaryVertices
  have hout : A.boundaryVertices.ncard = A.perimeter := by
    have hset : A.boundaryVertices = A.origin '' {d | A.leftFace d = A.externalFace} := by
      ext x
      exact ⟨fun ⟨d, hv, hf⟩ => ⟨d, hf, hv⟩, fun ⟨d, hf, hv⟩ => ⟨d, hv, hf⟩⟩
    rw [hset]
    exact A.outerSimple.ncard_image
  have hin : A.innerBoundaryVertices.ncard = A.innerPerimeter := A.innerSimple.ncard_image
  have hB : B.ncard = A.perimeter + A.innerPerimeter := by
    have hd : Disjoint A.boundaryVertices A.innerBoundaryVertices := A.disjoint
    change (A.boundaryVertices ∪ A.innerBoundaryVertices).ncard = _
    rw [Set.ncard_union_eq hd, hout, hin]
  have h := Set.ncard_union_eq (disjoint_compl_right : Disjoint B Bᶜ)
  rw [Set.union_compl_self, Set.ncard_univ, hB] at h
  change _ = Bᶜ.ncard + _ + _
  omega

/-- The two boundary faces determine the spherical Euler count of an annulus. -/
theorem euler : Nat.card A.Vertex + Nat.card A.Face = Nat.card A.Edge + 2 :=
  A.finitePlanar.2

end Annulus
end StageB.Corollary26
end PlanarMapsGrowthFragmentations
