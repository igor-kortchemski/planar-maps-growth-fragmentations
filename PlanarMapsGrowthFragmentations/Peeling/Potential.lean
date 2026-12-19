/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Peeling.PotentialInfinite

/-!
# Face potentials on planar maps

Planarity gives a face potential to the flow along every simple cycle of a triangulation.
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations
namespace PeelingD2

namespace K5Potential

/-- Every face orbit of a triangulation is finite. -/
theorem finite_face_triangulation (T : Triangulation) (d : T.Dart) :
    {e | T.face.SameCycle d e}.Finite := by
  have hset : {e | T.face.SameCycle d e} = {e | T.leftFace e = T.leftFace d} := by
    ext e
    exact ⟨fun h => Quotient.sound h.symm, fun h => (Quotient.exact h).symm⟩
  rw [hset]
  by_cases hd : T.leftFace d = T.externalFace
  · rw [hd]
    exact Set.finite_of_ncard_ne_zero T.perimeter_pos.ne'
  · apply Set.finite_of_ncard_ne_zero
    rw [T.triangle d hd]
    norm_num

end K5Potential

/-- Planarity gives a face potential to the flow of every simple cycle of a triangulation. -/
theorem existsPotential (T : Triangulation) : ExistsPotential T.toRootedMap :=
  K5Potential.existsPotential_of_isPlanar T.toRootedMap T.planar
    (K5Potential.finite_face_triangulation T)

end PeelingD2
end PlanarMapsGrowthFragmentations
