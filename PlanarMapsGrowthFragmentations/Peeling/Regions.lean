/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Data.Rat.Defs
public import PlanarMapsGrowthFragmentations.Peeling.Cycles
public import PlanarMapsGrowthFragmentations.Peeling.Isomorphism

/-!
# Regions enclosed by the holes

Planarity enters the study of peeling through one fact, `ExistsPotential`: the flow along a simple
cycle is the difference of a function of the faces across each edge. It gives each hole of a
reachable state its region, the set of the unrevealed faces that the hole encloses; `IsRegions`
collects the properties of these regions.
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace PeelingD2

variable {T : RootedMap}

/-- The flow of one unit along the darts of `c`, counted negatively in the opposite direction. -/
noncomputable def chainFlow (c : List T.Dart) (d : T.Dart) : ℚ :=
  (if d ∈ c then 1 else 0) - (if T.edge d ∈ c then 1 else 0)

/-- The flow along each simple cycle is the difference between the values of a function of the
faces on the left and on the right of each dart. -/
def ExistsPotential (T : RootedMap) : Prop :=
  ∀ c : List T.Dart, SimpleCycle c → ∃ φ : T.Face → ℚ,
    ∀ d, chainFlow c d = φ (T.leftFace d) - φ (T.leftFace (T.edge d))

/-- `R c` is the set of the faces enclosed by the hole `c`, for each hole `c` of `h`. -/
structure IsRegions (h : WithHoles T) (R : List T.Dart → Set T.Face) : Prop where
  simple : ∀ c ∈ h.holes, SimpleCycle c
  /-- Distinct holes share no dart. -/
  darts_disjoint : h.holes.Pairwise List.Disjoint
  disjoint : ∀ c ∈ h.holes, ∀ c' ∈ h.holes, c ≠ c' → Disjoint (R c) (R c')
  /-- The regions cover exactly the unrevealed faces. -/
  cover : ∀ x, x ∉ h.faces ↔ ∃ c ∈ h.holes, x ∈ R c
  /-- The region of `c` is bounded by the darts of `c`. -/
  bound : ∀ c ∈ h.holes, ∀ d,
    (T.leftFace d ∈ R c ∧ T.leftFace (T.edge d) ∉ R c) ↔ (d ∈ c ∧ T.edge d ∉ c)
  /-- A hole containing both sides of an edge is filled with the trivial triangulation. -/
  trivial : ∀ c ∈ h.holes, ∀ d ∈ c, T.edge d ∈ c → R c = ∅
  /-- The revealed sides are connected to the root by faces and glued edges. -/
  connected : ∀ d ∈ h.sides, Relation.ReflTransGen (SideStep h) (T.edge T.root) d

end PeelingD2
end PlanarMapsGrowthFragmentations
