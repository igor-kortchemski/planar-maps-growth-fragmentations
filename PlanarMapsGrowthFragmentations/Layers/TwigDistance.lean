/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Twigs.Distances
public import PlanarMapsGrowthFragmentations.Peeling.ReachableRegions

/-!
# Distance comparison along the twigs of a peeling by layers

For a twig `u`, write `M k` for the least height on `A.cycle T u k` and `D k` for its graph
 distance from the initial cycle.  The sequences `M` and `D` are nondecreasing.  They satisfy
`M 0 + D k ≤ M k ≤ M 0 + D k + 1`, the corresponding comparison at the birth of a daughter, and
the ancestor-sum estimate used in Corollary 18.  The statements use `ℕ∞`, so they remain valid
for a nonexistent twig and after a twig has died.
-/

@[expose] public section

open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace K13Geometry

open PeelingD2 Twigs

/-- **C4.1, monotonicity of `M`.** The least height on the successive cycles of a twig is
nondecreasing. -/
theorem minHeight_monotone {A : PeelingAlgorithm} (hA : A.IsLayers)
    (T : Triangulation) (u : List ℕ) :
    Monotone fun k => minOn T.toRootedMap (A.cycle T u k) :=
  Twigs.minOn_cycle_mono reachableRegions hA T u

/-- **C4.1, monotonicity of `D`.** The distance of the successive cycles of a twig from its
initial cycle is nondecreasing, for every peeling algorithm. -/
theorem cycleDist_monotone (A : PeelingAlgorithm) (T : Triangulation) (u : List ℕ) :
    Monotone fun k => T.cycleDist (A.cycle T u k) (A.cycle T u 0) :=
  Twigs.cycleDist_cycle_mono reachableRegions A T u

/-- **C4.1, inequality (C3).** The least height `M k` lies between `M 0 + D k` and
`M 0 + D k + 1`. -/
theorem minHeight_cycleDist_compare {A : PeelingAlgorithm} (hA : A.IsLayers)
    (T : Triangulation) (u : List ℕ) (k : ℕ) :
    minOn T.toRootedMap (A.cycle T u 0) + T.cycleDist (A.cycle T u k) (A.cycle T u 0) ≤
        minOn T.toRootedMap (A.cycle T u k) ∧
      minOn T.toRootedMap (A.cycle T u k) ≤
        minOn T.toRootedMap (A.cycle T u 0) +
          T.cycleDist (A.cycle T u k) (A.cycle T u 0) + 1 :=
  Twigs.minOn_cycle_compare reachableRegions hA T u k

/-- **C4.1, first inequality of (C4).** At the split which creates daughter `j :: u`, its initial
least height is the least height of the split cycle, or one more. -/
theorem minHeight_at_daughter_birth {A : PeelingAlgorithm} (hA : A.IsLayers)
    {T : Triangulation} {u : List ℕ} {j k : ℕ} (h : BornAt A T u j k) :
    minOn T.toRootedMap (A.cycle T u k) ≤ minOn T.toRootedMap (A.cycle T (j :: u) 0) ∧
      minOn T.toRootedMap (A.cycle T (j :: u) 0) ≤
        minOn T.toRootedMap (A.cycle T u k) + 1 :=
  Twigs.BornAt.minOn_le reachableRegions hA h

/-- **C4.1, second inequality of (C4).** Absolute initial heights and `birthHeight` differ by at
most one.  In particular, `birthHeight` has exactly the meaning used in Corollary 18. -/
theorem minHeight_birthHeight_compare {A : PeelingAlgorithm} (hA : A.IsLayers)
    (T : Triangulation) (u : List ℕ) (j : ℕ) :
    minOn T.toRootedMap (A.cycle T u 0) + A.birthHeight T (j :: u) ≤
        minOn T.toRootedMap (A.cycle T (j :: u) 0) ∧
      minOn T.toRootedMap (A.cycle T (j :: u) 0) ≤
        minOn T.toRootedMap (A.cycle T u 0) + A.birthHeight T (j :: u) + 1 :=
  Twigs.minOn_daughter_compare reachableRegions hA T u j

/-- **C4.1, inequality (C5).** The absolute initial height differs from the sum of `birthHeight`
over `u` and its ancestors by at most `u.length`.  The list `u.tails` consists of these nodes. -/
theorem minHeight_birthHeight_sum_compare {A : PeelingAlgorithm} (hA : A.IsLayers)
    (T : Triangulation) (u : List ℕ) :
    (u.tails.map (A.birthHeight T)).sum ≤ minOn T.toRootedMap (A.cycle T u 0) ∧
      minOn T.toRootedMap (A.cycle T u 0) ≤
        (u.tails.map (A.birthHeight T)).sum + u.length :=
  Twigs.minOn_start_compare reachableRegions hA T u

end K13Geometry
end PlanarMapsGrowthFragmentations
