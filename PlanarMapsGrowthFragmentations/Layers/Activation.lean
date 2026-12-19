/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Twigs.Activation
public import PlanarMapsGrowthFragmentations.Peeling.ReachableRegions

/-!
# The exact activation rule of a peeling by layers

A transition whose pre-peel cycle has minimum height `h` is activated at layer `h + 1`: it occurs
before `θ r` exactly when `h < r`.  Since minima increase along a twig, these transitions form an
initial segment.  Both children of a split have the same activation condition, and
`sizeAtHeight T u r` is the size after exactly the transitions of activation layer at most `r`.
-/

@[expose] public section

open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace K13Geometry

open PeelingD2 Twigs

/-- **C6.1, exact cutoff.** A step peeling a cycle of minimum height `h` is performed before
`θ r` if and only if `h < r`, equivalently if and only if its activation layer `h + 1` is at most
`r`. -/
theorem peel_before_theta_iff {A : PeelingAlgorithm} (hA : A.IsLayers)
    {T : Triangulation} {m n r : ℕ} {c : List T.Dart} {d : T.Dart}
    (hn : A.theta r T = n) (hc : c ∈ (A.explore T m).holes) (hd : d ∈ c)
    (hm : A.next T (A.explore T m) = some d) :
    m < n ↔ minOn T.toRootedMap c < r :=
  Twigs.peel_before_theta_iff reachableRegions hA hn hc hd hm

/-- **C6.1, initial-segment rule.** Along a twig, every transition preceding an activated
transition is activated at the same layer. -/
theorem minHeight_lt_of_le {A : PeelingAlgorithm} (hA : A.IsLayers)
    (T : Triangulation) (u : List ℕ) {i k r : ℕ} (hik : i ≤ k)
    (hk : minOn T.toRootedMap (A.cycle T u k) < r) :
    minOn T.toRootedMap (A.cycle T u i) < r :=
  ((Twigs.minOn_cycle_mono reachableRegions hA T u) hik).trans_lt hk

/-- **C6.1, simultaneous split activation.** Any two children created by peeling the same cycle
are recorded by `θ r` under exactly the same condition, namely that the mother's pre-split minimum
height is less than `r`. -/
theorem child_activation_iff {A : PeelingAlgorithm} (hA : A.IsLayers)
    {T : Triangulation} {x y z : ℕ × List T.Dart} {n r : ℕ}
    (hn : A.theta r T = n) (hx : Recorded A x) (hp : ∃ m, PeeledAt A x m)
    (hy : y ∈ A.children T x) (hz : z ∈ A.children T x) :
    y.1 ≤ n ↔ z.1 ≤ n :=
  (Twigs.child_time_le_theta_iff reachableRegions hA hn hx hp hy).trans
    (Twigs.child_time_le_theta_iff reachableRegions hA hn hx hp hz).symm

/-- **C6.1, activation rule for sizes.** Before birth the value is zero.  After birth it is the
perimeter of the first cycle of minimum height at least `r`; after death this perimeter is zero. -/
theorem sizeAtHeight_eq {A : PeelingAlgorithm} (hA : A.IsLayers)
    (T : Triangulation) (u : List ℕ) (r : ℕ) :
    A.sizeAtHeight T u r = if Activated A T r u then
      A.firstLength T u fun c => (r : ℕ∞) ≤ minOn T.toRootedMap c else 0 :=
  Twigs.sizeAtHeight_eq reachableRegions hA T u r

/-- **C6.1 for the root twig.** The root is active at every layer. -/
theorem sizeAtHeight_root {A : PeelingAlgorithm} (hA : A.IsLayers)
    (T : Triangulation) (r : ℕ) :
    A.sizeAtHeight T [] r = A.firstLength T [] fun c =>
      (r : ℕ∞) ≤ minOn T.toRootedMap c :=
  Twigs.sizeAtHeight_nil reachableRegions hA T r

/-- **C6.1 for a daughter.** Its birth and the mother's post-split state have activation layer
`minHeight + 1`, where `minHeight` is taken on the mother's cycle which splits. -/
theorem sizeAtHeight_daughter {A : PeelingAlgorithm} (hA : A.IsLayers)
    {T : Triangulation} {u : List ℕ} {j k : ℕ} (h : BornAt A T u j k) (r : ℕ) :
    A.sizeAtHeight T (j :: u) r = if minOn T.toRootedMap (A.cycle T u k) < r then
      A.firstLength T (j :: u) fun c => (r : ℕ∞) ≤ minOn T.toRootedMap c else 0 :=
  Twigs.BornAt.sizeAtHeight_eq reachableRegions hA h r

/-- A twig which does not exist contributes zero at every layer. -/
theorem sizeAtHeight_of_none {A : PeelingAlgorithm} {T : Triangulation} {u : List ℕ}
    (hu : A.twigStart T u = none) (r : ℕ) : A.sizeAtHeight T u r = 0 :=
  Twigs.sizeAtHeight_of_none hu r

end K13Geometry
end PlanarMapsGrowthFragmentations
