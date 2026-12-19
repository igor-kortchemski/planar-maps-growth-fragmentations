/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.Activation
public import PlanarMapsGrowthFragmentations.Layers.BadTwigsGenealogy
public import PlanarMapsGrowthFragmentations.Proofs.MartingaleDrift


/-!
# The tagged-hole weight for bad twigs

An active hole is bad when its covering left-twig is bad. The weight is `U` on bad holes and
`ε p g` on good holes, as in Lemma B3.1. Coverage makes the covering twig unique on finite maps.
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace BadTwigs

open PeelingD2 Twigs WithHoles

/-- A hole is bad if it is the active cycle of a bad left-twig. -/
def BadHole (A : PeelingAlgorithm) (ε : ℝ) (p : ℕ) (T : Triangulation)
    (n : ℕ) (c : List T.Dart) : Prop :=
  ∃ u : Ulam, cycleAt A T u n = c ∧ u ∉ good A ε p T

/-- The tagged weight of an active hole. -/
noncomputable def holeWeight (A : PeelingAlgorithm) (ε : ℝ) (p : ℕ) (T : Triangulation)
    (n : ℕ) (c : List T.Dart) : ℝ :=
  if BadHole A ε p T n c then uWeight c.length else ε * p * volumeWeight c.length

/-- The total weight of the holes after `n` peeling steps. -/
noncomputable def weightProcess (A : PeelingAlgorithm) (ε : ℝ) (p : ℕ)
    (n : ℕ) (T : Triangulation) : ℝ :=
  ((A.explore T n).holes.map fun c => holeWeight A ε p T n c).sum

/-- The tagged weight is positive on every actual hole for `ε > 0`. -/
theorem holeWeight_pos {A : PeelingAlgorithm} {ε : ℝ} {p : ℕ} (hp : 1 ≤ p) (hε : 0 < ε)
    {T : Triangulation} {n : ℕ} {c : List T.Dart} (hc : c ∈ (A.explore T n).holes) :
    0 < holeWeight A ε p T n c := by
  have hm : 1 ≤ c.length := List.length_pos_iff.mpr
    ((valid_of_reachable (explore_reachable A T n)).nonempty c hc)
  unfold holeWeight
  split_ifs
  · exact uWeight_pos hm
  · have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    exact mul_pos (mul_pos hε hp0) (K1Weights.volumeWeight_pos hm)

/-- The total tagged weight is nonnegative for `ε > 0`. -/
theorem weightProcess_nonneg {A : PeelingAlgorithm} {ε : ℝ} {p : ℕ} (hp : 1 ≤ p) (hε : 0 < ε)
    (n : ℕ) (T : Triangulation) : 0 ≤ weightProcess A ε p n T := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
  exact (holeWeight_pos hp hε hc).le

/-- At the root, no cycle of a non-root twig is active. -/
private theorem eq_nil_of_cycleAt_zero {A : PeelingAlgorithm} {T : Triangulation}
    {u : Ulam} {c : List T.Dart} (hc : c ∈ (A.explore T 0).holes)
    (hu : cycleAt A T u 0 = c) : u = [] := by
  by_contra hu0
  have hne : c ≠ [] := hole_ne_nil hc
  have hc' : c = T.boundary := by
    simpa only [PeelingAlgorithm.explore, WithHoles.start, List.mem_singleton] using hc
  subst c
  have hdis := cycleAt_disjoint reachableRegions A T 0 hu0
  simp only [hc', cycleAt_nil_zero] at hdis hne
  obtain ⟨d, hmem⟩ := List.exists_mem_of_ne_nil _ hne
  exact List.disjoint_left.mp hdis hmem hmem

/-- The initial tagged weight is `ε p g(p)` on a finite map of perimeter `p`. -/
theorem weightProcess_zero {A : PeelingAlgorithm} (_hA : A.IsLayers)
    {p : ℕ} (hp : 1 ≤ p) {ε : ℝ} (_hε0 : 0 < ε) (hε1 : ε < 1)
    (T : Triangulation) [Finite T.Dart] (hTp : T.perimeter = p) :
    weightProcess A ε p 0 T = ε * p * volumeWeight p := by
  have hnot : ¬BadHole A ε p T 0 T.boundary := by
    rintro ⟨u, hu, hbad⟩
    have hc : T.boundary ∈ (A.explore T 0).holes := by
      simp [PeelingAlgorithm.explore, WithHoles.start]
    have hu0 : u = [] := eq_nil_of_cycleAt_zero hc hu
    subst u
    exact hbad (good_root hp hε1 T hTp)
  rw [weightProcess]
  simp [PeelingAlgorithm.explore, WithHoles.start, holeWeight, hnot,
    PeelingD2.length_boundary, hTp]

end BadTwigs
end PlanarMapsGrowthFragmentations
