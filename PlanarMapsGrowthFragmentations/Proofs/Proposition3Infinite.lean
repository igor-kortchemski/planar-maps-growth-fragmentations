/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Counting.RootStepMass
public import PlanarMapsGrowthFragmentations.Peeling.Filling
public import PlanarMapsGrowthFragmentations.Peeling.RigidityVertices
public import PlanarMapsGrowthFragmentations.Proofs.UIPTUnique

/-!
# The exploration law of the UIPT (Proposition 3)

Finite filling classes and the count ratios used to pass to the UIPT.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace Proposition3Infinite

open Triangulation WithHoles BoltzmannProbability RootStep PeelingD2 Counting

/-- The finite half of Proposition 3. -/
def FiniteLaw : Prop :=
  ∀ (A : PeelingAlgorithm) (T₀ : Triangulation) (n : ℕ),
    let p := T₀.perimeter
    let h := A.explore T₀ n
    let ℓ : Fin h.holes.length → ℕ := fun i => h.holes[i].length
    let S := {T : Triangulation | h.Same (A.explore T n)}
    (boltzmann p S = ENNReal.ofReal (boltzmannWeight p h) ∧
      ∀ B : ℕ → Set Triangulation, (∀ i, MeasurableSet (B i)) →
        boltzmann p (fillingEvent A n h B) =
          ENNReal.ofReal (boltzmannWeight p h) * ∏ i, boltzmann (ℓ i) (B i))

/-- The harmonicity of the cycle weight for each positive perimeter. -/
def CycleHarmonic : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    bNew m * cycleWeight (m + 1) +
        ∑ k ∈ Finset.range m, bSplit m k * (cycleWeight (k + 1) + cycleWeight (m - k)) =
      cycleWeight m

/-- An isomorphism class of a finite map has zero mass under the UIPT law. -/
theorem uipt_isoClass_eq_zero {p : ℕ} {μ : Measure Triangulation} (hμ : IsUIPT p μ)
    (T : Triangulation) [Finite T.Dart] : μ (isoClass T) = 0 := by
  obtain ⟨r, hr⟩ := exists_full_radius T.toRootedMap
  have heq : isoClass T = UIPT.cylinder r T := by
    ext U
    constructor
    · intro h
      obtain ⟨e⟩ := iso_mapIso h
      exact (e.agreeUpTo_right T.toRootedMap r).mp (agreeUpTo_self T.toRootedMap r)
    · intro h
      obtain ⟨e⟩ := mapIso_of_agreeUpTo hr h
      exact ⟨e.darts, e.root, fun d => ⟨e.edge d, e.vertex d⟩⟩
  have hlim : Tendsto (fun n => uniformLaw n p (isoClass T)) atTop (𝓝 (μ (isoClass T))) := by
    rw [heq]
    exact hμ.2 r T
  have hzero : (fun n => uniformLaw n p (isoClass T)) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [eventually_gt_atTop T.innerVertices] with n hn
    simp [uniformLaw, Measure.smul_apply, countingLaw_isoClass n p T inferInstance, hn.ne]
  exact tendsto_nhds_unique (hlim.congr' hzero) tendsto_const_nhds

end Proposition3Infinite
end PlanarMapsGrowthFragmentations
