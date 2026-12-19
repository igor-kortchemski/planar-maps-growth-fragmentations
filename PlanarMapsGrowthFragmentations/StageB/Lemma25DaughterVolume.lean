/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.Lemma25SideVolume
public import PlanarMapsGrowthFragmentations.StageB.Lemma25StatefulFilling

/-!
# Volume in the chosen daughter conditional on the marked history
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

open StatefulPeeling Proposition3Finite

/-- After a daughter has been produced, its chance of containing the required
volume is bounded below uniformly, independently of any measurable event in the
continuing hole. -/
theorem boltzmann_stateful_daughter_volume_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ {σ : Type} (P : Policy σ)
      (T₀ : Triangulation) [Finite T₀.Dart] (n p : ℕ),
      (∀ k < n, (P.selected (P.run T₀ k).1 (P.run T₀ k).2).isSome) →
      ∀ (i j : Fin (P.run T₀ n).1.holes.length), i ≠ j →
      1 ≤ (P.run T₀ n).1.holes[i].length → p ≤ (P.run T₀ n).1.holes[i].length →
      ∀ B : Set Triangulation, MeasurableSet B →
      let S := {T : Triangulation | P.SameHistory T₀ T n}
      let b := (P.run T₀ n).1.holes[i].length
      let D := {V : Triangulation | Finite V.Dart ∧ V.perimeter = b ∧ p ^ 2 ≤ V.innerVertices}
      boltzmann T₀.perimeter S * (ENNReal.ofReal c * boltzmann (P.run T₀ n).1.holes[j].length B) ≤
        boltzmann T₀.perimeter {T ∈ S |
          (∀ q, (P.run T n).1.holes[i.val]? = some q → ∃ U ∈ D, T.IsFilling q U) ∧
          (∀ q, (P.run T n).1.holes[j.val]? = some q → ∃ U ∈ B, T.IsFilling q U)} := by
  obtain ⟨c, hc, h⟩ := boltzmann_side_volume_ge
  refine ⟨c, hc, ?_⟩
  intro σ P T₀ _ n p hs i j hij hb hp B hB S b D
  have hD : MeasurableSet D := by
    apply measurable_finite_event b {V : Triangulation | p ^ 2 ≤ V.innerVertices}
    intro V W hiso hV
    obtain ⟨e⟩ := Counting.iso_mapIso hiso
    change p ^ 2 ≤ W.innerVertices
    rwa [← e.innerVertices]
  rw [boltzmann_stateful_two_holes P T₀ n hs i j hij D B hD hB]
  gcongr
  exact h p b hb hp

end Lemma25Node
end PlanarMapsGrowthFragmentations
