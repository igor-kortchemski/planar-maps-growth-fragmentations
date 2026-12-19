/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary18ChronologicalMartingale

/-!
# Predictable chronological cutoffs

A cutoff tests the already selected hole before its face is revealed. A peel is retained only
if the earlier peels of the word have all occurred above the cutoff and its age is below the
prescribed horizon.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical ENNReal

namespace PlanarMapsGrowthFragmentations.Corollary18Node

open WithHoles PeelingD2 Twigs LocallyLargestChainNode Proposition3Finite

/-- The first exploration time that selects the chronological word at a specified age. -/
noncomputable def chronologicalPeelTime (A : PeelingAlgorithm) (cutoff : ℝ)
    (u : Ulam) (i : ℕ) (T : Triangulation) : WithTop ℕ :=
  firstTime fun n => T ∈ chronologicalPeelEvent A cutoff u i n

/-- The first selection by word and age is a stopping time. -/
theorem isStoppingTime_chronologicalPeelTime (A : PeelingAlgorithm) (cutoff : ℝ)
    (u : Ulam) (i : ℕ) : IsStoppingTime A.filtration (chronologicalPeelTime A cutoff u i) :=
  isStoppingTime_chronologicalPeel A cutoff u i

/-- The current chronological age must be below the horizon. Each earlier age must
already have had its first peel, and each of these selected perimeters must exceed b. -/
def chronologicalCutoffPeel (A : PeelingAlgorithm) (cutoff b : ℝ) (u : Ulam)
    (N n : ℕ) : Set Triangulation :=
  {T | ∃ i < N, chronologicalPeelTime A cutoff u i T = (n : WithTop ℕ) ∧
    b < (selectedCycle A T n).length ∧
    ∀ k < i, ∃ l < n, chronologicalPeelTime A cutoff u k T = (l : WithTop ℕ) ∧
      b < (selectedCycle A T l).length}

/-- The retained peels are predictable in the full exploration filtration. -/
theorem measurableSet_chronologicalCutoffPeel (A : PeelingAlgorithm) (hA : A.IsLayers)
    (cutoff b : ℝ) (u : Ulam) (N n : ℕ) :
    MeasurableSet[A.filtration n] (chronologicalCutoffPeel A cutoff b u N n) := by
  let G (i l : ℕ) : Set Triangulation :=
    {T | chronologicalPeelTime A cutoff u i T = (l : WithTop ℕ)} ∩
      {T | b < (selectedCycle A T l).length}
  have hG (i l : ℕ) : MeasurableSet[A.filtration l] (G i l) := by
    refine ((isStoppingTime_chronologicalPeelTime A cutoff u i).measurableSet_eq_le
      (le_refl l)).inter ?_
    have hm : Measurable[A.filtration l] (fun T => ((selectedCycle A T l).length : ℝ)) :=
      (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
        (measurable_selectedCount A hA l).fst
    exact measurableSet_lt measurable_const hm
  have he : chronologicalCutoffPeel A cutoff b u N n =
      ⋃ i : ℕ, ⋃ _ : i < N, G i n ∩ (⋂ k : ℕ, ⋂ _ : k < i, ⋃ l : ℕ, ⋃ _ : l < n, G k l) := by
    ext T
    simp only [chronologicalCutoffPeel, G, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter,
      and_assoc, exists_prop]
  rw [he]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => (hG i n).inter ?_
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun hl =>
      A.filtration.mono hl.le _ (hG k l)

/-- The centered height collected at the first qualifying peel of each age is a martingale
in the full exploration filtration. -/
theorem martingale_chronologicalCutoffHeight (A : PeelingAlgorithm) (hA : A.IsLayers)
    (p : ℕ) (hp : 1 ≤ p) (cutoff b : ℝ) (hb : 2 ≤ b) (u : Ulam) (N : ℕ) :
    Martingale (centeredSelectedHeight A (chronologicalCutoffPeel A cutoff b u N))
      A.filtration (boltzmann p) := by
  apply martingale_centeredSelectedHeight A hA p hp
  · exact measurableSet_chronologicalCutoffPeel A hA cutoff b u N
  · rintro n T ⟨i, hi, htime, hperim, hpast⟩
    exact_mod_cast hb.trans_lt hperim

end PlanarMapsGrowthFragmentations.Corollary18Node
