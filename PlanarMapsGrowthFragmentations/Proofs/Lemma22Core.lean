/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma22Convergence

/-!
# Vanishing cubic mass outside a growing block
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations

/-- Lemma 22 from the finite-family convergence and limiting cell-system estimates. -/
theorem lemma22_of_inputs {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (h : Lemma22Inputs Ω μ ξ) :
    Lemma22 := by
  intro A hA δ hδ
  let l k := μ {ω | ENNReal.ofReal δ < TailAtomless.tailSup (1 / 2) (2 * tTri / aTri) ξ k ω}
  refine ⟨l, fun k hk => Lemma22Proof.tendsto_discreteTail_probability h hA hk hδ, ?_⟩
  refine (Lemma22Proof.tendsto_limsup_discreteTail h.toLemma21Inputs hA hδ).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  exact (Lemma22Proof.tendsto_discreteTail_probability h hA hk hδ).limsup_eq

end PlanarMapsGrowthFragmentations
