/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.AbsoluteClockTransport
public import PlanarMapsGrowthFragmentations.Proofs.Corollary18Inputs
public import PlanarMapsGrowthFragmentations.Proofs.Corollary19Diagonal

/-!
# Keeping stopped clock errors on the Boltzmann subsequence coupling
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.Corollary19Node

open Corollary18Node Counting Proposition3Finite

/-- Exceptional maps for the stopped approximation on a prescribed perimeter interval. -/
def badStoppedClock (A : PeelingAlgorithm) (p : ℕ) (u : Ulam) (ε : ℝ)
    (L : ℝ≥0) (δ b B : ℝ) : Set Triangulation :=
  {T | BirthPerimeterIn A u p b B T ∧
    ∃ N ≤ ⌊(p : ℝ) ^ (3 / 2 : ℝ) * L⌋₊,
      let P := fun i => (A.cycle T u i).length
      let i := stoppedIndex P (ε * p) N
      let H := fun k => (Twigs.minOn T.toRootedMap (A.cycle T u k)).toNat
      δ * √(p : ℝ) < |(H i : ℝ) - H 0 -
        (aTri : ℝ) * (∑ k ∈ Finset.range i, 1 / (P k : ℝ))|}

/-- The exceptional event has a well-defined probability on any Boltzmann sample. -/
theorem nullMeasurableSet_badStoppedClock {A : PeelingAlgorithm} (hA : A.IsLayers)
    (p : ℕ) (u : Ulam) (ε : ℝ) (L : ℝ≥0) (δ b B : ℝ) :
    NullMeasurableSet (badStoppedClock A p u ε L δ b B) (boltzmann p) := by
  apply nullMeasurableSet_of_iso
  intro T U h hT
  obtain ⟨e⟩ := iso_mapIso h
  have hc0 := cycle_length_map A e u 0
  change BirthPerimeterIn A u p b B U ∧ _
  refine ⟨?_, ?_⟩
  · have hb := hT.1
    unfold BirthPerimeterIn at hb ⊢
    simpa only [hc0] using hb
  · obtain ⟨N, hN, ht⟩ := hT.2
    refine ⟨N, hN, ?_⟩
    simp only [cycle_length_map A e u, minOn_cycle_map A e hA u]
    exact ht

/-- The diagonal selection is made on the already coupled Boltzmann samples. For any
countable collection of windows and cutoffs it keeps the original sample, with each
of the stopped approximation bounds holding eventually almost surely. -/
theorem exists_subseq_ae_stoppedClock {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    {μ : Measure Ω} {A : PeelingAlgorithm} (hA : A.IsLayers)
    (hApprox : TwigStoppedHeightApproximation) {p : ℕ → ℕ} (htop : Tendsto p atTop atTop)
    {T : ℕ → Ω → Triangulation} (hT : ∀ n, MeasurePreserving (T n) μ (boltzmann (p n)))
    (u : I → Ulam) (ε δ b B : I → ℝ) (L : I → ℝ≥0)
    (hε : ∀ i, 0 < ε i) (hδ : ∀ i, 0 < δ i) (hb : ∀ i, 0 < b i)
    (hB : ∀ i, b i ≤ B i) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ w ∂μ, ∀ i,
      ∀ᶠ n in atTop, T (r n) w ∉
        badStoppedClock A (p (r n)) (u i) (ε i) (L i) (δ i) (b i) (B i) := by
  apply exists_subseq_ae_avoid μ (fun i n =>
    T n ⁻¹' badStoppedClock A (p n) (u i) (ε i) (L i) (δ i) (b i) (B i))
  intro i
  have h := (hApprox A hA (u i) (ε i) (hε i) (L i) (δ i) (hδ i) (b i) (B i)
    (hb i) (hB i)).comp htop
  apply h.congr
  intro n
  exact ((hT n).measure_preimage
    (nullMeasurableSet_badStoppedClock hA (p n) (u i) (ε i) (L i) (δ i) (b i) (B i))).symm

end PlanarMapsGrowthFragmentations.Corollary19Node
