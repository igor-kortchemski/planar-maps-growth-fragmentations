/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Theorem1Tail
public import PlanarMapsGrowthFragmentations.Twigs.BallSizes
public import PlanarMapsGrowthFragmentations.Paths.ClockFloor
public import PlanarMapsGrowthFragmentations.Results.BoltzmannProbability
public import PlanarMapsGrowthFragmentations.Peeling.ReachableRegions

/-!
# Discrete paths and tails for Theorem 1

At a fixed triangulation only finitely many layers occur below a bounded real time, and each layer
has finitely many nonzero twig sizes.  This proves the càdlàg property needed by the ranked
truncation theorem.  Lemma 22 controls the limsup tail probabilities along the Ulam blocks.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.Theorem1Node

open NodeB2 Twigs PeelingD2 Generations CellScale LampertiPath

/-- The ranked absolute-height size paths are càdlàg for every finite triangulation. -/
theorem isCadlag_ranked_sizeAtHeight {A : PeelingAlgorithm} (hA : A.IsLayers)
    (T : Triangulation) [Finite T.Dart] (p : ℕ) :
    IsCadlag fun (t : ℝ≥0) => ranked fun u => (A.sizeAtHeight T u ⌊√(p : ℝ) * t⌋₊ : ℝ) / p := by
  classical
  apply NodeB2.isCadlag_ranked
  · intro u t
    positivity
  · intro u
    exact K4Clocks.isCadlag_natFloorPath _ (Real.sqrt_nonneg (p : ℝ))
      (fun r => (A.sizeAtHeight T u r : ℝ) / p)
  · intro horizon ε hε
    let N := ⌊√(p : ℝ) * horizon⌋₊
    choose W hW using fun r : ℕ => multiset_ballCycles PeelingD2.reachableRegions hA
      (ends_of_finite PeelingD2.reachableRegions hA (T := T)) r
    let F : Finset Ulam := (Finset.range (N + 1)).biUnion fun r => W r
    refine ⟨F, fun t ht => ?_⟩
    have hzero : cubeTail F (fun u => (A.sizeAtHeight T u ⌊√(p : ℝ) * t⌋₊ : ℝ) / p) = 0 := by
      apply ENNReal.tsum_eq_zero.2
      intro u
      have hsize : A.sizeAtHeight T u.1 ⌊√(p : ℝ) * t⌋₊ = 0 := by
        by_contra hn
        apply u.2
        apply Finset.mem_biUnion.2
        refine ⟨⌊√(p : ℝ) * t⌋₊, ?_, (hW _ |>.choose_spec.1 u.1 |>.2 hn)⟩
        simp only [Finset.mem_range, Nat.lt_add_one_iff]
        exact Nat.floor_le_floor (mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg _))
      change ENNReal.ofReal (((A.sizeAtHeight T u.1 ⌊√(p : ℝ) * t⌋₊ : ℝ) / p) ^ 3) = 0
      rw [hsize]
      norm_num
    rw [hzero]
    exact zero_le

/-- Boltzmann triangulations almost surely have càdlàg ranked size paths. -/
theorem ae_isCadlag_ranked_sizeAtHeight {A : PeelingAlgorithm} (hA : A.IsLayers) (p : ℕ) :
    ∀ᵐ T ∂boltzmann p, IsCadlag fun (t : ℝ≥0) =>
      ranked fun u => (A.sizeAtHeight T u ⌊√(p : ℝ) * t⌋₊ : ℝ) / p := by
  filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T hT
  let _ := hT.1
  exact isCadlag_ranked_sizeAtHeight hA T p

/-- The `cubeTail` over `block k` is the tail over the complement of `ulamBlock k`. -/
theorem cubeTail_block_eq (k : ℕ) (x : Ulam → ℝ) : cubeTail (Lemma21Proof.block k) x =
    ∑' u : ↥(ulamBlock k)ᶜ, ENNReal.ofReal (x u.1 ^ 3) := by
  classical
  unfold cubeTail
  change (∑' j : ↥(Lemma21Proof.block k : Set Ulam)ᶜ,
    (fun u => ENNReal.ofReal (x u ^ 3)) j.1) = _
  rw [tsum_subtype ((Lemma21Proof.block k : Set Ulam)ᶜ) (fun u => ENNReal.ofReal (x u ^ 3)),
    tsum_subtype ((ulamBlock k)ᶜ) (fun u => ENNReal.ofReal (x u ^ 3))]
  apply tsum_congr
  intro u
  by_cases hu : u ∈ ulamBlock k <;>
    simp [Set.indicator, Lemma21Proof.mem_block, hu]

/-- **Lemma 22**, in the compact-time `cubeTail` form used by the truncation theorem. -/
theorem tendsto_limsup_discrete_cubeTail (h22 : Lemma22) {A : PeelingAlgorithm}
    (hA : A.IsLayers) (offset : ℕ) (T : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun k => limsup (fun p => boltzmann (p + offset) {S | ∃ t ≤ T,
      ENNReal.ofReal η < cubeTail (Lemma21Proof.block k)
        (fun u => (A.sizeAtHeight S u ⌊√(p + offset : ℕ) * t⌋₊ : ℝ) /
          (p + offset : ℕ))}) atTop) atTop (𝓝 0) := by
  obtain ⟨l, hlim, hl⟩ := h22 A hA η hη
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
  · filter_upwards [] with k
    exact zero_le
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    calc
      _ ≤ limsup (fun p => boltzmann (p + offset) {S | ENNReal.ofReal η <
          ⨆ r, ∑' u : ↥(ulamBlock k)ᶜ,
            ENNReal.ofReal (((A.sizeAtHeight S u r : ℝ) / (p + offset : ℕ)) ^ 3)}) atTop := by
        refine limsup_le_limsup ?_
          (Filter.isCoboundedUnder_le_of_le atTop (fun _ => zero_le)) ?_
        · filter_upwards [] with p
          apply measure_mono
          intro S hS
          obtain ⟨t, ht, hlt⟩ := hS
          rw [cubeTail_block_eq] at hlt
          exact lt_of_lt_of_le hlt (le_iSup (fun r => ∑' u : ↥(ulamBlock k)ᶜ,
            ENNReal.ofReal (((A.sizeAtHeight S u r : ℝ) / (p + offset : ℕ)) ^ 3))
          ⌊√(p + offset : ℕ) * t⌋₊)
        · apply isBoundedUnder_of_eventually_le
          filter_upwards [eventually_ge_atTop (1 : ℕ)] with p hp
          let _ := boltzmannProbability (p + offset) (by omega)
          exact prob_le_one
      _ = l k := ((hlim k hk).comp ((tendsto_add_atTop_iff_nat offset).2 tendsto_id)).limsup_eq

/-- The real-tail estimate implies the `ENNReal` tail hypothesis on every compact horizon. -/
theorem tendsto_measure_limit_cubeTail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {c : ℝ≥0} {ξ : Ω → Ulam → ℝ≥0 → ℝ}
    (hcell : ∀ u, AEPath μ fun ω => cellAt (1 / 2) c (ξ ω) u)
    (hy : ∀ᵐ ω ∂μ, ∀ u, CellPathRegularity (cell (1 / 2) c (ξ ω) u))
    (hcube : ∀ᵐ ω ∂μ, Summable fun u => ⨆ t, cell (1 / 2) c (ξ ω) u t ^ (3 : ℝ))
    (T : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun k => μ {ω | ∃ t ≤ T, ENNReal.ofReal η < cubeTail (Lemma21Proof.block k)
      (fun u => cellAt (1 / 2) c (ξ ω) u t)}) atTop (𝓝 0) := by
  have hpos : ∀ᵐ ω ∂μ, ∀ u t, 0 ≤ cellAt (1 / 2) c (ξ ω) u t := by
    filter_upwards [hy] with ω hω
    exact fun u t => cellAt_nonneg hω u t
  have hsum : ∀ᵐ ω ∂μ, ∀ t, Summable fun u => cellAt (1 / 2) c (ξ ω) u t ^ 3 := by
    filter_upwards [hy, hcube] with ω hω hsum
    exact fun t => summable_cellAt_cube hω hsum t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_measure_iSup_realCubeTail hcell hy hcube hη)
  · filter_upwards [] with k
    exact zero_le
  · filter_upwards [] with k
    rw [measure_cubeTail_eq hpos hsum (Lemma21Proof.block k) T hη]
    apply measure_mono_ae
    filter_upwards [hy, hcube] with ω hω hsum
    rintro ⟨t, _, hlt⟩
    change η < realCubeTail (Lemma21Proof.block k)
      (fun u => cellAt (1 / 2) c (ξ ω) u t) at hlt
    apply lt_of_lt_of_le hlt
    have hbdd : BddAbove (range fun s => realCubeTail (Lemma21Proof.block k)
        (fun u => cellAt (1 / 2) c (ξ ω) u s)) := by
      refine ⟨tailSum (Lemma21Proof.block k)
        (fun u => ⨆ s, cell (1 / 2) c (ξ ω) u s ^ (3 : ℝ)), ?_⟩
      rintro _ ⟨s, rfl⟩
      exact realCubeTail_le_tailSum hω hsum _ _
    exact le_ciSup hbdd t

end PlanarMapsGrowthFragmentations.Theorem1Node
