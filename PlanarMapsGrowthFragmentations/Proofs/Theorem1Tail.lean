/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Theorem1Summability
public import PlanarMapsGrowthFragmentations.Paths.LawRanked
public import PlanarMapsGrowthFragmentations.Proofs.Lemma21Exits
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The limiting cubic tails for Theorem 1

The uniform cubic supremum dominates every tail, at every time.  This gives both convergence of
the full-time tail suprema and their measurability: dominated convergence shows that a tail is
right-continuous in time, so its full-time supremum can be taken over nonnegative rationals.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal NNRat

namespace PlanarMapsGrowthFragmentations.Theorem1Node

open Generations CellScale LampertiPath NodeB2

/-- The real tail sum outside a finite set. -/
noncomputable def tailSum {J : Type*} (F : Finset J) (x : J → ℝ) : ℝ :=
  ∑' j : {j // j ∉ F}, x j

/-- The real tail sum of cubes outside a finite set. -/
noncomputable def realCubeTail {J : Type*} (F : Finset J) (x : J → ℝ) : ℝ :=
  tailSum F (fun j => x j ^ 3)

/-- Cube-summability of the supremum bounds gives cube-summability at every absolute time. -/
theorem summable_cellAt_cube {c : ℝ≥0} {y : Ulam → ℝ≥0 → ℝ}
    (hy : ∀ u, CellPathRegularity (cell (1 / 2) c y u))
    (hcube : Summable fun u => ⨆ t, cell (1 / 2) c y u t ^ (3 : ℝ)) (t : ℝ≥0) :
    Summable fun u => cellAt (1 / 2) c y u t ^ 3 := by
  apply Summable.of_nonneg_of_le (fun u => pow_nonneg (cellAt_nonneg hy u t) 3) _ hcube
  intro u
  rw [← Real.rpow_natCast _ 3]
  exact cellAt_cube_le_iSup hy u t

/-- Real cube tails decrease when the finite set grows. -/
theorem realCubeTail_anti {J : Type*} {x : J → ℝ} (hx : ∀ j, 0 ≤ x j)
    (hsum : Summable fun j => x j ^ 3) : Antitone fun F : Finset J => realCubeTail F x := by
  intro F G hFG
  change (∑' j : ↥(G : Set J)ᶜ, (fun j => x j ^ 3) j) ≤
    ∑' j : ↥(F : Set J)ᶜ, (fun j => x j ^ 3) j
  rw [tsum_subtype ((G : Set J)ᶜ) (fun j => x j ^ 3),
    tsum_subtype ((F : Set J)ᶜ) (fun j => x j ^ 3)]
  apply Summable.tsum_le_tsum
  · exact Set.indicator_le_indicator_of_subset
      (fun v hv hvF => hv (hFG hvF)) (fun u => pow_nonneg (hx u) 3)
  · exact hsum.indicator _
  · exact hsum.indicator _

/-- The Ulam blocks are monotone and cofinal among finite sets. -/
theorem tendsto_block_atTop : Tendsto Lemma21Proof.block atTop atTop := by
  apply tendsto_atTop.2
  intro F
  apply (Finset.eventually_all F).2
  intro u _
  filter_upwards [eventually_ge_atTop (u.sum + u.length + 1)] with k hk
  rw [Lemma21Proof.mem_block]
  constructor
  · omega
  · intro j hj
    have hjs := List.le_sum_of_mem hj
    omega

/-- The tail is right-continuous under a uniform summable cubic bound. -/
theorem isRightContinuous_realCubeTail {c : ℝ≥0} {y : Ulam → ℝ≥0 → ℝ}
    (hy : ∀ u, CellPathRegularity (cell (1 / 2) c y u))
    (hcube : Summable fun u => ⨆ t, cell (1 / 2) c y u t ^ (3 : ℝ))
    (hcad : ∀ u, IsCadlag (cellAt (1 / 2) c y u)) (F : Finset Ulam) :
    IsRightContinuous fun t => realCubeTail F (fun u => cellAt (1 / 2) c y u t) := by
  intro t
  apply tendsto_tsum_of_dominated_convergence
    (bound := fun u : {u // u ∉ F} => ⨆ s, cell (1 / 2) c y u.1 s ^ (3 : ℝ))
    (hcube.subtype _)
  · intro u
    exact ((hcad u.1).isRightContinuous t).pow 3
  · filter_upwards [] with s u
    rw [Real.norm_of_nonneg (pow_nonneg (cellAt_nonneg hy u.1 s) 3), ← Real.rpow_natCast _ 3]
    exact cellAt_cube_le_iSup hy u.1 s

/-- The uniform supremum controls each tail, uniformly in time. -/
theorem realCubeTail_le_tailSum {c : ℝ≥0} {y : Ulam → ℝ≥0 → ℝ}
    (hy : ∀ u, CellPathRegularity (cell (1 / 2) c y u))
    (hcube : Summable fun u => ⨆ t, cell (1 / 2) c y u t ^ (3 : ℝ))
    (F : Finset Ulam) (t : ℝ≥0) :
    realCubeTail F (fun u => cellAt (1 / 2) c y u t) ≤
      tailSum F (fun u => ⨆ s, cell (1 / 2) c y u s ^ (3 : ℝ)) := by
  unfold realCubeTail tailSum
  apply Summable.tsum_le_tsum
  · intro u
    dsimp only
    rw [← Real.rpow_natCast _ 3]
    exact cellAt_cube_le_iSup hy u.1 t
  · exact (Finset.summable_compl_iff F).2 (summable_cellAt_cube hy hcube t)
  · exact hcube.subtype _

/-- Uniform summability makes the full-time real tail suprema tend to zero. -/
theorem tendsto_iSup_realCubeTail {c : ℝ≥0} {y : Ulam → ℝ≥0 → ℝ}
    (hy : ∀ u, CellPathRegularity (cell (1 / 2) c y u))
    (hcube : Summable fun u => ⨆ t, cell (1 / 2) c y u t ^ (3 : ℝ)) :
    Tendsto (fun k => ⨆ t, realCubeTail (Lemma21Proof.block k)
      (fun u => cellAt (1 / 2) c y u t)) atTop (𝓝 0) := by
  let b : Ulam → ℝ := fun u => ⨆ t, cell (1 / 2) c y u t ^ (3 : ℝ)
  have hle (k : ℕ) (t : ℝ≥0) : realCubeTail (Lemma21Proof.block k)
      (fun u => cellAt (1 / 2) c y u t) ≤ tailSum (Lemma21Proof.block k) b :=
    realCubeTail_le_tailSum hy hcube _ _
  have hbound : Tendsto (fun k => tailSum (Lemma21Proof.block k) b) atTop (𝓝 0) := by
    simpa only [Function.comp_def, tailSum] using
      (tendsto_tsum_compl_atTop_zero b).comp tendsto_block_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
  · filter_upwards [] with k
    have hbdd : BddAbove (range fun t => realCubeTail (Lemma21Proof.block k)
        (fun u => cellAt (1 / 2) c y u t)) := by
      refine ⟨tailSum (Lemma21Proof.block k) b, ?_⟩
      rintro _ ⟨t, rfl⟩
      exact hle k t
    exact le_ciSup_of_le hbdd 0 (tsum_nonneg fun u => pow_nonneg (cellAt_nonneg hy u.1 0) 3)
  · filter_upwards [] with k
    exact ciSup_le (hle k)

/-- The full-time tail suprema are almost everywhere measurable. -/
theorem aemeasurable_iSup_realCubeTail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : ℝ≥0} {ξ : Ω → Ulam → ℝ≥0 → ℝ}
    (hcell : ∀ u, AEPath μ fun ω => cellAt (1 / 2) c (ξ ω) u)
    (hy : ∀ᵐ ω ∂μ, ∀ u, CellPathRegularity (cell (1 / 2) c (ξ ω) u))
    (hcube : ∀ᵐ ω ∂μ, Summable fun u => ⨆ t, cell (1 / 2) c (ξ ω) u t ^ (3 : ℝ))
    (F : Finset Ulam) :
    AEMeasurable (fun ω => ⨆ t, realCubeTail F (fun u => cellAt (1 / 2) c (ξ ω) u t)) μ := by
  apply CellSup.aemeasurable_iSup_of_rightContinuous
  · intro q
    exact AEMeasurable.tsum fun u => ((hcell u.1).1 (q : ℝ≥0)).pow_const 3
  · filter_upwards [hy, hcube, ae_all_iff.2 fun u => (hcell u).2] with ω hω hsum hcad
    exact isRightContinuous_realCubeTail hω hsum hcad F

/-- Probabilities of positive limiting tail suprema tend to zero along the Ulam blocks. -/
theorem tendsto_measure_iSup_realCubeTail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {c : ℝ≥0} {ξ : Ω → Ulam → ℝ≥0 → ℝ}
    (hcell : ∀ u, AEPath μ fun ω => cellAt (1 / 2) c (ξ ω) u)
    (hy : ∀ᵐ ω ∂μ, ∀ u, CellPathRegularity (cell (1 / 2) c (ξ ω) u))
    (hcube : ∀ᵐ ω ∂μ, Summable fun u => ⨆ t, cell (1 / 2) c (ξ ω) u t ^ (3 : ℝ))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun k => μ {ω | η < ⨆ t, realCubeTail (Lemma21Proof.block k)
      (fun u => cellAt (1 / 2) c (ξ ω) u t)}) atTop (𝓝 0) := by
  let E : ℕ → Set Ω := fun k => {ω | η < ⨆ t, realCubeTail (Lemma21Proof.block k)
    (fun u => cellAt (1 / 2) c (ξ ω) u t)}
  have hmeas (k : ℕ) : NullMeasurableSet (E k) μ :=
    nullMeasurableSet_lt aemeasurable_const (aemeasurable_iSup_realCubeTail hcell hy hcube _)
  have hanti : ∀ᵐ ω ∂μ, Antitone fun k => ω ∈ E k := by
    filter_upwards [hy, hcube] with ω hω hsum k l hkl hmem
    change η < _ at hmem
    change η < _
    apply lt_of_lt_of_le hmem
    apply ciSup_le
    intro t
    have htail : realCubeTail (Lemma21Proof.block l)
        (fun u => cellAt (1 / 2) c (ξ ω) u t) ≤ realCubeTail (Lemma21Proof.block k)
        (fun u => cellAt (1 / 2) c (ξ ω) u t) := realCubeTail_anti
      (fun u => cellAt_nonneg hω u t) (summable_cellAt_cube hω hsum t)
      (show Lemma21Proof.block k ≤ Lemma21Proof.block l by
        intro u hu
        rw [Lemma21Proof.mem_block] at hu ⊢
        exact ⟨hu.1.trans hkl, fun j hj => (hu.2 j hj).trans_le hkl⟩)
    apply htail.trans
    have hbdd : BddAbove (range fun s => realCubeTail (Lemma21Proof.block k)
        (fun u => cellAt (1 / 2) c (ξ ω) u s)) := by
      refine ⟨tailSum (Lemma21Proof.block k)
        (fun u => ⨆ s, cell (1 / 2) c (ξ ω) u s ^ (3 : ℝ)), ?_⟩
      rintro _ ⟨s, rfl⟩
      exact realCubeTail_le_tailSum hω hsum _ _
    exact le_ciSup hbdd t
  have hinter : μ (⋂ k, E k) = ⨅ k, μ (E k) :=
    measure_iInter_of_ae_antitone hanti hmeas ⟨0, measure_ne_top _ _⟩
  have hmeasureAnti : Antitone fun k => μ (E k) := by
    intro k l hkl
    apply measure_mono_ae
    filter_upwards [hanti] with ω hω hmem
    exact hω hkl hmem
  have hzero : Tendsto (fun k => μ (E k)) atTop (𝓝 (μ (⋂ k, E k))) := by
    rw [hinter]
    exact tendsto_atTop_iInf hmeasureAnti
  rw [show μ (⋂ k, E k) = 0 from ?_] at hzero
  · exact hzero
  apply measure_mono_null (show (⋂ k, E k) ⊆ {ω | ¬Tendsto (fun k => ⨆ t,
      realCubeTail (Lemma21Proof.block k) (fun u => cellAt (1 / 2) c (ξ ω) u t))
      atTop (𝓝 0)} from ?_)
  · filter_upwards [hy, hcube] with ω hω hsum
    exact tendsto_iSup_realCubeTail hω hsum
  · intro ω hω htend
    obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hη)).exists
    have hmem := Set.mem_iInter.mp hω k
    change η < _ at hmem
    exact (not_lt_of_ge hk.le) hmem

end PlanarMapsGrowthFragmentations.Theorem1Node
