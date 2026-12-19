/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary18Inputs

/-!
# The centered clock estimate at a prescribed starting perimeter
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical

namespace PlanarMapsGrowthFragmentations.Corollary18Node

open Lemma13Geometry

/-- Lemma 13 gives the discrete reciprocal-sum estimate when the twig is a root with any
diverging initial perimeter. -/
theorem tendsto_measure_rootStoppedSumError {A : PeelingAlgorithm} (hA : A.IsLayers)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) (L : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun m : ℕ => boltzmann m {T |
      ∃ N ≤ ⌊(m : ℝ) ^ (3 / 2 : ℝ) * L⌋₊,
        let P := fun i => (A.cycle T [] i).length
        let i := stoppedIndex P (ε * m) N
        δ * √(m : ℝ) < |((A.minHeight T i).toNat : ℝ) -
          (aTri : ℝ) * (∑ k ∈ Finset.range i, 1 / (P k : ℝ))|}) atTop (𝓝 0) := by
  let a (m : ℕ) := (m : ℝ) ^ (3 / 2 : ℝ)
  let U (m : ℕ) := {T | ∃ t ≤ L, δ / 2 < |rootStoppedHeight A ε m T t -
    (aTri : ℝ) * stoppedReciprocal (rootPerimeterPath A m T) (rootEntranceMark A ε m T) t|}
  have hU : Tendsto (fun m => boltzmann m (U m)) atTop (𝓝 0) :=
    rootStoppedHeightApproximation_of_expected_boundary boundaryOccupation A hA ε hε hε₁ L
      (δ / 2) (by positivity)
  have hcast : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ha := (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 2 by norm_num)).comp hcast
  have hsm : Tendsto (fun m => (aTri : ℝ) * (1 / ε / a m)) atTop (𝓝 0) := by
    simpa only [a, mul_zero] using
      (tendsto_const_nhds.div_atTop ha : Tendsto (fun m => (1 / ε) / a m) atTop (𝓝 0))
        |>.const_mul (aTri : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ), hsm.eventually_lt_const (half_pos hδ)]
    with m hm hmesh
  apply measure_mono_ae
  filter_upwards [BoltzmannProbability.ae_finite_perimeter m] with T ht
  let := ht.1
  rintro ⟨N, hN, hbad⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hpos : 0 < a m := Real.rpow_pos_of_pos hmR _
  let t : ℝ≥0 := ⟨(N : ℝ) / a m, by positivity⟩
  have htime : t ≤ L := by
    change (N : ℝ) / a m ≤ (L : ℝ)
    apply (div_le_iff₀ hpos).mpr
    rw [mul_comm]
    exact (by exact_mod_cast hN : (N : ℝ) ≤ ⌊a m * L⌋₊).trans
      (Nat.floor_le (by positivity))
  have hfloor : ⌊a m * (t : ℝ)⌋₊ = N := by
    change ⌊a m * ((N : ℝ) / a m)⌋₊ = N
    rw [mul_div_cancel₀ _ hpos.ne', Nat.floor_natCast]
  obtain ⟨k, hk⟩ := exists_root_entrance hA T (show 0 ≤ ε * (m : ℝ) by positivity)
  have hex : ∃ k, ((A.cycle T [] k).length : ℝ) ≤ ε * m := ⟨k, hk⟩
  have hstopped := rootStoppedHeight_eq_cutIndex A ε m T t hex
  have hI := abs_root_integral_mesh_error_le A hε hm T t hex
  change ⌊(m : ℝ) ^ (3 / 2 : ℝ) * (t : ℝ)⌋₊ = N at hfloor
  rw [hfloor] at hstopped hI
  refine ⟨t, htime, ?_⟩
  rw [hstopped]
  let i := cutIndex A (ε * m) N T
  let H := ((A.minHeight T i).toNat : ℝ)
  let Q := ∑ k ∈ Finset.range i, 1 / ((A.cycle T [] k).length : ℝ)
  let I := stoppedReciprocal (rootPerimeterPath A m T) (rootEntranceMark A ε m T) t
  change δ * √(m : ℝ) < |H - (aTri : ℝ) * Q| at hbad
  change |I - Q / √(m : ℝ)| ≤ 1 / ε / a m at hI
  change δ / 2 < |H / √(m : ℝ) - (aTri : ℝ) * I|
  have hs := Real.sqrt_pos.2 hmR
  have herr : δ < |H / √(m : ℝ) - (aTri : ℝ) * (Q / √(m : ℝ))| := by
    rw [← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hs, lt_div_iff₀ hs]
    exact hbad
  have htri := abs_add_le (H / √(m : ℝ) - (aTri : ℝ) * I)
    ((aTri : ℝ) * (I - Q / √(m : ℝ)))
  rw [show H / √(m : ℝ) - (aTri : ℝ) * I + (aTri : ℝ) * (I - Q / √(m : ℝ)) =
    H / √(m : ℝ) - (aTri : ℝ) * (Q / √(m : ℝ)) by ring,
    abs_mul, abs_of_nonneg (NNReal.coe_nonneg aTri)] at htri
  have hterm := (mul_le_mul_of_nonneg_left hI (NNReal.coe_nonneg aTri)).trans_lt hmesh
  linarith

private theorem stoppedIndex_le (P : ℕ → ℕ) (b : ℝ) (N : ℕ) :
    stoppedIndex P b N ≤ N := by
  unfold stoppedIndex
  split
  · exact min_le_left _ _
  · exact le_rfl

private theorem stoppedIndex_eq_self {P : ℕ → ℕ} {b : ℝ} {N : ℕ}
    (h : ∀ i < N, b < P i) : stoppedIndex P b N = N := by
  unfold stoppedIndex
  split
  · rename_i he
    exact min_eq_left (le_of_not_gt fun hi => (h _ hi).not_ge (Nat.find_spec he))
  · rfl

/-- The root clock estimate is uniform over initial perimeters `m` on any compact interval
of rescaled sizes, with the time mesh, size cutoff, and height all normalized by the ambient
perimeter `p`. -/
theorem eventually_measure_rootStoppedSumError_lt {A : PeelingAlgorithm} (hA : A.IsLayers)
    {ε δ b B : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hb : 0 < b) (hbB : b ≤ B)
    (L : ℝ≥0) {α : ℝ≥0∞} (hα : 0 < α) :
    ∀ᶠ p : ℕ in atTop, ∀ m : ℕ, b * p ≤ (m : ℝ) → (m : ℝ) ≤ B * p →
      boltzmann m {T |
        ∃ N ≤ ⌊(p : ℝ) ^ (3 / 2 : ℝ) * L⌋₊,
          let P := fun i => (A.cycle T [] i).length
          let i := stoppedIndex P (ε * p) N
          δ * √(p : ℝ) < |((A.minHeight T i).toNat : ℝ) -
            (aTri : ℝ) * (∑ k ∈ Finset.range i, 1 / (P k : ℝ))|} < α := by
  have hB := hb.trans_le hbB
  let ε' := min (1 / 2) (ε / B)
  have he' : 0 < ε' := lt_min (by norm_num) (div_pos hε hB)
  have he₁ : ε' < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let d := b ^ (3 / 2 : ℝ)
  have hd : 0 < d := Real.rpow_pos_of_pos hb _
  let L' := L / d.toNNReal
  let δ' := δ / √B
  have hδ' : 0 < δ' := div_pos hδ (Real.sqrt_pos.2 hB)
  have hlim := tendsto_measure_rootStoppedSumError hA he' he₁ L' hδ'
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hα))
  have hcast : Tendsto (fun p : ℕ => (p : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [(hcast.const_mul_atTop hb).eventually_ge_atTop (m₀ : ℝ)] with p hp
  intro m hm₁ hm₂
  have hm : m₀ ≤ m := by exact_mod_cast hp.trans hm₁
  apply lt_of_le_of_lt (measure_mono ?_) (hm₀ m hm)
  rintro T ⟨N, hN, herror⟩
  let P (i : ℕ) := (A.cycle T [] i).length
  let i := stoppedIndex P (ε * p) N
  have hi : i ≤ N := stoppedIndex_le P _ _
  have hcut : ε' * (m : ℝ) ≤ ε * p := calc
    ε' * (m : ℝ) ≤ (ε / B) * m := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    _ ≤ (ε / B) * (B * p) := mul_le_mul_of_nonneg_left hm₂ (by positivity)
    _ = _ := by field_simp
  have hstop : stoppedIndex P (ε' * m) i = i := stoppedIndex_eq_self fun j hj =>
    hcut.trans_lt (lt_perimeter_of_lt_stoppedIndex hj)
  have hscale : d * (p : ℝ) ^ (3 / 2 : ℝ) ≤ (m : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← Real.mul_rpow hb.le (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow (by positivity) hm₁ (by norm_num)
  have htime : (p : ℝ) ^ (3 / 2 : ℝ) * L ≤ (m : ℝ) ^ (3 / 2 : ℝ) * (L' : ℝ) := by
    rw [NNReal.coe_div, Real.coe_toNNReal _ hd.le, ← mul_div_assoc, le_div_iff₀ hd]
    calc
      _ = (d * (p : ℝ) ^ (3 / 2 : ℝ)) * L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hscale L.2
  have hi' := hi.trans (hN.trans (Nat.floor_mono htime))
  refine ⟨i, hi', ?_⟩
  have hsqrt : √(m : ℝ) ≤ √B * √(p : ℝ) := by
    rw [← Real.sqrt_mul hB.le]
    exact Real.sqrt_le_sqrt hm₂
  have hheight : δ' * √(m : ℝ) ≤ δ * √(p : ℝ) := calc
    _ ≤ δ' * (√B * √(p : ℝ)) := mul_le_mul_of_nonneg_left hsqrt hδ'.le
    _ = _ := by dsimp [δ']; field_simp
  change δ' * √(m : ℝ) < |((A.minHeight T (stoppedIndex P (ε' * m) i)).toNat : ℝ) -
    (aTri : ℝ) * (∑ k ∈ Finset.range (stoppedIndex P (ε' * m) i), 1 / (P k : ℝ))|
  rw [hstop]
  exact hheight.trans_lt herror

end PlanarMapsGrowthFragmentations.Corollary18Node
