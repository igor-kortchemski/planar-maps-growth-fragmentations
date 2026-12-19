/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Defs.Skorokhod
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.MetricSpace.Polish

/-!
# The metric space of decreasing cube-summable sequences

This file develops the basic metric and measurability API for `Ell3Dec`.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations

namespace NodeB2

/-- The underlying family of an element of `ℓ³↓` is cube-summable. -/
theorem summable_cube (x : Ell3Dec) : Summable fun i => x i ^ 3 := by
  have h := (lp.memℓp x.1).summable (by norm_num : (0 : ℝ) < (3 : ℝ≥0∞).toReal)
  change Summable (fun i => ((x.1 : lp (fun _ : ℕ => ℝ) 3) i) ^ 3)
  refine h.congr fun i => ?_
  rw [show (3 : ℝ≥0∞).toReal = (3 : ℝ) by norm_num, Real.rpow_ofNat,
    Real.norm_eq_abs, abs_of_nonneg (x.2.2 i)]

/-- Evaluation at a coordinate is nonexpanding on `ℓ³↓`. -/
theorem lipschitz_eval (i : ℕ) : LipschitzWith 1 (fun x : Ell3Dec => x i) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  change dist ((x.1 : lp (fun _ : ℕ => ℝ) 3) i) ((y.1 : lp (fun _ : ℕ => ℝ) 3) i) ≤
    (1 : ℝ≥0) * dist x.1 y.1
  simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using
    (lp.lipschitzWith_one_eval (3 : ℝ≥0∞) i).dist_le_mul x.1 y.1

/-- Every coordinate evaluation on `ℓ³↓` is continuous. -/
theorem continuous_eval (i : ℕ) : Continuous (fun x : Ell3Dec => x i) :=
  (lipschitz_eval i).continuous

/-- The defining antitone and nonnegativity conditions form a closed subset of `lp`. -/
theorem isClosed_ell3Dec :
    IsClosed {x : lp (fun _ : ℕ => ℝ) 3 | Antitone x ∧ ∀ i, 0 ≤ x i} := by
  rw [show {x : lp (fun _ : ℕ => ℝ) 3 | Antitone x ∧ ∀ i, 0 ≤ x i} =
      (⋂ p : {p : ℕ × ℕ // p.1 ≤ p.2},
        {x : lp (fun _ : ℕ => ℝ) 3 | x p.1.2 ≤ x p.1.1}) ∩
        ⋂ i : ℕ, {x : lp (fun _ : ℕ => ℝ) 3 | 0 ≤ x i} by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_inter_iff]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨fun p => h p.2, h'⟩
    · rintro ⟨h, h'⟩
      exact ⟨fun i j hij => h ⟨(i, j), hij⟩, h'⟩]
  refine (isClosed_iInter fun p => ?_).inter (isClosed_iInter fun i => ?_)
  · exact isClosed_le (lp.lipschitzWith_one_eval (3 : ℝ≥0∞) p.1.2).continuous
      (lp.lipschitzWith_one_eval (3 : ℝ≥0∞) p.1.1).continuous
  · exact isClosed_le continuous_const (lp.lipschitzWith_one_eval (3 : ℝ≥0∞) i).continuous

/-- `ℓ³↓` is a complete metric space. -/
noncomputable instance : CompleteSpace Ell3Dec := by
  exact isClosed_ell3Dec.isComplete.completeSpace_coe

/-- Every coordinate evaluation on `ℓ³↓` is measurable. -/
theorem measurable_eval (i : ℕ) : Measurable (fun x : Ell3Dec => x i) :=
  (continuous_eval i).measurable

private noncomputable def finiteRationalPoint {J : Type*} [DecidableEq J]
    (p : ℝ≥0∞) (z : Σ F : Finset J, F → ℚ) : lp (fun _ : J => ℝ) p :=
  ∑ j : z.1, lp.single p (j : J) (z.2 j : ℝ)

/-- Real `lp` over a countable index type is separable at every finite exponent. -/
theorem separableSpace_lp_real (J : Type*) [Countable J] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ∞) : TopologicalSpace.SeparableSpace (lp (fun _ : J => ℝ) p) := by
  classical
  refine TopologicalSpace.SeparableSpace.of_denseRange (finiteRationalPoint (J := J) p) ?_
  rw [Metric.denseRange_iff]
  intro x ε hε
  have hx : HasSum (fun j : J => lp.single p j (x j)) x := lp.hasSum_single hp x
  obtain ⟨F, hF⟩ := (Metric.tendsto_nhds.1 hx (ε / 2) (by positivity)).exists
  rw [dist_comm] at hF
  rw [← F.sum_attach] at hF
  let xr : F → ℝ := fun j => x j
  let g : (F → ℝ) → lp (fun _ : J => ℝ) p :=
    fun q => ∑ j : F, lp.single p (j : J) (q j)
  have hg : Continuous g := by
    refine continuous_finsetSum Finset.univ fun j _ => ?_
    exact (lp.singleContinuousLinearMap ℝ (fun _ : J => ℝ) p (j : J)).continuous.comp
      (continuous_apply j)
  obtain ⟨δ, hδ, hgδ⟩ := Metric.continuousAt_iff.1 hg.continuousAt (ε / 2) (by positivity)
  have hr : DenseRange (fun q : F → ℚ => fun j => (q j : ℝ)) := by
    change DenseRange (Pi.map fun _ : F => ((↑) : ℚ → ℝ))
    exact DenseRange.piMap (fun _ : F => Rat.denseRange_cast (𝕜 := ℝ))
  obtain ⟨q, hq⟩ := Metric.denseRange_iff.1 hr xr δ hδ
  rw [dist_comm] at hq
  refine ⟨⟨F, q⟩, ?_⟩
  calc
    dist x (finiteRationalPoint p ⟨F, q⟩) ≤
        dist x (g xr) + dist (g xr) (finiteRationalPoint p ⟨F, q⟩) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
      apply add_lt_add
      · simpa only [g, xr, Finset.univ_eq_attach] using hF
      · have h := hgδ (x := fun j => (q j : ℝ)) hq
        simpa only [g, xr, finiteRationalPoint, dist_comm] using h
    _ = ε := add_halves ε

/-- `ℓ³↓` is second countable, and hence separable. -/
noncomputable instance : SecondCountableTopology Ell3Dec := by
  let _ : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ => ℝ) 3) :=
    separableSpace_lp_real ℕ 3 (by norm_num)
  let _ : SecondCountableTopology (lp (fun _ : ℕ => ℝ) 3) :=
    UniformSpace.secondCountable_of_separable _
  exact inferInstanceAs (SecondCountableTopology
    {x : lp (fun _ : ℕ => ℝ) 3 // Antitone x ∧ ∀ i, 0 ≤ x i})

noncomputable instance : TopologicalSpace.SeparableSpace Ell3Dec :=
  TopologicalSpace.SecondCountableTopology.to_separableSpace

/-- The cube of the `ℓ³` distance is the sum of the cubes of coordinate distances. -/
theorem dist_cube (x y : Ell3Dec) : dist x y ^ 3 = ∑' i, |x i - y i| ^ 3 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (3 : ℝ≥0∞).toReal) (x.1 - y.1)
  calc
    dist x y ^ 3 = dist x.1 y.1 ^ 3 := by
      exact congrArg (fun d : ℝ => d ^ 3)
        (Subtype.dist_eq (p := fun x : lp (fun _ : ℕ => ℝ) 3 => Antitone x ∧ ∀ i, 0 ≤ x i) x y)
    _ = ‖x.1 - y.1‖ ^ 3 := by rw [dist_eq_norm]
    _ = ‖x.1 - y.1‖ ^ (3 : ℝ≥0∞).toReal := by norm_num
    _ = ∑' i, ‖(x.1 - y.1) i‖ ^ (3 : ℝ≥0∞).toReal := h
    _ = ∑' i, |x i - y i| ^ 3 := by
      apply tsum_congr
      intro i
      simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs,
        lp.coeFn_sub, Pi.sub_apply]
      rfl

/-- Coordinate evaluations generate the Borel σ-algebra of `ℓ³↓`. -/
theorem borel_eq_iSup_comap_eval :
    borel Ell3Dec = ⨆ i, (borel ℝ).comap (fun x : Ell3Dec => x i) := by
  let m : MeasurableSpace Ell3Dec := ⨆ i, (borel ℝ).comap (fun x : Ell3Dec => x i)
  have heval (i : ℕ) : @Measurable Ell3Dec ℝ m _ (fun x => x i) := by
    exact Measurable.of_comap_le (le_iSup (fun i => (borel ℝ).comap (fun x : Ell3Dec => x i)) i)
  have hpow (z : Ell3Dec) : @Measurable Ell3Dec ℝ m _ (fun x => dist x z ^ 3) := by
    have hsum : @Measurable Ell3Dec ℝ m _ (fun x => ∑' i, |x i - z i| ^ 3) := by
      exact Measurable.tsum fun i => (((heval i).sub measurable_const).norm.pow_const 3)
    simpa only [dist_cube] using hsum
  have hball (z : Ell3Dec) (r : ℝ) : @MeasurableSet Ell3Dec m (Metric.ball z r) := by
    by_cases hr : 0 < r
    · have heq : Metric.ball z r = {x : Ell3Dec | dist x z ^ 3 < r ^ 3} := by
        ext x
        simp only [Metric.mem_ball, mem_ofPred_eq]
        exact (pow_lt_pow_iff_left₀ dist_nonneg hr.le (by norm_num : 3 ≠ 0)).symm
      rw [heq]
      exact measurableSet_lt (hpow z) measurable_const
    · rw [Metric.ball_eq_empty.mpr (not_lt.mp hr)]
      exact MeasurableSet.empty
  apply le_antisymm
  · refine MeasurableSpace.generateFrom_le fun U hU => ?_
    change IsOpen U at hU
    let u : ℕ → Ell3Dec := TopologicalSpace.denseSeq Ell3Dec
    have hopen : U = ⋃ n : ℕ, ⋃ r : {r : ℚ // Metric.ball (u n) r ⊆ U},
        Metric.ball (u n) r := by
      ext x
      constructor
      · intro hx
        obtain ⟨ε, hε, hballU⟩ := Metric.isOpen_iff.1 hU x hx
        obtain ⟨n, hn⟩ := Metric.denseRange_iff.1
          (TopologicalSpace.denseRange_denseSeq Ell3Dec) x (ε / 2) (by positivity)
        have hn' : dist x (u n) < ε := hn.trans (by linarith)
        have hnr : dist x (u n) < ε - dist x (u n) := by linarith
        obtain ⟨r : ℚ, hr₁, hr₂⟩ := exists_rat_btwn hnr
        have hxball : x ∈ Metric.ball (u n) (r : ℝ) := by
          simpa only [Metric.mem_ball] using hr₁
        have hsub : Metric.ball (u n) (r : ℝ) ⊆ U := by
          intro y hy
          apply hballU
          rw [Metric.mem_ball, dist_comm]
          calc
            dist x y ≤ dist x (u n) + dist (u n) y := dist_triangle _ _ _
            _ < dist x (u n) + (ε - dist x (u n)) := by
              apply add_lt_add_right
              have hy' : dist (u n) y < (r : ℝ) := by
                simpa only [Metric.mem_ball, dist_comm] using hy
              exact hy'.trans hr₂
            _ = ε := by ring
        exact Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨⟨r, hsub⟩, hxball⟩⟩
      · intro hx
        simp only [Set.mem_iUnion] at hx
        obtain ⟨n, r, hxr⟩ := hx
        exact r.2 hxr
    rw [hopen]
    exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun r => hball (u n) r
  · exact iSup_le fun i => (continuous_eval i).borel_measurable.comap_le

end NodeB2

end PlanarMapsGrowthFragmentations
