/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.GenerationsLifetimesMoments

/-!
# Finite extinction from the generation absorption bounds
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.Generations

open CellScale LampertiPath

private theorem absorptionTime_of_cellRegularity {f : ℝ≥0 → ℝ} (hf : CellPathRegularity f) :
    ∃ T : ℝ≥0, 0 < T ∧ absorptionTime f = T ∧ (∀ t < T, 0 < f t) ∧ ∀ t ≥ T, f t = 0 := by
  obtain ⟨T, hT, hpos, hzero, hdrop⟩ := hf.2.2.2.1
  refine ⟨T, hT, ?_, hpos, hzero⟩
  rw [absorptionTime, show {t | f t = 0} = Ici T by
    ext t
    exact ⟨fun ht => le_of_not_gt fun hlt => (hpos t hlt).ne' ht, fun ht => hzero t ht⟩, csInf_Ici]

private theorem absorptionMoment_of_cellRegularity {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} {c : ℝ≥0} {u : Ulam} {ω : Ω}
    (hy : CellPathRegularity (cell (1 / 2) c (ξ ω) u)) :
    ∃ T : ℝ≥0, 0 < T ∧ absorptionMoment ξ (1 / 2) c u ω = T ∧
      (∀ t < T, 0 < cell (1 / 2) c (ξ ω) u t) ∧ ∀ t ≥ T, cell (1 / 2) c (ξ ω) u t = 0 := by
  obtain ⟨T, hT, habs, hpos, hzero⟩ := absorptionTime_of_cellRegularity hy
  refine ⟨T, hT, ?_, hpos, hzero⟩
  rw [absorptionMoment, habs, ENNReal.ofReal_coe_nnreal]

private theorem birthTime_le_prefix {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} {c : ℝ≥0} (ω : Ω)
    (hy : ∀ u, CellPathRegularity (cell (1 / 2) c (ξ ω) u)) (u : Ulam) :
    birthTime (1 / 2) c (ξ ω) u ≤
      ∑ k ∈ Finset.range u.length, generationAbsorptionSup ξ (1 / 2) c k ω := by
  induction u with
  | nil => simp [birthTime]
  | cons j u ih =>
      obtain ⟨T, hT, habs, hpos, hzero⟩ :=
        absorptionMoment_of_cellRegularity (ω := ω) (hy u)
      obtain ⟨t, ht⟩ := exists_isRankedJump (hy u).2.1 hzero
        (hy u).2.2.2.2.2 j
      have htT : t ≤ T := by
        by_contra hnot
        have hTt : T < t := lt_of_not_ge hnot
        have hdrop := drop_eq_zero_of_absorbed hzero hTt
        have htpos := ht.1
        rw [hdrop] at htpos
        exact (lt_irrefl 0 htpos)
      have hjump : jumpTime (cell (1 / 2) c (ξ ω) u) j = (t : ℝ≥0∞) :=
        jumpTime_of_isRankedJump (hy u).2.1 hzero ht
      have htabs : (t : ℝ≥0∞) ≤ absorptionMoment ξ (1 / 2) c u ω := by
        rw [habs]
        exact ENNReal.coe_le_coe.mpr htT
      calc
        birthTime (1 / 2) c (ξ ω) (j :: u) =
            birthTime (1 / 2) c (ξ ω) u + (t : ℝ≥0∞) := by
          simp only [birthTime, birthAge, hjump]
        _ ≤ (∑ k ∈ Finset.range u.length, generationAbsorptionSup ξ (1 / 2) c k ω) +
            absorptionMoment ξ (1 / 2) c u ω := add_le_add ih htabs
        _ ≤ (∑ k ∈ Finset.range u.length, generationAbsorptionSup ξ (1 / 2) c k ω) +
            generationAbsorptionSup ξ (1 / 2) c u.length ω := by
          refine add_le_add le_rfl ?_
          exact le_iSup (fun v : generation u.length => absorptionMoment ξ (1 / 2) c v.1 ω)
            ⟨u, rfl⟩
        _ = _ := by simp only [List.length_cons, Finset.sum_range_succ]

private theorem birthTime_add_absorption_le {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} {c : ℝ≥0} (ω : Ω)
    (hy : ∀ u, CellPathRegularity (cell (1 / 2) c (ξ ω) u)) (u : Ulam) :
    birthTime (1 / 2) c (ξ ω) u + absorptionMoment ξ (1 / 2) c u ω ≤
      ∑ k ∈ Finset.range (u.length + 1), generationAbsorptionSup ξ (1 / 2) c k ω := by
  calc
    _ ≤ (∑ k ∈ Finset.range u.length, generationAbsorptionSup ξ (1 / 2) c k ω) +
        generationAbsorptionSup ξ (1 / 2) c u.length ω := by
      apply add_le_add (birthTime_le_prefix ω hy u)
      exact le_iSup (fun v : generation u.length => absorptionMoment ξ (1 / 2) c v.1 ω)
        ⟨u, rfl⟩
    _ = _ := by rw [Finset.sum_range_succ]

private theorem finiteExtinction_of_finite_generation_sum {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} {c : ℝ≥0} (ω : Ω)
    (hy : ∀ u, CellPathRegularity (cell (1 / 2) c (ξ ω) u))
    (hsum : ∑' n, generationAbsorptionSup ξ (1 / 2) c n ω < ⊤) :
    extinctionTime (1 / 2) c (ξ ω) < ⊤ := by
  let S : ℝ≥0∞ := ∑' n, generationAbsorptionSup ξ (1 / 2) c n ω
  let T : ℝ≥0 := S.toNNReal
  have hdeath (u : Ulam) : birthTime (1 / 2) c (ξ ω) u +
      absorptionMoment ξ (1 / 2) c u ω ≤ S := by
    exact (birthTime_add_absorption_le ω hy u).trans (ENNReal.sum_le_tsum _)
  have hTS : (T : ℝ≥0∞) = S := ENNReal.coe_toNNReal hsum.ne
  have hbirth (u : Ulam) : birthTime (1 / 2) c (ξ ω) u ≤ (T : ℝ≥0∞) := by
    have h := (hdeath u).trans_eq (ENNReal.coe_toNNReal hsum.ne).symm
    exact le_trans (by simp) h
  have hbirth_top (u : Ulam) : birthTime (1 / 2) c (ξ ω) u ≠ ⊤ := by
    exact ne_top_of_le_ne_top hsum.ne (le_trans (by simp) (hdeath u))
  have hdead (u : Ulam) : cellAt (1 / 2) c (ξ ω) u T = 0 := by
    classical
    rw [cellAt, ite_eq_left (hbirth u)]
    obtain ⟨A, hA, habs, -, hzero⟩ := absorptionMoment_of_cellRegularity (ω := ω) (hy u)
    have hage : A ≤ T - (birthTime (1 / 2) c (ξ ω) u).toNNReal := by
      apply ENNReal.coe_le_coe.mp
      rw [ENNReal.coe_sub, ENNReal.coe_toNNReal (hbirth_top u)]
      apply ENNReal.le_sub_of_add_le_left (hbirth_top u)
      rw [hTS]
      simpa only [habs] using hdeath u
    exact hzero _ hage
  apply (iInf_le_of_le T (iInf_le_of_le hdead le_rfl)).trans_lt
  exact ENNReal.coe_lt_top

/-- **Corollary 3**, with the sign of `kappa` and the generation independence identities as
explicit inputs. -/
theorem finiteExtinction_of_inputs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    {c : ℝ≥0} (hc : 0 < c) (hgen : CellGenerationLaw μ ξ (1 / 2) c) (hκ : KappaNegative) :
    ∀ᵐ ω ∂μ, extinctionTime (1 / 2) c (ξ ω) < ⊤ := by
  filter_upwards [ae_tsum_generationAbsorptionSup_lt_top_of_inputs hξ hc hgen hκ,
    CellMoments.ae_cellPathRegularity μ hξ (by norm_num : (0 : ℝ) < 1 / 2) hc] with ω hsum hy
  exact finiteExtinction_of_finite_generation_sum ω hy hsum

end PlanarMapsGrowthFragmentations.Generations
