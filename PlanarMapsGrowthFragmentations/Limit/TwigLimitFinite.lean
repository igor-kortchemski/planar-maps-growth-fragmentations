/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.TwigLimitSelected
public import PlanarMapsGrowthFragmentations.Limit.TwigLimitLateTail

/-!
# Path convergence along subsequences through finite genealogies
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

open LampertiPath

/-- The coupled career at a fixed age is measurable in the rows. -/
theorem measurable_coupledPoissonCell {Ω : Type*} [MeasurableSpace Ω]
    {W : Ω → Ulam → ℕ → HoldingCareer} (hm : ∀ u, Measurable fun ω => W ω u)
    (p : ℕ) (u : Ulam) (t : ℝ≥0) :
    Measurable (fun ω => coupledPoissonCell (rowMarks (W ω)) (rowGaps (W ω)) p u t) := by
  simp only [coupledPoissonCell_eq_row]
  have hev : Measurable (fun z : (ℕ → HoldingCareer) × ℕ => z.1 z.2) :=
    measurable_from_prod_countable_left fun k => measurable_pi_apply k
  have hb := (measurable_discreteBirth_row p u).comp (Measurable.of_eval hm)
  exact (measurable_poissonCareer p).comp ((hev.comp ((hm u).prodMk hb)).prodMk measurable_const)

/-- Every cofinal sequence of outer perimeters has a further subsequence on which all
cells of a prescribed finite family converge locally almost surely. The cubic bound
is applied after selecting each starting perimeter from the mother's marked career. -/
theorem finite_coupledPoissonCell_subseq (hmatch : MarkedRankMatching)
    (A : PeelingAlgorithm) (hA : A.IsLayers) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → Ulam → ℕ → HoldingCareer}
    (hm : ∀ u, Measurable fun ω => W ω u) (hi : iIndepFun (fun u ω => W ω u) μ)
    (hW : ∀ u m, MeasurePreserving (fun ω => W ω u m) μ (poissonCareerLaw A m))
    {ξ : Ω → Ulam → ℝ≥0 → ℝ}
    (hreg : ∀ᵐ ω ∂μ, ∀ u, CellPathRegularity (cell (3 / 2) (2 * tTri) (ξ ω) u))
    (hcad : ∀ᵐ ω ∂μ, ∀ u, IsCadlag (fun t => cellXTilde (ξ ω u) (2 * tTri * t)))
    (hunit : ∀ᵐ ω ∂μ, ∀ u, J1Tendsto (fun m => poissonCareer m (W ω u m))
      (fun t => cellXTilde (ξ ω u) (2 * tTri * t)))
    (F : Finset Ulam) (p : ℕ → ℕ) (hp : ∀ n, 0 < p n) (hptop : Tendsto p atTop atTop) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ ω ∂μ, ∀ u ∈ F,
      J1Tendsto (fun n => coupledPoissonCell (rowMarks (W ω)) (rowGaps (W ω)) (p (r n)) u)
        (cell (3 / 2) (2 * tTri) (ξ ω) u) := by
  classical
  let Y (u : Ulam) (p : ℕ) (ω : Ω) :=
    coupledPoissonCell (rowMarks (W ω)) (rowGaps (W ω)) p u
  let V (u : Ulam) (ω : Ω) := cell (3 / 2) (2 * tTri) (ξ ω) u
  have hlegal (u : Ulam) : ∀ᵐ ω ∂μ, ∀ m k,
      LegalMark ((W ω u m).1 k).1 ((W ω u m).1 (k + 1)).1 ((W ω u m).1 k).2 := by
    apply ae_all_iff.mpr
    intro m
    have hf : MeasurePreserving Prod.fst (poissonCareerLaw A m) (markedCareerLaw A m) :=
      measurePreserving_fst
    exact (hf.comp (hW u m)).quasiMeasurePreserving.ae (markedCareerLaw_ae_legal A hA m)
  have hgap (u : Ulam) : ∀ᵐ ω ∂μ, ∀ m, (∀ k, 0 < (W ω u m).2 k) ∧
      Tendsto (twigArrival (W ω u m).2) atTop atTop := by
    apply ae_all_iff.mpr
    intro m
    let _ := markedCareerLaw_isProbability A m
    have hs : MeasurePreserving Prod.snd (poissonCareerLaw A m) twigGapLaw :=
      measurePreserving_snd
    exact (hs.comp (hW u m)).quasiMeasurePreserving.ae twigGapLaw_ae_good
  have htail (u : Ulam) (q : ℕ → ℕ) (hq : ∀ n, 0 < q n)
      (hl : ∀ᵐ ω ∂μ, J1Tendsto (fun n => Y u (q n) ω) (V u ω)) :
      ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ ω ∂μ, ∀ a : ℝ, 0 < a → ∃ T : ℝ≥0,
        ∀ᶠ n in atTop, ∀ t ≥ T, |Y u (q (s n)) ω t| ≤ a := by
    refine exists_subseq_uniform_late_tail_of_cubic (V := V u)
      (fun n k => measurable_coupledPoissonCell hm (q n) u k) ?_ ?_ ?_
    · exact ae_of_all _ fun ω n t => by
        dsimp only [Y, coupledPoissonCell, poissonCareer, holdingPath]
        positivity
    · filter_upwards [hl, hreg] with ω hl hr
      obtain ⟨T, _, _, h0, _⟩ := (hr u).2.2.2.1
      exact ⟨hl, T, h0⟩
    · exact fun n _ _ hε hδ => coupledPoissonCell_excursion_le A hA hm hi hW (hq n) u hε hδ
  have hone (u : Ulam) (q : ℕ → ℕ) (hq : ∀ n, 0 < q n) (hqt : Tendsto q atTop atTop) :
      ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ ω ∂μ,
        J1Tendsto (fun n => Y u (q (r n)) ω) (V u ω) := by
    induction u with
    | nil =>
      refine ⟨id, strictMono_id, ?_⟩
      filter_upwards [hunit] with ω hu
      exact j1Tendsto_reindex (hu []) hqt
    | cons j u ihu =>
      obtain ⟨r, hr, hl⟩ := ihu
      obtain ⟨s, hs, hlate⟩ := htail u (q ∘ r) (fun n => hq (r n)) hl
      refine ⟨r ∘ s, hr.comp hs, ?_⟩
      filter_upwards [hl, hlate, hlegal u, hgap u, hcad, hreg, hunit] with ω hl ht hL hG hc hR hU
      exact (coupledPoissonCell_child_j1 hmatch (rowMarks (W ω)) (rowGaps (W ω))
        (q ∘ r ∘ s) (fun n => hq (r (s n))) (hqt.comp ((hr.comp hs).tendsto_atTop))
        u j hL (fun m => (hG m).1) (fun m => (hG m).2) (hR u) (hc (j :: u))
        (hU (j :: u)) (hl.subseq hs) ht).2
  have hfin (F : Finset Ulam) (q : ℕ → ℕ) (hq : ∀ n, 0 < q n) (hqt : Tendsto q atTop atTop) :
      ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ ω ∂μ, ∀ u ∈ F,
        J1Tendsto (fun n => Y u (q (r n)) ω) (V u ω) := by
    induction F using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, ae_of_all _ fun _ _ h => (Finset.notMem_empty _ h).elim⟩
    | insert u F _ ih =>
      obtain ⟨r, hr, hF⟩ := ih
      obtain ⟨s, hs, hu⟩ := hone u (q ∘ r) (fun n => hq (r n)) (hqt.comp hr.tendsto_atTop)
      refine ⟨r ∘ s, hr.comp hs, ?_⟩
      filter_upwards [hF, hu] with ω hf hu v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hu
      · exact (hf v hv).subseq hs
  exact hfin F p hp hptop

end Lemma17Node
end PlanarMapsGrowthFragmentations
