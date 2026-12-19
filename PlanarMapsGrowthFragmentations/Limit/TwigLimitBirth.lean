/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.TwigLimitGenealogy
public import PlanarMapsGrowthFragmentations.Limit.TwigLimitLateTail

/-!
# Ranked births in a coupled sequence of Poissonized careers
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

/-- The cubic excursion bound and ranked matching together identify all daughter
sizes and ages along a further subsequence of coupled single-twig careers. -/
theorem poissonCareer_ranked_birth_subseq (hmatch : MarkedRankMatching)
    (A : PeelingAlgorithm) (hA : A.IsLayers) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {p : ℕ → ℕ} (hp : ∀ n, 0 < p n)
    (hptop : Tendsto p atTop atTop)
    {W : ℕ → Ω → (ℕ → ℕ × ℕ) × (ℕ → ℝ)} {V : Ω → ℝ≥0 → ℝ}
    (hW : ∀ n, MeasurePreserving (W n) μ (poissonCareerLaw A (p n)))
    (hJ : ∀ᵐ ω ∂μ, J1Tendsto (fun n => poissonCareer (p n) (W n ω)) (V ω) ∧
      LampertiPath.CellPathRegularity (V ω)) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ ω ∂μ, ∀ j : ℕ,
      ∃ k : ℕ → ℕ, (∀ᶠ n in atTop, IsRankedMark (W (r n) ω).1 j (k n)) ∧
        Tendsto (fun n => (rankedDaughter (W (r n) ω).1 j : ℝ) / p (r n))
          atTop (𝓝 (jumpSize (V ω) j)) ∧
        Tendsto (fun n => scaledArrival (W (r n) ω).2 (twigRate (p (r n))) (k n + 1))
          atTop (𝓝 (jumpTime (V ω) j).toNNReal) := by
  have hAbs : ∀ᵐ ω ∂μ, J1Tendsto (fun n => poissonCareer (p n) (W n ω)) (V ω) ∧
      ∃ T : ℝ≥0, ∀ t ≥ T, V ω t = 0 := by
    filter_upwards [hJ] with ω ⟨hl, hreg⟩
    obtain ⟨T, _, _, ha, _⟩ := hreg.2.2.2.1
    exact ⟨hl, T, ha⟩
  obtain ⟨r, hr, hlate⟩ := poissonCareer_exists_subseq_uniform_late_tail A hA hp hW hAbs
  have hlegal (n : ℕ) : ∀ᵐ ω ∂μ, ∀ k,
      LegalMark ((W n ω).1 k).1 ((W n ω).1 (k + 1)).1 ((W n ω).1 k).2 := by
    have hf : MeasurePreserving Prod.fst (poissonCareerLaw A (p n)) (markedCareerLaw A (p n)) :=
      measurePreserving_fst
    exact (hf.comp (hW n)).quasiMeasurePreserving.ae (markedCareerLaw_ae_legal A hA (p n))
  have hgap (n : ℕ) : ∀ᵐ ω ∂μ, (∀ k, 0 < (W n ω).2 k) ∧
      Tendsto (twigArrival (W n ω).2) atTop atTop := by
    let _ := markedCareerLaw_isProbability A (p n)
    have hs : MeasurePreserving Prod.snd (poissonCareerLaw A (p n)) twigGapLaw :=
      measurePreserving_snd
    exact (hs.comp (hW n)).quasiMeasurePreserving.ae twigGapLaw_ae_good
  refine ⟨r, hr, ?_⟩
  filter_upwards [hJ, hlate, ae_all_iff.2 hlegal, ae_all_iff.2 hgap] with ω hh ht hl hg
  intro j
  exact ranked_birth_size_and_age_of_poissonCareer hmatch
    (fun n => hp (r n)) (hptop.comp hr.tendsto_atTop)
    (fun n => hl (r n)) (fun n => (hg (r n)).1) (fun n => (hg (r n)).2) hh.2
    (fun n => isCadlag_poissonCareer_of_good _ (hg (r n)).1 (hg (r n)).2)
    (hh.1.subseq hr) ht j

end Lemma17Node
end PlanarMapsGrowthFragmentations
