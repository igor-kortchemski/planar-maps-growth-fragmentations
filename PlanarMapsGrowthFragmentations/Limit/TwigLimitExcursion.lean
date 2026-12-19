/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.TwigLimitSingle
public import PlanarMapsGrowthFragmentations.Limit.TwigLimitTail

/-!
# Excursion estimates for rescaled and Poissonized careers
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

open D61

/-- The discrete excursion event is measurable. -/
theorem measurableSet_lowThenHigh (a : ℕ) (y : ℝ) :
    MeasurableSet (lowThenHigh a y) := by
  rw [show lowThenHigh a y =
    ⋃ j : ℕ, ⋃ k : ℕ, ⋃ _ : j ≤ k, {w | w j ≤ a} ∩ {w | y ≤ (w k : ℝ)} by
    ext w
    simp [lowThenHigh]
    aesop]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun k =>
    MeasurableSet.iUnion fun _ =>
      ((measurable_pi_apply j) (measurableSet_Iic)).inter
        (measurableSet_le measurable_const
          ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_pi_apply k)))

/-- The cubic excursion bound remains valid under any increasing sampling of the
perimeter trajectory. -/
theorem measure_reindexed_lowThenHigh {Ω ι : Type*} [MeasurableSpace Ω] [Preorder ι]
    {μ : Measure Ω} {L : Ω → ℕ → ℕ} (hm : AEMeasurable L μ)
    {p : ℕ} (hp : 0 < p) (hL : μ.map L = trajectory p) (I : Ω → ι → ℕ)
    (hI : ∀ᵐ ω ∂μ, Monotone (I ω)) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) :
    μ {ω | ∃ s t : ι, s ≤ t ∧ (L ω (I ω s) : ℝ) / p ≤ ε ∧
        δ ≤ (L ω (I ω t) : ℝ) / p} ≤ ENNReal.ofReal (18 * (ε / δ) ^ 3) := by
  let a := ⌊ε * (p : ℝ)⌋₊
  let y := δ * (p : ℝ)
  have hy : 0 < y := by dsimp [y]; positivity
  have hp' : 0 < (p : ℝ) := by positivity
  have ha : 0 ≤ ε * (p : ℝ) := mul_nonneg hε hp'.le
  calc
    _ ≤ μ (L ⁻¹' lowThenHigh a y) := by
      apply measure_mono_ae
      filter_upwards [hI] with ω hIω
      rintro ⟨s, t, h, hlow, hhigh⟩
      exact ⟨I ω s, I ω t, hIω h, (Nat.le_floor_iff ha).mpr ((div_le_iff₀ hp').mp hlow),
        (le_div_iff₀ hp').mp hhigh⟩
    _ = trajectory p (lowThenHigh a y) := by
      rw [← Measure.map_apply_of_aemeasurable hm (measurableSet_lowThenHigh a y), hL]
    _ ≤ ENNReal.ofReal (18 * ((a : ℝ) / y) ^ 3) := measure_lowThenHigh_cubic p a hy
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hratio : 0 ≤ (a : ℝ) / y := by positivity
      apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hratio ?_ 3) (by norm_num)
      calc
        (a : ℝ) / y ≤ (ε * p) / y := div_le_div_of_nonneg_right (Nat.floor_le ha) hy.le
        _ = ε / δ := by dsimp [y]; field_simp

/-- The age career is measurable jointly in the marked career, gaps and age. -/
theorem measurable_poissonCareer (p : ℕ) :
    Measurable (fun z : (((ℕ → ℕ × ℕ) × (ℕ → ℝ)) × ℝ≥0) =>
      poissonCareer p z.1 z.2) := by
  have he : Measurable (fun z : (ℕ → ℕ × ℕ) × ℕ => z.1 z.2) :=
    measurable_from_prod_countable_left fun k => measurable_pi_apply k
  have hi := measurable_holdingIndex.comp
    (measurable_fst.snd.prodMk
      (measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_snd) :
        Measurable fun z : (((ℕ → ℕ × ℕ) × (ℕ → ℝ)) × ℝ≥0) => (twigRate p : ℝ) * z.2))
  exact ((measurable_of_countable (fun x : ℕ × ℕ => (x.1 : ℝ) / p)).comp he).comp
    (measurable_fst.fst.prodMk hi)

/-- Positive holding times give a nondecreasing sampling index. -/
theorem holdingIndex_mono {e : ℕ → ℝ} (he : ∀ i, 0 < e i)
    (hdiv : Tendsto (twigArrival e) atTop atTop) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    holdingIndex e s ≤ holdingIndex e t := by
  obtain ⟨i, hi, -⟩ := existsUnique_twigArrivalIndex he hdiv hs
  obtain ⟨j, hj, -⟩ := existsUnique_twigArrivalIndex he hdiv (hs.trans hst)
  rw [holdingIndex_eq he hi.1 hi.2, holdingIndex_eq he hj.1 hj.2]
  by_contra! hji
  have hmono : Monotone (twigArrival e) := by
    apply monotone_nat_of_le_succ
    intro k
    simp only [twigArrival, Finset.sum_range_succ]
    exact le_add_of_nonneg_right (he k).le
  exact hj.2.not_ge ((hmono (Nat.succ_le_of_lt hji)).trans (hi.1.trans hst))

/-- The excursion probability after a small age-perimeter is bounded by the same
cubic ratio as for the discrete chain. -/
theorem poissonCareer_excursion_le (A : PeelingAlgorithm) (hA : A.IsLayers) {p : ℕ}
    (hp : 0 < p) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) :
    poissonCareerLaw A p {z | ∃ s t : ℝ≥0, s ≤ t ∧ poissonCareer p z s ≤ ε ∧
        δ ≤ poissonCareer p z t} ≤ ENNReal.ofReal (18 * (ε / δ) ^ 3) := by
  let L (z : (ℕ → ℕ × ℕ) × (ℕ → ℝ)) (k : ℕ) := (z.1 k).1
  let I (z : (ℕ → ℕ × ℕ) × (ℕ → ℝ)) (t : ℝ≥0) := holdingIndex z.2 (twigRate p * t)
  have hfst : MeasurePreserving Prod.fst (poissonCareerLaw A p) (markedCareerLaw A p) :=
    measurePreserving_fst
  have hsnd : MeasurePreserving Prod.snd (poissonCareerLaw A p) twigGapLaw := by
    let _ := markedCareerLaw_isProbability A p
    exact measurePreserving_snd
  have hm : Measurable (fun w : ℕ → ℕ × ℕ => fun k => (w k).1) :=
    Measurable.of_eval fun k => (measurable_pi_apply k).fst
  have hmap : (poissonCareerLaw A p).map L = trajectory p := by
    change (poissonCareerLaw A p).map ((fun (w : ℕ → ℕ × ℕ) k => (w k).1) ∘ Prod.fst) = _
    rw [← Measure.map_map hm measurable_fst, hfst.map_eq, markedCareerLaw_map_perimeter A hA]
  have hI : ∀ᵐ z ∂poissonCareerLaw A p, Monotone (I z) := by
    filter_upwards [hsnd.quasiMeasurePreserving.ae twigGapLaw_ae_good] with z hz
    intro s t hst
    exact holdingIndex_mono hz.1 hz.2 (by positivity)
      (mul_le_mul_of_nonneg_left hst (NNReal.coe_nonneg _))
  exact measure_reindexed_lowThenHigh (hm.comp measurable_fst).aemeasurable hp hmap I hI hε hδ

end Lemma17Node
end PlanarMapsGrowthFragmentations
