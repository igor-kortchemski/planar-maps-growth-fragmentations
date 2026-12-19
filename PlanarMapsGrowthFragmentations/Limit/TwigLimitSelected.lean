/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.TwigLimitExcursion
public import PlanarMapsGrowthFragmentations.Limit.TwigLimitGenealogy
public import PlanarMapsGrowthFragmentations.Twigs.CellSystemIndependence

/-!
# Excursion estimates at random birth perimeters
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

open D61

/-- A marked career together with its independent holding times. -/
abbrev HoldingCareer := (ℕ → ℕ × ℕ) × (ℕ → ℝ)

private theorem measurable_perimeter : Measurable (fun z : HoldingCareer => fun k => (z.1 k).1) :=
  Measurable.of_eval fun k => ((measurable_pi_apply k).comp measurable_fst).fst

/-- At every starting perimeter the discrete excursion bound uses the outer normalization. -/
theorem poissonCareer_discrete_excursion_le (A : PeelingAlgorithm) (hA : A.IsLayers)
    (m p : ℕ) (hp : 0 < p) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) :
    poissonCareerLaw A m {z | (fun k => (z.1 k).1) ∈ lowThenHigh ⌊ε * (p : ℝ)⌋₊ (δ * p)}
      ≤ ENNReal.ofReal (18 * (ε / δ) ^ 3) := by
  let L (z : HoldingCareer) := fun k => (z.1 k).1
  let a := ⌊ε * (p : ℝ)⌋₊
  let y := δ * (p : ℝ)
  have hy : 0 < y := by dsimp [y]; positivity
  have hfst : MeasurePreserving Prod.fst (poissonCareerLaw A m) (markedCareerLaw A m) :=
    measurePreserving_fst
  have hmap : (poissonCareerLaw A m).map L = trajectory m := by
    change (poissonCareerLaw A m).map ((fun (w : ℕ → ℕ × ℕ) k => (w k).1) ∘ Prod.fst) = _
    have hm : Measurable (fun (w : ℕ → ℕ × ℕ) k => (w k).1) :=
      Measurable.of_eval fun k => (measurable_pi_apply k).fst
    rw [← Measure.map_map hm measurable_fst, hfst.map_eq, markedCareerLaw_map_perimeter A hA]
  change poissonCareerLaw A m (L ⁻¹' lowThenHigh a y) ≤ _
  rw [← Measure.map_apply measurable_perimeter (measurableSet_lowThenHigh a y), hmap]
  apply (measure_lowThenHigh_cubic m a hy).trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ (a : ℝ) / y) ?_ 3)
    (by norm_num)
  calc
    (a : ℝ) / y ≤ (ε * p) / y :=
      div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) hy.le
    _ = ε / δ := by dsimp [y]; field_simp

/-- Conditioning on the selected starting perimeter preserves the cubic excursion bound,
uniformly in the outer perimeter and the distribution of the birth perimeter. -/
theorem measure_selected_poisson_excursion_le (A : PeelingAlgorithm) (hA : A.IsLayers)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : Ω → ℕ} (hm : Measurable M) {W : Ω → ℕ → HoldingCareer}
    (hW : ∀ m, MeasurePreserving (fun ω => W ω m) μ (poissonCareerLaw A m))
    (hind : IndepFun M W μ) {p : ℕ} (hp : 0 < p) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) :
    μ {ω | ∃ s t : ℝ≥0, s ≤ t ∧ poissonCareer p (W ω (M ω)) s ≤ ε ∧
        δ ≤ poissonCareer p (W ω (M ω)) t} ≤ ENNReal.ofReal (18 * (ε / δ) ^ 3) := by
  let a := ⌊ε * (p : ℝ)⌋₊
  let y := δ * (p : ℝ)
  let B : Set HoldingCareer := {z | (fun k => (z.1 k).1) ∈ lowThenHigh a y}
  let P (m : ℕ) := M ⁻¹' {m}
  let C (m : ℕ) := (fun ω => W ω m) ⁻¹' B
  have hB : MeasurableSet B := measurable_perimeter (measurableSet_lowThenHigh a y)
  have hg (m : ℕ) : ∀ᵐ ω ∂μ, (∀ k, 0 < (W ω m).2 k) ∧
      Tendsto (twigArrival (W ω m).2) atTop atTop := by
    let _ := markedCareerLaw_isProbability A m
    have hs : MeasurePreserving Prod.snd (poissonCareerLaw A m) twigGapLaw :=
      measurePreserving_snd
    exact (hs.comp (hW m)).quasiMeasurePreserving.ae twigGapLaw_ae_good
  have hpR : 0 < (p : ℝ) := by positivity
  calc
    _ ≤ μ (⋃ m : ℕ, P m ∩ C m) := by
      apply measure_mono_ae
      filter_upwards [ae_all_iff.2 hg] with ω hω
      rintro ⟨s, t, hst, hs, ht⟩
      let z := W ω (M ω)
      let I (r : ℝ≥0) := holdingIndex z.2 (twigRate p * r)
      have hi : I s ≤ I t := holdingIndex_mono (hω _).1 (hω _).2 (by positivity)
        (mul_le_mul_of_nonneg_left hst (NNReal.coe_nonneg _))
      refine mem_iUnion.mpr ⟨M ω, rfl, I s, I t, hi, ?_, ?_⟩
      · exact (Nat.le_floor_iff (mul_nonneg hε hpR.le)).mpr ((div_le_iff₀ hpR).mp hs)
      · exact (le_div_iff₀ hpR).mp ht
    _ ≤ ∑' m : ℕ, μ (P m ∩ C m) := measure_iUnion_le _
    _ ≤ ∑' m : ℕ, μ (P m) * ENNReal.ofReal (18 * (ε / δ) ^ 3) := by
      apply ENNReal.tsum_le_tsum
      intro m
      have hi := hind.comp measurable_id (measurable_pi_apply m)
      have he := hi.measure_inter_preimage_eq_mul {m} B (measurableSet_singleton _) hB
      change μ (P m ∩ C m) = μ (P m) * μ (C m) at he
      rw [he, (hW m).measure_preimage hB.nullMeasurableSet]
      exact mul_le_mul_right (poissonCareer_discrete_excursion_le A hA m p hp hε hδ) _
    _ = _ := by
      have hP (m : ℕ) : MeasurableSet (P m) := hm (measurableSet_singleton _)
      have hd : Pairwise (fun i j => Disjoint (P i) (P j)) := by
        intro i j hij
        exact Set.disjoint_left.mpr fun _ hi hj => hij (hi.symm.trans hj)
      have hu : (⋃ m : ℕ, P m) = univ :=
        eq_univ_of_forall fun ω => mem_iUnion.mpr ⟨M ω, rfl⟩
      rw [ENNReal.tsum_mul_right, ← measure_iUnion hd hP, hu, measure_univ, one_mul]

/-- The marked trajectories of the coupled rows. -/
def rowMarks (W : Ulam → ℕ → HoldingCareer) : MarkedSeedSpace :=
  fun u m => (W u m).1

/-- The holding times of the coupled rows. -/
def rowGaps (W : Ulam → ℕ → HoldingCareer) : Ulam → ℕ → ℕ → ℝ :=
  fun u m => (W u m).2

/-- The selected career uses its mother's marks to select its own row entry. -/
theorem coupledPoissonCell_eq_row (W : Ulam → ℕ → HoldingCareer) (p : ℕ) (u : Ulam) :
    coupledPoissonCell (rowMarks W) (rowGaps W) p u =
      poissonCareer p (W u (discreteBirth p (rowMarks W) u)) := by
  funext t
  unfold coupledPoissonCell
  rw [markedCell_eq_discreteBirth]
  rfl

/-- The selected starting perimeter is measurable in the rows. -/
theorem measurable_discreteBirth_row (p : ℕ) (u : Ulam) :
    Measurable (fun W : Ulam → ℕ → HoldingCareer => discreteBirth p (rowMarks W) u) := by
  cases u with
  | nil => exact measurable_const
  | cons j u =>
    exact (measurable_rankedDaughter j).comp ((measurable_markedCell p u).comp
      (Measurable.of_eval fun v => Measurable.of_eval fun m =>
        ((measurable_pi_apply m).comp (measurable_pi_apply v)).fst))

/-- The selected birth perimeter is independent of the child's row, even when that
row couples all starting perimeters. -/
theorem indepFun_discreteBirth_row {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {W : Ω → Ulam → ℕ → HoldingCareer} (hm : ∀ u, Measurable fun ω => W ω u)
    (hi : iIndepFun (fun u ω => W ω u) μ) (p : ℕ) (u : Ulam) :
    IndepFun (fun ω => discreteBirth p (rowMarks (W ω)) u) (fun ω => W ω u) μ := by
  classical
  cases u with
  | nil => exact indepFun_const_left _ _
  | cons j u =>
    let S : Set Ulam := {v | v <:+ u}
    let T : Set Ulam := {j :: u}
    have hd : Disjoint S T := by
      refine Set.disjoint_left.mpr fun v hv ht => ?_
      have he : v = j :: u := ht
      subst v
      have hh := List.IsSuffix.length_le hv
      simp at hh
    let extRow (x : S → ℕ → HoldingCareer) (v : Ulam) : ℕ → HoldingCareer :=
      if hv : v ∈ S then x ⟨v, hv⟩ else fun _ => (fun _ => (0, 0), fun _ => 0)
    have hExt : Measurable extRow := by
      apply Measurable.of_eval
      intro v
      by_cases hv : v ∈ S
      · simpa [extRow, hv] using (measurable_pi_apply (⟨v, hv⟩ : S) :
          Measurable (fun x : S → ℕ → HoldingCareer => x ⟨v, hv⟩))
      · simp [extRow, hv]
    have h := (hi.indepFun_set S T hd hm).comp
      ((measurable_discreteBirth_row p (j :: u)).comp hExt)
      (measurable_pi_apply (⟨j :: u, rfl⟩ : T))
    have he : (fun ω => discreteBirth p (rowMarks (extRow fun v : S => W ω v)) (j :: u)) =
        fun ω => discreteBirth p (rowMarks (W ω)) (j :: u) := by
      funext ω
      simp only [discreteBirth]
      congr 1
      apply markedCell_eq_of_suffix
      intro v hv
      have heq : extRow (fun a : S => W ω a) v = W ω v := dite_eq_left (show v ∈ S from hv)
      exact congrArg (fun z : ℕ → HoldingCareer => fun m => (z m).1) heq
    change IndepFun
      (fun ω => discreteBirth p (rowMarks (extRow fun v : S => W ω v)) (j :: u))
      (fun ω => W ω (j :: u)) μ at h
    rwa [he] at h

/-- The conditional excursion estimate applies to every labelled cell in the coupled rows. -/
theorem coupledPoissonCell_excursion_le (A : PeelingAlgorithm) (hA : A.IsLayers)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → Ulam → ℕ → HoldingCareer} (hm : ∀ u, Measurable fun ω => W ω u)
    (hi : iIndepFun (fun u ω => W ω u) μ)
    (hW : ∀ u m, MeasurePreserving (fun ω => W ω u m) μ (poissonCareerLaw A m))
    {p : ℕ} (hp : 0 < p) (u : Ulam) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) :
    μ {ω | ∃ s t : ℝ≥0, s ≤ t ∧
        coupledPoissonCell (rowMarks (W ω)) (rowGaps (W ω)) p u s ≤ ε ∧
        δ ≤ coupledPoissonCell (rowMarks (W ω)) (rowGaps (W ω)) p u t} ≤
      ENNReal.ofReal (18 * (ε / δ) ^ 3) := by
  simp only [coupledPoissonCell_eq_row]
  exact measure_selected_poisson_excursion_le A hA
    ((measurable_discreteBirth_row p u).comp (Measurable.of_eval hm))
    (hW u) (indepFun_discreteBirth_row hm hi p u) hp hε hδ

end Lemma17Node
end PlanarMapsGrowthFragmentations
