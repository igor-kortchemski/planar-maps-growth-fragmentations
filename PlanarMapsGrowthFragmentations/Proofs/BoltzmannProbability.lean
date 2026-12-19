/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import PlanarMapsGrowthFragmentations.Proofs.PartitionFunction

/-!
# Measurable isomorphism classes and the Boltzmann law
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
open Counting Triangulation
namespace BoltzmannProbability

/-- An isomorphism class represented as an event on triangulations. -/
def isoClass (T : Triangulation) : Set Triangulation := {U | T.Iso U}

private theorem mk_eq_iff {T U : Triangulation} :
    (Quotient.mk isoSetoid T = Quotient.mk isoSetoid U) ↔ T.Iso U :=
  Quotient.eq

/-- Membership in a measurable event is invariant under rooted isomorphism. -/
theorem mem_iff_of_measurableSet {s : Set Triangulation} (hs : MeasurableSet s)
    {T U : Triangulation} (h : T.Iso U) : T ∈ s ↔ U ∈ s := by
  obtain ⟨e⟩ := iso_mapIso h
  change MeasurableSpace.GenerateMeasurable _ s at hs
  induction hs with
  | basic s hs =>
    obtain ⟨r, V, rfl⟩ := hs
    exact e.agreeUpTo_right V.toRootedMap r
  | empty => rfl
  | compl s hs ih => exact not_congr ih
  | iUnion f hf ih => simpa only [mem_iUnion] using exists_congr ih

/-- For a finite triangulation its entire rooted isomorphism class is a cylinder event. -/
theorem measurableSet_isoClass (T : Triangulation) (hT : Finite T.Dart) :
    MeasurableSet (isoClass T) := by
  obtain ⟨r, hr⟩ := Counting.exists_full_radius T.toRootedMap
  have heq : isoClass T =
      {U | RootedMap.AgreeUpTo r T.toRootedMap U.toRootedMap} := by
    ext U
    constructor
    · intro h
      obtain ⟨e⟩ := iso_mapIso h
      exact (e.agreeUpTo_right T.toRootedMap r).1 (Counting.agreeUpTo_self T.toRootedMap r)
    · intro h
      obtain ⟨e⟩ := Counting.mapIso_of_agreeUpTo hr h
      exact ⟨e.darts, e.root, fun d => ⟨e.edge d, e.vertex d⟩⟩
  rw [heq]
  exact MeasurableSpace.measurableSet_generateFrom ⟨r, T, rfl⟩

/-- The finite counting measure assigns one unit of mass to each census class. -/
theorem countingLaw_univ (n p : ℕ) :
    countingLaw n p univ = ((triangulations n p).ncard : ℝ≥0∞) := by
  classical
  let := (Enumeration.finite_triangulations n p).fintype
  rw [countingLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp [tsum_fintype, Set.ncard]

/-- A census class has counting mass one if it belongs to that census, and zero otherwise. -/
theorem countingLaw_isoClass (n p : ℕ) (T : Triangulation) (hT : Finite T.Dart) :
    countingLaw n p (isoClass T) =
      if T.perimeter = p ∧ T.innerVertices = n then 1 else 0 := by
  classical
  rw [countingLaw, Measure.sum_apply _ (measurableSet_isoClass T hT)]
  have he (q : triangulations n p) :
      Quotient.out q.val ∈ isoClass T ↔ q.val = Quotient.mk isoSetoid T := by
    change T.Iso (Quotient.out q.val) ↔ _
    rw [← mk_eq_iff, Quotient.out_eq, eq_comm]
  simp only [Measure.dirac_apply' _ (measurableSet_isoClass T hT), indicator_apply,
    Pi.one_apply, he]
  split_ifs with h
  · let t : triangulations n p := ⟨Quotient.mk _ T,
      (mk_mem_triangulations_iff T n p).2 ⟨hT, h⟩⟩
    have ht (q : triangulations n p) : q.val = Quotient.mk isoSetoid T ↔ q = t :=
      ⟨fun hq => Subtype.ext hq, fun hq => congrArg Subtype.val hq⟩
    simp [ht, eq_comm (b := t)]
  · have hn (q : triangulations n p) : q.val ≠ Quotient.mk isoSetoid T := by
      intro hq
      have hm := (mk_mem_triangulations_iff T n p).mp (by rw [← hq]; exact q.property)
      exact h hm.2
    simp [hn]

/-- The Boltzmann atom at a finite triangulation has its prescribed weight. -/
theorem boltzmann_isoClass (p : ℕ) (T : Triangulation) (hT : Finite T.Dart) :
    boltzmann p (isoClass T) =
      if T.perimeter = p then ENNReal.ofReal (criticalWeight ^ T.innerVertices / Z p) else 0 := by
  classical
  simp only [boltzmann, Measure.sum_apply _ (measurableSet_isoClass T hT), Measure.smul_apply,
    smul_eq_mul, countingLaw_isoClass _ _ _ hT]
  by_cases hp : T.perimeter = p
  · simp [hp, mul_ite]
  · simp [hp]

/-- The finite triangulations of a fixed perimeter form a measurable event. -/
theorem measurableSet_finite_perimeter (p : ℕ) :
    MeasurableSet {T : Triangulation | Finite T.Dart ∧ T.perimeter = p} := by
  have heq : {T : Triangulation | Finite T.Dart ∧ T.perimeter = p} =
      ⋃ n : ℕ, ⋃ q : triangulations n p, isoClass (Quotient.out q.val) := by
    ext T
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨hT, hp⟩
      let q : triangulations T.innerVertices p := ⟨Quotient.mk _ T,
        (mk_mem_triangulations_iff T _ _).mpr ⟨hT, hp, rfl⟩⟩
      exact ⟨T.innerVertices, q, Quotient.exact (Quotient.out_eq q.val)⟩
    · rintro ⟨n, q, h⟩
      obtain ⟨e⟩ := iso_mapIso h
      have := (out_spec q).1
      exact ⟨Finite.of_equiv _ e.darts, e.perimeter.symm.trans (out_spec q).2.1⟩
  rw [heq]
  apply MeasurableSet.iUnion
  intro n
  let := (Enumeration.finite_triangulations n p).to_subtype
  exact MeasurableSet.iUnion fun q => measurableSet_isoClass _ (out_spec q).1

/-- The Boltzmann law is carried by finite triangulations of its specified perimeter. -/
theorem ae_finite_perimeter (p : ℕ) :
    ∀ᵐ T ∂boltzmann p, Finite T.Dart ∧ T.perimeter = p := by
  rw [boltzmann, Measure.ae_sum_iff]
  intro n
  refine Measure.ae_smul_measure ?_ _
  let := (Enumeration.finite_triangulations n p).to_subtype
  rw [countingLaw, Measure.ae_sum_iff]
  intro q
  exact ((ae_dirac_iff (measurableSet_isoClass _ (out_spec q).1)).2
    (isoSetoid.iseqv.refl _)).mono fun T h => by
      obtain ⟨e⟩ := iso_mapIso h
      have := (out_spec q).1
      exact ⟨Finite.of_equiv _ e.darts, e.perimeter.symm.trans (out_spec q).2.1⟩

private theorem ae_eq_of_invariant {β : Type*} {f : Triangulation → β}
    (hf : ∀ T U, T.Iso U → f T = f U) (T : Triangulation) (hT : Finite T.Dart) :
    f =ᵐ[Measure.dirac T] fun _ => f T :=
  ((ae_dirac_iff (measurableSet_isoClass T hT)).2 (isoSetoid.iseqv.refl _)).mono
    fun U h => (hf T U h).symm

/-- Nonnegative invariant observables have integrals given by weighted sums over classes. -/
theorem lintegral_boltzmann (p : ℕ) {f : Triangulation → ℝ≥0∞}
    (hf : ∀ T U, T.Iso U → f T = f U) :
    ∫⁻ T, f T ∂boltzmann p =
      ∑' n, ENNReal.ofReal (criticalWeight ^ n / Z p) *
        ∑' q : triangulations n p, f (Quotient.out q.val) := by
  simp only [boltzmann, lintegral_sum_measure, lintegral_smul_measure, countingLaw, smul_eq_mul]
  congr 1
  funext n
  congr 1
  apply tsum_congr
  intro q
  rw [lintegral_congr_ae (ae_eq_of_invariant hf _ (out_spec q).1)]
  simp

/-- Integrable invariant real observables have integrals given by weighted sums over classes. -/
theorem integral_boltzmann (p : ℕ) {f : Triangulation → ℝ}
    (hf : ∀ T U, T.Iso U → f T = f U) (hi : Integrable f (boltzmann p)) :
    ∫ T, f T ∂boltzmann p =
      ∑' n, (ENNReal.ofReal (criticalWeight ^ n / Z p)).toReal *
        ∑' q : triangulations n p, f (Quotient.out q.val) := by
  rw [boltzmann] at hi ⊢
  rw [integral_sum_measure hi]
  congr 1
  funext n
  rw [integral_smul_measure, smul_eq_mul]
  by_cases hw : ENNReal.ofReal (criticalWeight ^ n / Z p) = 0
  · simp [hw]
  · congr 1
    have hn := hi.mono_measure (Measure.le_sum _ n)
    rw [integrable_smul_measure hw ENNReal.ofReal_ne_top] at hn
    rw [countingLaw] at hn ⊢
    rw [integral_sum_measure hn]
    apply tsum_congr
    intro q
    rw [integral_congr_ae (ae_eq_of_invariant hf _ (out_spec q).1)]
    simp

/-- The closed partition function is strictly positive on positive perimeters. -/
theorem Z_pos (hZ : PartitionFunction) {p : ℕ} (hp : 1 ≤ p) : 0 < Z p := by
  by_cases h : p = 1
  · subst p
    rw [hZ.2.1]
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have hnon := Real.sqrt_nonneg 3
    nlinarith
  · rw [hZ.2.2 p (by omega)]
    exact div_pos (mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)))
      (by positivity)

/-- Normalization follows from summability and positivity of the partition function. -/
theorem of_partitionFunction (hZ : PartitionFunction) : BoltzmannProbability := by
  intro p hp
  have hz := Z_pos hZ hp
  have hw (n : ℕ) : 0 ≤ criticalWeight ^ n := by unfold criticalWeight; positivity
  constructor
  rw [boltzmann, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul, countingLaw_univ]
  calc
    _ = ∑' n, ENNReal.ofReal ((criticalWeight ^ n * (triangulations n p).ncard) / Z p) := by
      congr 1
      funext n
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (div_nonneg (hw n) hz.le)]
      congr 1
      ring
    _ = ENNReal.ofReal (Z p / Z p) := by
      have hnonneg (n : ℕ) : 0 ≤ criticalWeight ^ n * ((triangulations n p).ncard : ℝ) :=
        mul_nonneg (hw n) (Nat.cast_nonneg _)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => div_nonneg (hnonneg n) hz.le)
        ((hZ.1 p hp).div_const _), tsum_div_const]
      rfl
    _ = 1 := by rw [div_self hz.ne', ENNReal.ofReal_one]

end BoltzmannProbability
end PlanarMapsGrowthFragmentations
