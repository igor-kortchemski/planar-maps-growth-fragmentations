/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Independence.InfinitePi
public import PlanarMapsGrowthFragmentations.Proofs.Lemma17FirstConjunct
public import PlanarMapsGrowthFragmentations.Results.LocallyLargestChain
public import PlanarMapsGrowthFragmentations.Results.PartitionFunction
public import PlanarMapsGrowthFragmentations.Weights.Kernels

/-!
# Independent driving paths from the marked root career laws
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

open Twigs PeelingD2

/-- All marked careers of a map. -/
noncomputable def mapCareers (A : PeelingAlgorithm) (T : Triangulation) :
    Ulam → ℕ → ℕ × ℕ := fun u k => ((A.cycle T u k).length, A.daughterSize T u k)

/-- A finite peel tree decoded from the map, when a positive tree fits. -/
noncomputable def fittedTree (A : PeelingAlgorithm) (T : Triangulation) : Option PeelTree :=
  open Classical in
  if h : ∃ s : PeelTree, s.Positive ∧ s.Fits A T (0, T.boundary) then some h.choose else none

private theorem fittedTree_eq_some (A : PeelingAlgorithm) (T : Triangulation) (s : PeelTree) :
    fittedTree A T = some s ↔ s.Positive ∧ s.Fits A T (0, T.boundary) := by
  classical
  by_cases h : ∃ s : PeelTree, s.Positive ∧ s.Fits A T (0, T.boundary)
  · rw [fittedTree, dite_eq_left h, Option.some.injEq]
    exact ⟨fun he => he ▸ h.choose_spec, fun hs => fits_unique h.choose_spec.2 hs.2⟩
  · rw [fittedTree, dite_eq_right h]
    exact iff_of_false (by simp) (fun hs => h ⟨s, hs⟩)

local instance : MeasurableSpace (Option PeelTree) := ⊤
local instance : MeasurableSingletonClass (Option PeelTree) := ⟨fun _ => trivial⟩

private theorem measurable_fittedTree (A : PeelingAlgorithm) (hA : A.IsLayers) :
    Measurable (fittedTree A) := by
  classical
  have hs (s : PeelTree) : MeasurableSet ((fittedTree A) ⁻¹' {some s}) := by
    by_cases h : s.Positive
    · convert fits_measurable A hA h using 1
      ext T
      simp [fittedTree_eq_some, h]
    · have he : (fittedTree A) ⁻¹' {some s} = ∅ := by
        ext T
        simp [fittedTree_eq_some, h]
      rw [he]
      exact MeasurableSet.empty
  apply measurable_to_countable'
  intro o
  cases o with
  | some s => exact hs s
  | none =>
    have he : fittedTree A ⁻¹' {none} = (⋃ s : PeelTree, fittedTree A ⁻¹' {some s})ᶜ := by
      ext T
      cases h : fittedTree A T <;> simp [h]
    rw [he]
    exact (MeasurableSet.iUnion hs).compl

/-- The map's collection of marked careers is measurable up to a Boltzmann null set. -/
theorem aemeasurable_mapCareers (A : PeelingAlgorithm) (hA : A.IsLayers) (p : ℕ) :
    AEMeasurable (mapCareers A) (boltzmann p) := by
  let f (s : Option PeelTree) : Ulam → ℕ → ℕ × ℕ :=
    (s.map PeelTree.careers).getD (fun _ _ => (0, 0))
  refine ⟨f ∘ fittedTree A, (measurable_of_countable f).comp (measurable_fittedTree A hA), ?_⟩
  filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T ht
  let := ht.1
  obtain ⟨N, hN⟩ := ends_of_finite reachableRegions hA (T := T)
  obtain ⟨s, hs, hf⟩ := exists_positive_fits hN (recorded_boundary A T)
  have he := (fittedTree_eq_some A T s).mpr ⟨hs, hf⟩
  funext u k
  simpa only [Function.comp_apply, f, he, Option.map_some, Option.getD_some, mapCareers] using
    (careers_of_fits hf u k).symm

/-- The law of one complete marked career started from perimeter `p`. -/
noncomputable def markedCareerLaw (A : PeelingAlgorithm) (p : ℕ) : Measure (ℕ → ℕ × ℕ) :=
  if p = 0 then Measure.dirac (fun _ => (0, 0))
  else (boltzmann p).map (fun T => mapCareers A T [])

theorem markedCareerLaw_isProbability (A : PeelingAlgorithm) (p : ℕ) :
    IsProbabilityMeasure (markedCareerLaw A p) := by
  by_cases hp : p = 0
  · rw [markedCareerLaw, ite_eq_left hp]
    infer_instance
  · let := boltzmannProbability p (Nat.one_le_iff_ne_zero.mpr hp)
    rw [markedCareerLaw, ite_eq_right hp]
    infer_instance

def markedPrefix (n : ℕ) (x y : ℕ → ℕ) : Set (ℕ → ℕ × ℕ) :=
  {z | (∀ i ≤ n, (z i).1 = x i) ∧ ∀ i < n, (z i).2 = y i}

private theorem measurableSet_markedPrefix (n : ℕ) (x y : ℕ → ℕ) :
    MeasurableSet (markedPrefix n x y) := by
  have he : markedPrefix n x y =
      (⋂ i, ⋂ _ : i ≤ n, {z : ℕ → ℕ × ℕ | (z i).1 = x i}) ∩
        ⋂ i, ⋂ _ : i < n, {z : ℕ → ℕ × ℕ | (z i).2 = y i} := by
    ext z
    simp only [markedPrefix, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [he]
  exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_eq_fun (measurable_pi_apply i).fst measurable_const).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (measurable_pi_apply i).snd measurable_const)

/-- Cylinder probabilities for the marked career law, including its absorbing zero row. -/
theorem markedCareerLaw_prefix (A : PeelingAlgorithm) (hA : A.IsLayers)
    (p n : ℕ) (x y : ℕ → ℕ) (hx : x 0 = p) :
    markedCareerLaw A p (markedPrefix n x y) =
      ENNReal.ofReal (∏ i ∈ Finset.range n, markedKernel (x i) (x (i + 1), y i)) := by
  classical
  by_cases hp : p = 0
  · have hx0 := hx.trans hp
    rw [markedCareerLaw, ite_eq_left hp]
    induction n with
    | zero => simp [markedPrefix, hx0]
    | succ n ih =>
      have he : markedPrefix (n + 1) x y =
          markedPrefix n x y ∩ {z | (z (n + 1)).1 = x (n + 1) ∧ (z n).2 = y n} := by
        ext z
        simp only [markedPrefix, mem_ofPred_eq, mem_inter_iff]
        constructor
        · intro h
          exact ⟨⟨fun i hi => h.1 i (by omega), fun i hi => h.2 i (by omega)⟩,
            h.1 _ le_rfl, h.2 _ (by omega)⟩
        · rintro ⟨h, hx', hy'⟩
          refine ⟨fun i hi => ?_, fun i hi => ?_⟩
          · rcases eq_or_lt_of_le hi with rfl | hi
            · exact hx'
            · exact h.1 _ (by omega)
          · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hi
            · exact hy'
            · exact h.2 _ hi
      rw [Finset.prod_range_succ, ENNReal.ofReal_mul
        (Finset.prod_nonneg fun i _ => K1Weights.markedKernel_nonneg partitionFunction _ _), ← ih]
      have hiff : (fun _ => (0, 0)) ∈ markedPrefix (n + 1) x y ↔
          (fun _ => (0, 0)) ∈ markedPrefix n x y ∧ (x (n + 1), y n) = (0, 0) := by
        rw [he]
        simp only [mem_inter_iff, mem_ofPred_eq, Prod.mk.injEq, eq_comm (a := (0 : ℕ))]
      rw [Measure.dirac_apply' _ (measurableSet_markedPrefix (n + 1) x y),
        Measure.dirac_apply' _ (measurableSet_markedPrefix n x y)]
      simp only [Set.indicator, Pi.one_apply, hiff]
      by_cases h : (fun _ => (0, 0)) ∈ markedPrefix n x y
      · have hx' : x n = 0 := (h.1 n le_rfl).symm
        by_cases hz : (x (n + 1), y n) = (0, 0) <;> simp [h, hx', markedKernel, hz]
      · simp [h]

  · have hm : AEMeasurable (fun T => mapCareers A T []) (boltzmann p) :=
      (measurable_pi_apply ([] : Ulam)).comp_aemeasurable (aemeasurable_mapCareers A hA p)
    rw [markedCareerLaw, ite_eq_right hp,
      Measure.map_apply_of_aemeasurable hm (measurableSet_markedPrefix n x y)]
    exact locallyLargestChain A (fun _ _ => IsLayers.holes_of_next_none hA)
      p (Nat.one_le_iff_ne_zero.mpr hp) n x y hx

/-- All the seed careers, independently indexed by twig and starting perimeter. -/
abbrev MarkedSeedSpace := Ulam → ℕ → ℕ → ℕ × ℕ

noncomputable def markedSeedMeasure (A : PeelingAlgorithm) : Measure MarkedSeedSpace :=
  Measure.infinitePi fun _ : Ulam => Measure.infinitePi (markedCareerLaw A)

/-- Candidate careers at different labels are independent, with the marked chain at each
starting perimeter. -/
theorem markedSeed_isDriving (A : PeelingAlgorithm) (hA : A.IsLayers) :
    IsProbabilityMeasure (markedSeedMeasure A) ∧ IsMarkedDriving id (markedSeedMeasure A) := by
  let _ (p : ℕ) : IsProbabilityMeasure (markedCareerLaw A p) :=
    markedCareerLaw_isProbability A p
  let _ : IsProbabilityMeasure (markedSeedMeasure A) := by
    unfold markedSeedMeasure
    infer_instance
  refine ⟨inferInstance, ?_⟩
  constructor
  · intro u m k
    exact (measurable_pi_apply k).comp ((measurable_pi_apply m).comp (measurable_pi_apply u))
  · exact iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  · intro u m n x y hx
    have hm : Measurable (fun z : MarkedSeedSpace => z u m) :=
      (measurable_pi_apply m).comp (measurable_pi_apply u)
    have he : (markedSeedMeasure A).map (fun z => z u m) = markedCareerLaw A m := by
      change (markedSeedMeasure A).map ((fun f : ℕ → ℕ → ℕ × ℕ => f m) ∘ fun z => z u) = _
      rw [← Measure.map_map (measurable_pi_apply _) (measurable_pi_apply _),
        markedSeedMeasure, Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
    change markedSeedMeasure A ((fun z => z u m) ⁻¹' markedPrefix n x y) = _
    rw [← Measure.map_apply hm (measurableSet_markedPrefix n x y), he]
    exact markedCareerLaw_prefix A hA m n x y hx

end Lemma17Node
end PlanarMapsGrowthFragmentations
