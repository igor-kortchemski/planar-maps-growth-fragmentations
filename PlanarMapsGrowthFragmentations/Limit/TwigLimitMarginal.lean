/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import PlanarMapsGrowthFragmentations.Limit.ChainLimitTrajectory
public import PlanarMapsGrowthFragmentations.Twigs.CellSystemModel

/-!
# The perimeter marginal of a marked career
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Preorder
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

open D61

private theorem markedKernel_zero_large_mark {p q d : ℕ} (h : p + 2 ≤ d) :
    markedKernel p (q, d) = 0 := by
  have hd : d ≠ 0 := by omega
  by_cases hp : p = 0
  · simp [markedKernel, hp, hd]
  · simp only [markedKernel, hp, ite_false, Prod.mk.injEq, hd, and_false, zero_add]
    apply Finset.sum_eq_zero
    intro k hk
    have hkp := Finset.mem_range.mp hk
    have hd' : d ≠ min (k + 1) (p - k) := by
      have := min_le_left (k + 1) (p - k)
      omega
    simp [hd']

private theorem sum_markedKernel (p q : ℕ) :
    (∑' d : ℕ, ENNReal.ofReal (markedKernel p (q, d))) = ENNReal.ofReal (kernel p q) := by
  rw [tsum_eq_sum (s := Finset.range (p + 2))]
  · exact (ENNReal.ofReal_sum_of_nonneg fun _ _ =>
      K1Weights.markedKernel_nonneg partitionFunction _ _).symm
  · intro d hd
    rw [markedKernel_zero_large_mark (Nat.le_of_not_gt (fun h => hd (Finset.mem_range.mpr h))),
      ENNReal.ofReal_zero]

private theorem tsum_fin_fun_prod (n : ℕ) (f : Fin n → ℕ → ℝ≥0∞) :
    (∑' z : Fin n → ℕ, ∏ i : Fin n, f i (z i)) = ∏ i : Fin n, ∑' a : ℕ, f i a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)).tsum_eq, ENNReal.tsum_prod']
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ih]

/-- Summing over the observed daughter sizes gives the chain of Proposition 9. -/
theorem markedDriver_isLargestCycleChain {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {D : Ω → Ulam → ℕ → ℕ → ℕ × ℕ} (hD : IsMarkedDriving D μ)
    (u : Ulam) (p : ℕ) :
    IsLargestCycleChain μ p (fun ω i => (D ω u p i).1) := by
  classical
  refine ⟨fun i => (hD.measurable u p i).fst, fun n x hx => ?_⟩
  let L (ω : Ω) : ℕ → ℕ := fun i => (D ω u p i).1
  let E (y : Fin n → ℕ) : Set Ω := {ω | ω ∈ prefixEvent L n x ∧
    ∀ i : Fin n, (D ω u p i).2 = y i}
  have hcover : prefixEvent L n x = ⋃ y, E y := by
    ext ω
    exact ⟨fun h => mem_iUnion.mpr ⟨fun i => (D ω u p i).2, h, fun _ => rfl⟩,
      fun h => (mem_iUnion.mp h).choose_spec.1⟩
  have hm (y : Fin n → ℕ) : MeasurableSet (E y) := by
    have he : E y = prefixEvent L n x ∩ ⋂ i : Fin n, {ω | (D ω u p i).2 = y i} := by
      ext ω
      simp only [E, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [he, prefix_eq_preimage L]
    exact ((measurable_frestrictLe n).comp (Measurable.of_eval
      (fun i => (hD.measurable u p i).fst)) (measurableSet_singleton _)).inter
        (MeasurableSet.iInter fun i =>
          measurableSet_eq_fun (hD.measurable u p i).snd measurable_const)
  have hdis : Pairwise fun y z => Disjoint (E y) (E z) := by
    intro y z hne
    exact Set.disjoint_left.mpr fun _ hy hz => hne (funext fun i => (hy.2 i).symm.trans (hz.2 i))
  have hmass (y : Fin n → ℕ) :
      μ (E y) = ∏ i : Fin n, ENNReal.ofReal (markedKernel (x i) (x (i + 1), y i)) := by
    let y' (i : ℕ) := if hi : i < n then y ⟨i, hi⟩ else 0
    have hy : E y =
        {ω | (∀ i ≤ n, (D ω u p i).1 = x i) ∧ ∀ i < n, (D ω u p i).2 = y' i} := by
      ext ω
      simp only [E, prefixEvent, L, mem_ofPred_eq, and_congr_right_iff]
      intro _
      exact ⟨fun h i hi => by simpa [y', hi] using h ⟨i, hi⟩,
        fun h i => by simpa [y', i.isLt] using h i i.isLt⟩
    rw [hy, hD.chain u p n x y' hx, ENNReal.ofReal_prod_of_nonneg
      (fun _ _ => K1Weights.markedKernel_nonneg partitionFunction _ _),
      ← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun i _ => by simp [y', i.isLt]
  change μ (prefixEvent L n x) = _
  rw [hcover, measure_iUnion hdis hm]
  simp only [hmass]
  rw [tsum_fin_fun_prod n
    (fun (i : Fin n) (d : ℕ) => ENNReal.ofReal (markedKernel (x i) (x (i + 1), d)))]
  simp only [sum_markedKernel]
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => K1Weights.kernel_nonneg partitionFunction _ _)]
  exact Fin.prod_univ_eq_prod_range
    (fun i : ℕ => ENNReal.ofReal (kernel (x i) (x (i + 1)))) n

/-- The perimeter projection of a marked trajectory has the unmarked canonical law. -/
theorem markedCareerLaw_map_perimeter (A : PeelingAlgorithm) (hA : A.IsLayers) (p : ℕ) :
    (markedCareerLaw A p).map (fun w k => (w k).1) = trajectory p := by
  let _ := (markedSeed_isDriving A hA).1
  let w (z : MarkedSeedSpace) := z [] p
  have hw : Measurable w := (measurable_pi_apply p).comp (measurable_pi_apply ([] : Ulam))
  have hmap : (markedSeedMeasure A).map w = markedCareerLaw A p := by
    let _ (m : ℕ) : IsProbabilityMeasure (markedCareerLaw A m) :=
      markedCareerLaw_isProbability A m
    change (markedSeedMeasure A).map ((fun f : ℕ → ℕ → ℕ × ℕ => f p) ∘ fun z => z []) = _
    rw [← Measure.map_map (measurable_pi_apply _) (measurable_pi_apply _),
      markedSeedMeasure, Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  rw [← hmap, Measure.map_map (Measurable.of_eval fun k => (measurable_pi_apply k).fst) hw]
  exact map_eq_trajectory (markedDriver_isLargestCycleChain (markedSeed_isDriving A hA).2 [] p)

end Lemma17Node
end PlanarMapsGrowthFragmentations
