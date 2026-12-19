/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.MartingaleAdapted
public import PlanarMapsGrowthFragmentations.Proofs.Proposition3FiniteConditional

/-!
# Integrals over the exploration filtration
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace MartingaleNode

open PeelingD2 Proposition3Finite

/-- Equality of integrals on each finite history class extends to the whole filtration. -/
theorem setLIntegral_eq_of_history (A : PeelingAlgorithm) (n p : ℕ)
    (F G : Triangulation → ℝ≥0∞)
    (h : ∀ T : Triangulation, Finite T.Dart → T.perimeter = p →
      let S := {U | (A.explore T n).Same (A.explore U n)}
      (∫⁻ U in S, F U ∂boltzmann p) = ∫⁻ U in S, G U ∂boltzmann p)
    {S : Set Triangulation} (hS : MeasurableSet[A.filtration n] S) :
    (∫⁻ U in S, F U ∂boltzmann p) = ∫⁻ U in S, G U ∂boltzmann p := by
  let D := {x : FiniteHistory A n p // (Quotient.out x).val ∈ S}
  have he : S =ᵐ[boltzmann p] ⋃ x : D, historyClass x.val := by
    filter_upwards [ae_mem_historyClasses A n p] with T ht
    apply propext
    constructor
    · intro hTS
      obtain ⟨x, hx⟩ := Set.mem_iUnion.mp ht
      exact Set.mem_iUnion.mpr ⟨⟨x, (mem_of_history A hS hx).mpr hTS⟩, hx⟩
    · intro hT
      obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hT
      exact (mem_of_history A hS hx).mp x.property
  have hm (x : D) : NullMeasurableSet (historyClass x.val) (boltzmann p) :=
    nullMeasurableSet_history p A (Quotient.out x.val).val n
  have hd : Pairwise (fun x y : D => AEDisjoint (boltzmann p)
      (historyClass x.val) (historyClass y.val)) :=
    fun _ _ hxy => (historyClass_pairwiseDisjoint A n p (fun e => hxy (Subtype.ext e))).aedisjoint
  rw [Measure.restrict_congr_set he, lintegral_iUnion₀ hm hd, lintegral_iUnion₀ hm hd]
  exact tsum_congr fun x => h _ (Quotient.out x.val).property.1 (Quotient.out x.val).property.2

/-- For a nonnegative adapted process with finite initial integral, the history-wise one-step
integral identities imply integrability and the martingale property. -/
theorem martingale_of_history (A : PeelingAlgorithm) (p : ℕ) (hp : 1 ≤ p)
    (F : ℕ → Triangulation → ℝ) (hF : StronglyAdapted A.filtration F)
    (hnonneg : ∀ n T, 0 ≤ F n T) (hbase : Integrable (F 0) (boltzmann p))
    (h : ∀ n (T : Triangulation), Finite T.Dart → T.perimeter = p →
      let S := {U | (A.explore T n).Same (A.explore U n)}
      (∫⁻ U in S, ENNReal.ofReal (F n U) ∂boltzmann p) =
        ∫⁻ U in S, ENNReal.ofReal (F (n + 1) U) ∂boltzmann p) :
    Martingale F A.filtration (boltzmann p) := by
  let := boltzmannProbability p hp
  have hn (n : ℕ) : AEStronglyMeasurable (F n) (boltzmann p) :=
    ((hF n).mono (A.filtration.le n)).aestronglyMeasurable
  have hnorm (n : ℕ) (T : Triangulation) : ‖F n T‖ₑ = ENNReal.ofReal (F n T) := by
    rw [← ofReal_norm, Real.norm_of_nonneg (hnonneg n T)]
  have he (n : ℕ) {S : Set Triangulation} (hS : MeasurableSet[A.filtration n] S) :
      (∫⁻ U in S, ENNReal.ofReal (F n U) ∂boltzmann p) =
        ∫⁻ U in S, ENNReal.ofReal (F (n + 1) U) ∂boltzmann p :=
    setLIntegral_eq_of_history A n p _ _ (h n) hS
  have hi (n : ℕ) : Integrable (F n) (boltzmann p) := by
    induction n with
    | zero => exact hbase
    | succ n ih =>
      refine ⟨hn _, ?_⟩
      have hh := ih.hasFiniteIntegral
      unfold HasFiniteIntegral at hh ⊢
      simp only [hnorm] at hh ⊢
      have hset : MeasurableSet[A.filtration n] (Set.univ : Set Triangulation) :=
        MeasurableSet.univ
      have hwhole := he n hset
      simp only [Measure.restrict_univ] at hwhole
      exact hwhole ▸ hh
  apply martingale_of_setIntegral_eq_succ hF hi
  intro n S hS
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (hnonneg n))
      ((hn n).mono_measure Measure.restrict_le_self),
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (hnonneg (n + 1)))
      ((hn (n + 1)).mono_measure Measure.restrict_le_self), he n hS]

end MartingaleNode
end PlanarMapsGrowthFragmentations
