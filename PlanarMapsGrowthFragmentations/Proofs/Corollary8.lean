/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary4
public import PlanarMapsGrowthFragmentations.Proofs.Proposition7

/-!
# The UIPT law on stopped histories and the stopped cycle martingale
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace MartingaleNode

open PeelingD2 Proposition3Finite

variable
  (hmeas : ∀ (A : PeelingAlgorithm) (T₀ : Triangulation) (n : ℕ),
    MeasurableSet {T : Triangulation | (A.explore T₀ n).Same (A.explore T n)})
  (huipt : ∀ (A : PeelingAlgorithm) (μ : Measure Triangulation) (T : Triangulation)
      (n : ℕ), IsUIPT T.perimeter μ →
    μ {U | (A.explore T n).Same (A.explore U n)} =
      ENNReal.ofReal (uiptWeight T.perimeter (A.explore T n)))

private theorem M_nonneg (hpos : ∀ m, 1 ≤ m → 0 < cycleWeight m)
    (A : PeelingAlgorithm) (n : ℕ) (T : Triangulation) : 0 ≤ A.M n T := by
  simpa only [observable, PeelingAlgorithm.M, zero_mul, zero_add] using
    observable_nonneg le_rfl hpos A n T

include huipt in
private theorem lintegral_M_class (hpos : ∀ m, 1 ≤ m → 0 < cycleWeight m)
    (A : PeelingAlgorithm) (μ : Measure Triangulation) (T : Triangulation)
    (n : ℕ) (hμ : IsUIPT T.perimeter μ) :
    let S := {U | (A.explore T n).Same (A.explore U n)}
    (∫⁻ U in S, ENNReal.ofReal (A.M n U) ∂boltzmann T.perimeter) =
      ENNReal.ofReal (cycleWeight T.perimeter) * μ S := by
  let p := T.perimeter
  let S := {U | (A.explore T n).Same (A.explore U n)}
  have h : (fun U => ENNReal.ofReal (A.M n U)) =ᵐ[(boltzmann p).restrict S]
      fun _ => ENNReal.ofReal (A.M n T) :=
    (ae_restrict_iff'₀ (nullMeasurableSet_history p A T n)).mpr
      (Filter.Eventually.of_forall fun U hU => congrArg ENNReal.ofReal (M_eq A hU).symm)
  change (∫⁻ U in S, _ ∂_) = _ * μ S
  rw [lintegral_congr_ae h, lintegral_const, Measure.restrict_apply_univ,
    huipt A μ T n hμ, (proposition3_finite reachableRegions A T n).1,
    ← ENNReal.ofReal_mul (M_nonneg hpos A n T),
    ← ENNReal.ofReal_mul (hpos p T.perimeter_pos).le]
  congr 1
  have hC : C p ≠ 0 := by
    have := T.perimeter_pos
    unfold p at ⊢
    unfold C
    positivity
  have hZ : Z p ≠ 0 := (Z_pos T.perimeter_pos).ne'
  change A.M n T * boltzmannWeight p (A.explore T n) =
    cycleWeight p * uiptWeight p (A.explore T n)
  unfold boltzmannWeight uiptWeight
  change _ = (C p / Z p) * (_ * A.M n T)
  field_simp

private theorem ae_history_union (A : PeelingAlgorithm) (n p : ℕ) (μ : Measure Triangulation)
    (hper : ∀ᵐ T ∂μ, T.perimeter = p) :
    ∀ᵐ T ∂μ, T ∈ ⋃ x : FiniteHistory A n p, historyClass x := by
  filter_upwards [hper] with T ht
  obtain ⟨U, hU⟩ := exists_finite_history A n T
  let V : FinitePolygon p := ⟨U.val, U.property.1, U.property.2.trans ht⟩
  let x : FiniteHistory A n p := Quotient.mk _ V
  have hx : (A.explore (Quotient.out x).val n).Same (A.explore U.val n) :=
    Quotient.exact (Quotient.out_eq x)
  exact Set.mem_iUnion.mpr ⟨x, same_trans (valid_of_reachable (explore_reachable A _ _)) hx
    (same_symm (valid_of_reachable (explore_reachable A _ _))
      (valid_of_reachable (explore_reachable A _ _)) hU)⟩

include hmeas huipt in
/-- On the time-n filtration the cycle weight times the Boltzmann law has the same mass as the
UIPT law multiplied by the initial cycle weight. -/
theorem lintegral_M_uipt (hpos : ∀ m, 1 ≤ m → 0 < cycleWeight m)
    (A : PeelingAlgorithm) (p : ℕ) (hp : 1 ≤ p) (μ : Measure Triangulation) (hμ : IsUIPT p μ)
    (n : ℕ) {S : Set Triangulation} (hS : MeasurableSet[A.filtration n] S) :
    (∫⁻ U in S, ENNReal.ofReal (A.M n U) ∂boltzmann p) = ENNReal.ofReal (cycleWeight p) * μ S := by
  let D := {x : FiniteHistory A n p // (Quotient.out x).val ∈ S}
  have he (ν : Measure Triangulation)
      (hcov : ∀ᵐ T ∂ν, T ∈ ⋃ x : FiniteHistory A n p, historyClass x) :
      S =ᵐ[ν] ⋃ x : D, historyClass x.val := by
    filter_upwards [hcov] with T ht
    apply propext
    constructor
    · intro hTS
      obtain ⟨x, hx⟩ := Set.mem_iUnion.mp ht
      exact Set.mem_iUnion.mpr ⟨⟨x, (mem_of_history A hS hx).mpr hTS⟩, hx⟩
    · intro hT
      obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hT
      exact (mem_of_history A hS hx).mp x.property
  have hm (x : D) : MeasurableSet (historyClass x.val) :=
    hmeas A (Quotient.out x.val).val n
  have hd : Pairwise (fun x y : D => Disjoint (historyClass x.val) (historyClass y.val)) :=
    fun _ _ hxy => historyClass_pairwiseDisjoint A n p (fun e => hxy (Subtype.ext e))
  rw [Measure.restrict_congr_set (he _ (ae_mem_historyClasses A n p)),
    measure_congr (he μ (ae_history_union A n p μ (ae_uipt_perimeter hmeas huipt A p hp μ hμ))),
    lintegral_iUnion hm hd, measure_iUnion hd hm, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro x
  have hx : (Quotient.out x.val).val.perimeter = p := (Quotient.out x.val).property.2
  simpa only [hx, historyClass] using
    lintegral_M_class huipt hpos A μ (Quotient.out x.val).val n (hx.symm ▸ hμ)

include hmeas huipt in
/-- The density formula persists at any stopping time finite under both laws. -/
theorem lintegral_stopped_M_uipt (hpos : ∀ m, 1 ≤ m → 0 < cycleWeight m)
    (A : PeelingAlgorithm) (p : ℕ) (hp : 1 ≤ p) (μ : Measure Triangulation) (hμ : IsUIPT p μ)
    {τ : Triangulation → WithTop ℕ} (hτ : IsStoppingTime A.filtration τ)
    (hfinite : ∀ᵐ T ∂boltzmann p, τ T ≠ ⊤) (hfinite' : ∀ᵐ T ∂μ, τ T ≠ ⊤)
    {S : Set Triangulation} (hS : MeasurableSet[hτ.measurableSpace] S) :
    (∫⁻ U in S, ENNReal.ofReal (stoppedValue A.M τ U) ∂boltzmann p) =
      ENNReal.ofReal (cycleWeight p) * μ S := by
  let D (n : ℕ) := S ∩ {U | τ U = (n : WithTop ℕ)}
  have hD (n : ℕ) : MeasurableSet[A.filtration n] (D n) :=
    (hτ.measurableSet_inter_eq_iff S n).mp
      (hS.inter (hτ.measurableSet_eq_of_countable' n))
  have hd : Pairwise (fun n m => Disjoint (D n) (D m)) := by
    intro n m hnm
    apply Set.disjoint_left.mpr
    intro U hn hm
    exact hnm (WithTop.coe_injective (hn.2.symm.trans hm.2))
  have he (ν : Measure Triangulation) (hν : ∀ᵐ T ∂ν, τ T ≠ ⊤) :
      S =ᵐ[ν] ⋃ n : ℕ, D n := by
    filter_upwards [hν] with U hU
    apply propext
    simp only [Set.mem_iUnion]
    refine ⟨fun h => ?_, fun ⟨_, h⟩ => h.1⟩
    lift τ U to ℕ using hU with n hn
    exact ⟨n, h, hn.symm⟩
  have hd' (n : ℕ) : MeasurableSet (D n) := A.filtration.le _ _ (hD n)
  rw [Measure.restrict_congr_set (he _ hfinite), measure_congr (he _ hfinite'),
    lintegral_iUnion hd' hd, measure_iUnion hd hd', ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  have heq : (fun U => ENNReal.ofReal (stoppedValue A.M τ U)) =ᵐ[
      (boltzmann p).restrict (D n)] fun U => ENNReal.ofReal (A.M n U) :=
    (ae_restrict_iff' (hd' n)).mpr (Eventually.of_forall fun U hU => by
      change ENNReal.ofReal (A.M (τ U).untopA U) = _
      rw [hU.2]
      rfl)
  rw [lintegral_congr_ae heq, lintegral_M_uipt hmeas huipt hpos A p hp μ hμ n (hD n)]

include hmeas huipt in
/-- Corollary 8 given history measurability and the deterministic UIPT history law. -/
theorem corollary8_of_uipt_history (hpos : ∀ m, 1 ≤ m → 0 < cycleWeight m) : Corollary8 := by
  intro A p μ hp hμ τ hτ hmono hfinite hfinite'
  let := boltzmannProbability p hp
  let := hμ.1
  let F := stoppedFiltration hτ hmono
  let X (n : ℕ) := stoppedValue A.M (τ n)
  have hX : StronglyAdapted F X := fun n =>
    (measurable_stoppedValue (stronglyAdapted_M hmeas A).isStronglyProgressive_of_discrete
      (hτ n)).stronglyMeasurable
  have hnonneg (n : ℕ) (U : Triangulation) : 0 ≤ X n U := M_nonneg hpos A _ U
  have he (n : ℕ) {S : Set Triangulation} (hS : MeasurableSet[F n] S) :
      (∫⁻ U in S, ENNReal.ofReal (X n U) ∂boltzmann p) = ENNReal.ofReal (cycleWeight p) * μ S :=
    lintegral_stopped_M_uipt hmeas huipt hpos A p hp μ hμ (hτ n) (hfinite n) (hfinite' n) hS
  have ha (n : ℕ) : AEStronglyMeasurable (X n) (boltzmann p) :=
    ((hX n).mono (F.le n)).aestronglyMeasurable
  have hi (n : ℕ) : Integrable (X n) (boltzmann p) := by
    refine ⟨ha n, ?_⟩
    have hwhole := he n (S := Set.univ) MeasurableSet.univ
    rw [Measure.restrict_univ, measure_univ, mul_one] at hwhole
    have hnorm (U : Triangulation) : ‖X n U‖ₑ = ENNReal.ofReal (X n U) := by
      rw [← ofReal_norm, Real.norm_of_nonneg (hnonneg n U)]
    simpa only [HasFiniteIntegral, hnorm, hwhole] using ENNReal.ofReal_lt_top (r := cycleWeight p)
  apply martingale_of_setIntegral_eq_succ hX hi
  intro n S hS
  simp only [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hnonneg _))
    ((ha _).mono_measure Measure.restrict_le_self)]
  rw [he n hS, he (n + 1) (F.mono (Nat.le_succ n) _ hS)]

end MartingaleNode
end PlanarMapsGrowthFragmentations
