/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition3InfiniteLaw
public import PlanarMapsGrowthFragmentations.Proofs.Proposition3InfiniteLocality

/-!
# Normalizing the history weights in Proposition 3
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace Proposition3Infinite

open Triangulation WithHoles PeelingD2 UIPT BoltzmannProbability

/-- History events are measurable in the local σ-algebra. -/
theorem measurableSet_historyEvent (hR : ReachableRegions) (A : PeelingAlgorithm)
    (T₀ : Triangulation) (n : ℕ) : MeasurableSet (historyEvent A T₀ n) := by
  let r := T₀.perimeter + 3 * n + 1
  apply measurableSet_of_ball_invariant r
  intro T V hTV
  have move {T V : Triangulation} (h : T.toRootedMap.AgreeUpTo r V.toRootedMap)
      (hT : T ∈ historyEvent A T₀ n) : V ∈ historyEvent A T₀ n := by
    have hp := perimeter_eq_of_same_explore hR A hT
    exact same_trans (valid_of_reachable (explore_reachable A T₀ n)) hT
      (explore_same_of_agreeUpTo hR A n r (by rw [← hp]) h)
  exact ⟨move hTV, move ((agreeUpTo_equivalence r).symm hTV)⟩

private abbrev Polygon (p : ℕ) := {T : Triangulation // T.perimeter = p}

private def historySetoid (A : PeelingAlgorithm) (n p : ℕ) : Setoid (Polygon p) where
  r T V := (A.explore T.val n).Same (A.explore V.val n)
  iseqv :=
    ⟨fun _ => same_refl _, fun {T V} h =>
      same_symm (valid_of_reachable (explore_reachable A T.val n))
        (valid_of_reachable (explore_reachable A V.val n)) h,
      fun {T _ _} => same_trans (valid_of_reachable (explore_reachable A T.val n))⟩

private theorem countable_histories (hR : ReachableRegions) (A : PeelingAlgorithm) (n p : ℕ) :
    Countable (Quotient (historySetoid A n p)) := by
  let r := p + 3 * n + 1
  let s := Setoid.comap (fun T : Polygon p => T.val) (allBallSetoid r)
  let f : Quotient s → Quotient (allBallSetoid r) :=
    Quotient.map (fun T : Polygon p => T.val) (fun _ _ h => h)
  have hf : Function.Injective f := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro T V h
    exact Quotient.sound (s := s) (Quotient.exact (s := allBallSetoid r) h)
  let : Countable (Quotient s) := hf.countable
  let g : Quotient s → Quotient (historySetoid A n p) :=
    Quotient.map id (fun T V h => explore_same_of_agreeUpTo hR A n r
      (by change T.val.perimeter + 3 * n + 1 ≤ r; rw [T.property])
      (show T.val.toRootedMap.AgreeUpTo r V.val.toRootedMap from h))
  have hg : Function.Surjective g := by
    intro x
    refine Quotient.inductionOn x fun T => ?_
    exact ⟨Quotient.mk s T, rfl⟩
  exact hg.countable

/-- The UIPT history weight is the Boltzmann history weight biased by the total cycle weight. -/
theorem uiptWeight_eq_boltzmannWeight (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ) :
    uiptWeight T.perimeter (A.explore T n) =
      boltzmannWeight T.perimeter (A.explore T n) * (A.M n T / cycleWeight T.perimeter) := by
  have hZ := Z_pos partitionFunction T.perimeter_pos
  have hC : 0 < C T.perimeter := by
    unfold C
    have : 0 < (T.perimeter : ℝ) := by exact_mod_cast T.perimeter_pos
    positivity
  unfold uiptWeight boltzmannWeight PeelingAlgorithm.M cycleWeight
  field_simp [hZ.ne', hC.ne']

/-- The normalized expectation of the cycle weight under the finite Boltzmann law. -/
def CycleExpectation : Prop :=
  ∀ (A : PeelingAlgorithm) (n p : ℕ), 1 ≤ p →
    ∫⁻ T, ENNReal.ofReal (A.M n T / cycleWeight p) ∂boltzmann p = 1

/-- The cycle-weight expectation normalizes the countable sum of UIPT history weights. -/
theorem historyNormalization_of_cycleExpectation (hR : ReachableRegions) (hfin : FiniteLaw)
    (hexp : CycleExpectation) : HistoryNormalization := by
  intro A n p hp
  let Q := Quotient (historySetoid A n p)
  let : Countable Q := countable_histories hR A n p
  let rep (b : Q) : Triangulation := b.out.val
  let s := range rep
  have hrepp (b : Q) : (rep b).perimeter = p := b.out.property
  have key {b c : Q} (h : (A.explore (rep b) n).Same (A.explore (rep c) n)) : b = c := by
    rw [← Quotient.out_eq b, ← Quotient.out_eq c]
    exact Quotient.sound (s := historySetoid A n p) h
  have hrep : Function.Injective rep := by
    intro b c h
    apply key
    rw [h]
    exact same_refl _
  refine ⟨s, countable_range rep, ?_, ?_, ?_⟩
  · rintro _ ⟨b, rfl⟩
    exact hrepp b
  · rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩ h
    exact congrArg rep (key h)
  let E (b : Q) := historyEvent A (rep b) n
  let μ := boltzmann p
  let f (T : Triangulation) := ENNReal.ofReal (A.M n T / cycleWeight p)
  have hm (b : Q) : MeasurableSet (E b) := measurableSet_historyEvent hR A _ n
  have hd : Pairwise (fun i j => Disjoint (E i) (E j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro T hi hj
    have hv (Z : Triangulation) := valid_of_reachable (explore_reachable A Z n)
    exact hij (key (same_trans (hv (rep i)) hi (same_symm (hv (rep j)) (hv T) hj)))
  have hae : (⋃ b : Q, E b) =ᵐ[μ] univ := by
    filter_upwards [ae_finite_perimeter p] with T hT
    apply propext
    refine ⟨fun _ => mem_univ _, fun _ => ?_⟩
    let V : Polygon p := ⟨T, hT.2⟩
    let b : Q := Quotient.mk _ V
    have h := Quotient.exact (s := historySetoid A n p) (Quotient.out_eq b)
    exact mem_iUnion.mpr ⟨b, h⟩
  have hf (b : Q) (T : Triangulation) (hT : T ∈ E b) : f T = f (rep b) := by
    have h := congrArg (fun l : List ℕ => (l.map cycleWeight).sum) (same_perimeters hT)
    simpa only [f, PeelingAlgorithm.M, List.map_map, Function.comp_def] using
      congrArg (fun x : ℝ => ENNReal.ofReal (x / cycleWeight p)) h.symm
  have hi (b : Q) : ∫⁻ T in E b, f T ∂μ =
      ENNReal.ofReal (uiptWeight p (A.explore (rep b) n)) := by
    have he : f =ᵐ[μ.restrict (E b)] fun _ => f (rep b) :=
      (ae_restrict_mem (hm b)).mono fun T hT => hf b T hT
    have hmass := (hfin A (rep b) n).1
    change boltzmann (rep b).perimeter (E b) =
      ENNReal.ofReal (boltzmannWeight (rep b).perimeter (A.explore (rep b) n)) at hmass
    rw [hrepp b] at hmass
    rw [lintegral_congr_ae he, lintegral_const, Measure.restrict_apply_univ, hmass, mul_comm]
    have hN : 0 ≤ boltzmannWeight p (A.explore (rep b) n) := by
      have hw : 0 < criticalWeight := by unfold criticalWeight; positivity
      have hz := Z_pos partitionFunction hp
      unfold boltzmannWeight
      apply mul_nonneg (div_nonneg (pow_nonneg hw.le _) hz.le)
      apply List.prod_nonneg
      intro z hz'
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hz'
      exact (Z_pos partitionFunction (List.length_pos_iff.mpr
        ((valid_of_reachable (explore_reachable A (rep b) n)).nonempty c hc))).le
    dsimp only [f]
    rw [← ENNReal.ofReal_mul hN]
    have h := uiptWeight_eq_boltzmannWeight A (rep b) n
    rw [hrepp b] at h
    exact congrArg ENNReal.ofReal h.symm
  have htotal : ∑' b : Q, ENNReal.ofReal (uiptWeight p (A.explore (rep b) n)) = 1 := by
    simp_rw [← hi]
    rw [← lintegral_iUnion hm hd, Measure.restrict_congr_set hae, Measure.restrict_univ]
    exact hexp A n p hp
  let e : Q ≃ s := Equiv.ofInjective rep hrep
  exact (e.tsum_eq (fun T : s => ENNReal.ofReal (uiptWeight p (A.explore T.val n)))).symm.trans
    htotal

/-- The expected normalized cycle weight after one step on each Boltzmann history. -/
def CycleStep : Prop :=
  ∀ (A : PeelingAlgorithm) (T₀ : Triangulation) (n : ℕ),
    let p := T₀.perimeter
    let S := historyEvent A T₀ n
    ∫⁻ T in S, ENNReal.ofReal (A.M (n + 1) T / cycleWeight p) ∂boltzmann p =
      ENNReal.ofReal (A.M n T₀ / cycleWeight p) * boltzmann p S

/-- History-wise preservation of the cycle expectation propagates to every deterministic time. -/
theorem cycleExpectation_of_cycleStep (hR : ReachableRegions) (hstep : CycleStep) :
    CycleExpectation := by
  intro A n p hp
  let E (m : ℕ) (b : Quotient (historySetoid A m p)) := historyEvent A b.out.val m
  have partition (m : ℕ) (f : Triangulation → ℝ≥0∞) :
      ∫⁻ T, f T ∂boltzmann p = ∑' b : Quotient (historySetoid A m p),
        ∫⁻ T in E m b, f T ∂boltzmann p := by
    let : Countable (Quotient (historySetoid A m p)) := countable_histories hR A m p
    have hm (b : Quotient (historySetoid A m p)) : MeasurableSet (E m b) :=
      measurableSet_historyEvent hR A _ m
    have hd : Pairwise (fun i j => Disjoint (E m i) (E m j)) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro T hi hj
      have hv (Z : Triangulation) := valid_of_reachable (explore_reachable A Z m)
      apply hij
      rw [← Quotient.out_eq i, ← Quotient.out_eq j]
      exact Quotient.sound (s := historySetoid A m p)
        (same_trans (hv _) hi (same_symm (hv _) (hv T) hj))
    have hae : (⋃ b, E m b) =ᵐ[boltzmann p] univ := by
      filter_upwards [ae_finite_perimeter p] with T hT
      apply propext
      refine ⟨fun _ => mem_univ _, fun _ => ?_⟩
      let V : Polygon p := ⟨T, hT.2⟩
      let b := Quotient.mk (historySetoid A m p) V
      exact mem_iUnion.mpr ⟨b, Quotient.exact (s := historySetoid A m p) (Quotient.out_eq b)⟩
    rw [← lintegral_iUnion hm hd, Measure.restrict_congr_set hae, Measure.restrict_univ]
  induction n with
  | zero =>
    let : IsProbabilityMeasure (boltzmann p) := boltzmannProbability p hp
    have hw : 0 < cycleWeight p := by
      have hC : 0 < C p := by
        unfold C
        have : 0 < (p : ℝ) := by exact_mod_cast hp
        positivity
      exact div_pos hC (Z_pos partitionFunction hp)
    rw [lintegral_congr_ae (g := fun _ => 1)]
    · simp
    · filter_upwards [ae_finite_perimeter p] with T hT
      simp [PeelingAlgorithm.M, PeelingAlgorithm.explore, start, length_boundary, hT.2, hw.ne']
  | succ n ih =>
    rw [← ih, partition n (fun T => ENNReal.ofReal (A.M (n + 1) T / cycleWeight p)),
      partition n (fun T => ENNReal.ofReal (A.M n T / cycleWeight p))]
    apply tsum_congr
    intro b
    have h := hstep A b.out.val n
    have hp' := b.out.property
    change (∫⁻ T in E n b, ENNReal.ofReal (A.M (n + 1) T / cycleWeight b.out.val.perimeter)
      ∂boltzmann b.out.val.perimeter) =
      ENNReal.ofReal (A.M n b.out.val / cycleWeight b.out.val.perimeter) *
        boltzmann b.out.val.perimeter (E n b) at h
    rw [hp'] at h
    rw [h]
    have he : (fun T => ENNReal.ofReal (A.M n T / cycleWeight p)) =ᵐ[
        (boltzmann p).restrict (E n b)] fun _ =>
          ENNReal.ofReal (A.M n b.out.val / cycleWeight p) := by
      apply (ae_restrict_mem (measurableSet_historyEvent hR A _ n)).mono
      intro T hT
      have h := congrArg (fun l : List ℕ => (l.map cycleWeight).sum) (same_perimeters hT)
      simpa only [PeelingAlgorithm.M, List.map_map, Function.comp_def] using
        congrArg (fun x : ℝ => ENNReal.ofReal (x / cycleWeight p)) h.symm
    rw [lintegral_congr_ae he, lintegral_const, Measure.restrict_apply_univ]

/-- The infinite half of Proposition 3 follows from the normalized cycle-weight expectation
and the two finite exploration inputs. -/
theorem infiniteLaw_of_cycleExpectation (hR : ReachableRegions) (hfin : FiniteLaw)
    (hexp : CycleExpectation) : InfiniteLaw :=
  infiniteLaw_of_locality_normalization hR hfin (mixedLocality_of_reachableRegions hR)
    (historyNormalization_of_cycleExpectation hR hfin hexp)

end Proposition3Infinite
end PlanarMapsGrowthFragmentations
