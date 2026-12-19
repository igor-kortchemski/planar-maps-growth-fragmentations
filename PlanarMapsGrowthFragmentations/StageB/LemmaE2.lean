/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaE2Exponential
public import PlanarMapsGrowthFragmentations.StageB.LemmaE1

/-!
# The many-small-holes barrier

The exponential potential weighted by the corrected sum of cycle weights has decreasing
Boltzmann expectation up to the barrier. The cycle-martingale density turns this into a
uniform UIPT bound on the probability of reaching a large total mean with small holes.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace StageB
namespace LemmaE2

open PeelingD2 Proposition3Finite MartingaleNode HeightTail

private noncomputable def tiltedCycle (m z : ℕ) : ℝ :=
  cycleWeight z * perimeterFactor m z

private lemma cycleWeight_nonneg (z : ℕ) : 0 ≤ cycleWeight z := by
  cases z with
  | zero => simp [cycleWeight, C]
  | succ z => exact (cycleWeight_pos (Nat.succ_pos z)).le

private lemma tiltedCycle_nonneg (m z : ℕ) : 0 ≤ tiltedCycle m z :=
  mul_nonneg (cycleWeight_nonneg z) (zero_le_one.trans (one_le_perimeterFactor m z))

private noncomputable def observable (m : ℕ) (η : ℝ) (l : List ℕ) : ℝ :=
  Real.exp (η * (l.map (potential m)).sum) * (l.map (tiltedCycle m)).sum

private lemma observable_nonneg (m : ℕ) (η : ℝ) (l : List ℕ) : 0 ≤ observable m η l := by
  apply mul_nonneg (Real.exp_nonneg _)
  exact List.sum_nonneg fun x hx => by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
    exact tiltedCycle_nonneg m q

private lemma markedMean_cycle {z : ℕ} (hz : 1 ≤ z) (m : ℕ) (F : List ℕ → ℝ) :
    cycleWeight z * markedMean z (fun l q => F l * perimeterFactor m q) =
      stepMean z (fun l => F l * (l.map (tiltedCycle m)).sum) := by
  have hf := (cycleWeight_pos hz).ne'
  rw [markedMean, ← stepMean_smul]
  apply congrArg (stepMean z)
  funext l
  have hh (L : List ℕ) : cycleWeight z *
      (L.map fun q => cycleWeight q / cycleWeight z * (F l * perimeterFactor m q)).sum =
        F l * (L.map (tiltedCycle m)).sum := by
    induction L with
    | nil => simp
    | cons q L ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, ih, tiltedCycle]
      field_simp
  exact hh l

private lemma observable_mean_le {m z : ℕ} (hz : 1 ≤ z) {η : ℝ}
    (ho : stepMean z (fun l => Real.exp (η * increment m z l)) ≤ 1)
    (hi : markedMean z (fun l q => Real.exp (η * increment m z l) * perimeterFactor m q) ≤
      perimeterFactor m z) (L R : List ℕ) :
    stepMean z (fun l => observable m η (L ++ l ++ R)) ≤ observable m η (L ++ z :: R) := by
  let V := Real.exp (η * ((L ++ z :: R).map (potential m)).sum)
  let W := (L.map (tiltedCycle m)).sum + (R.map (tiltedCycle m)).sum
  let F (l : List ℕ) := Real.exp (η * increment m z l)
  have he (l : List ℕ) : observable m η (L ++ l ++ R) =
      V * (W * F l + F l * (l.map (tiltedCycle m)).sum) := by
    unfold observable V W F increment
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    have hexp : Real.exp (η * ((L.map (potential m)).sum + (l.map (potential m)).sum +
        (R.map (potential m)).sum)) =
        Real.exp (η * ((L.map (potential m)).sum + (potential m z + (R.map (potential m)).sum))) *
          Real.exp (η * ((l.map (potential m)).sum - potential m z)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  have hW : 0 ≤ W := by
    exact add_nonneg
      (List.sum_nonneg fun x hx => by
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
        exact tiltedCycle_nonneg m q)
      (List.sum_nonneg fun x hx => by
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
        exact tiltedCycle_nonneg m q)
  simp only [he, stepMean_smul, stepMean_add, ← markedMean_cycle hz]
  calc
    _ ≤ V * (W * 1 + cycleWeight z * perimeterFactor m z) := by
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ho hW)
        (mul_le_mul_of_nonneg_left hi (cycleWeight_nonneg z))) (Real.exp_nonneg _)
    _ = _ := by
      unfold observable W V tiltedCycle
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, mul_one]
      ring

private def eventEquiv (z : ℕ) :
    {e // Admissible z e} ≃ ({_u : Unit // z = 2} ⊕ (Unit ⊕ Fin z)) where
  toFun
    | ⟨.close, h⟩ => .inl ⟨(), h⟩
    | ⟨.grow, _⟩ => .inr (.inl ())
    | ⟨.split k, h⟩ => .inr (.inr ⟨k, h⟩)
  invFun
    | .inl u => ⟨.close, u.property⟩
    | .inr (.inl _) => ⟨.grow, trivial⟩
    | .inr (.inr k) => ⟨.split k, k.isLt⟩
  left_inv := by rintro ⟨e, he⟩; cases e <;> rfl
  right_inv := by rintro (⟨⟨⟩, _⟩ | ⟨⟩ | ⟨_, _⟩) <;> rfl

private theorem tsum_events (z : ℕ) (F : Event → ℝ≥0∞) :
    (∑' e : {e // Admissible z e}, F e.val) =
      F .grow + (∑ k ∈ Finset.range z, F (.split k)) + (if z = 2 then F .close else 0) := by
  classical
  rw [← (eventEquiv z).symm.tsum_eq, tsum_fintype, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [eventEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_unique,
    Fin.sum_univ_eq_sum_range (fun k => F (.split k)) z]
  rw [add_comm]
  congr 1
  split_ifs with h
  · let : Unique {_u : Unit // z = 2} := ⟨⟨(), h⟩, fun x => Subtype.ext (Subsingleton.elim _ _)⟩
    exact Fintype.sum_unique _
  · let : IsEmpty {_u : Unit // z = 2} := ⟨fun u => h u.property⟩
    exact Finset.sum_of_isEmpty _

private theorem stepMean_ofReal {z : ℕ} (hz : 1 ≤ z) (F : List ℕ → ℝ)
    (hF : ∀ l, 0 ≤ F l) :
    (∑' e : {e // Admissible z e}, ENNReal.ofReal (eventWeight z e.val) *
      ENNReal.ofReal (F (replacementPerimeters z e.val))) = ENNReal.ofReal (stepMean z F) := by
  rw [tsum_events z (fun e => ENNReal.ofReal (eventWeight z e) *
    ENNReal.ofReal (F (replacementPerimeters z e))), stepMean]
  simp only [eventWeight, replacementPerimeters]
  have hg := mul_nonneg (K1Weights.bNew_nonneg partitionFunction hz) (hF [z + 1])
  have hs (k : ℕ) (hk : k ∈ Finset.range z) : 0 ≤ bSplit z k * F [k + 1, z - k] :=
    mul_nonneg (K1Weights.bSplit_nonneg partitionFunction hz (Finset.mem_range.mp hk)) (hF _)
  have he : (∑ k ∈ Finset.range z,
      ENNReal.ofReal (bSplit z k) * ENNReal.ofReal (F [k + 1, z - k])) =
      ENNReal.ofReal (∑ k ∈ Finset.range z, bSplit z k * F [k + 1, z - k]) := by
    rw [ENNReal.ofReal_sum_of_nonneg hs]
    exact Finset.sum_congr rfl fun k hk =>
      (ENNReal.ofReal_mul (K1Weights.bSplit_nonneg partitionFunction hz
        (Finset.mem_range.mp hk))).symm
  rw [he, ← ENNReal.ofReal_mul (K1Weights.bNew_nonneg partitionFunction hz)]
  rw [← ENNReal.ofReal_add hg (Finset.sum_nonneg hs)]
  split_ifs
  · rw [← ENNReal.ofReal_mul (K1Weights.bClose_pos partitionFunction).le,
      ← ENNReal.ofReal_add (add_nonneg hg (Finset.sum_nonneg hs))
        (mul_nonneg (K1Weights.bClose_pos partitionFunction).le (hF []))]
  · simp

private def Active {T : RootedMap} (m : ℕ) (L : ℝ) (H : WithHoles T) : Prop :=
  (∀ c ∈ H.holes, c.length < m) ∧ LemmaE1.remainingMean H < L

private lemma active_same {T U : RootedMap} {H : WithHoles T} {J : WithHoles U}
    (h : H.Same J) (m : ℕ) (L : ℝ) : Active m L H ↔ Active m L J := by
  have hvol : LemmaE1.remainingMean H = LemmaE1.remainingMean J := by
    simpa only [LemmaE1.remainingMean, List.map_map, Function.comp_def] using
      congrArg (fun l : List ℕ => (l.map volumeWeight).sum) (same_perimeters h)
  have hs (K : List (List (T.Dart))) :
      (∀ c ∈ K, c.length < m) ↔ ∀ q ∈ K.map List.length, q < m := by simp
  have ht (K : List (List (U.Dart))) :
      (∀ c ∈ K, c.length < m) ↔ ∀ q ∈ K.map List.length, q < m := by simp
  unfold Active
  rw [hvol, hs, ht, same_perimeters h]

private noncomputable def stopAtBarrier (A : PeelingAlgorithm) (m : ℕ) (L : ℝ) :
    PeelingAlgorithm := by
  classical
  exact {
    next := fun T H => if Active m L H then A.next T H else none
    mem_hole := by
      intro T H d hd
      split_ifs at hd
      exact A.mem_hole T H d hd
    next_eq := by
      intro T T' H J f hH hJ hf
      rw [← active_same ⟨f, hf⟩ m L]
      split_ifs with h
      · exact A.next_eq T T' H J f hH hJ hf
      · rfl }

private lemma stopAtBarrier_next_active {A : PeelingAlgorithm} {m : ℕ} {L : ℝ}
    {T : Triangulation} {H : WithHoles T.toRootedMap} {d : T.Dart}
    (h : (stopAtBarrier A m L).next T H = some d) : Active m L H := by
  classical
  change (if Active m L H then A.next T H else none) = some d at h
  split_ifs at h with ha
  exact ha

private lemma observable_local_integral {m : ℕ} {L : ℝ} {η : ℝ}
    (hη : ∀ z : ℕ, 1 ≤ z → z < m →
      stepMean z (fun l => Real.exp (η * increment m z l)) ≤ 1 ∧
      markedMean z (fun l q => Real.exp (η * increment m z l) * perimeterFactor m q) ≤
        perimeterFactor m z)
    (A : PeelingAlgorithm) (n : ℕ) (T : Triangulation) :
    let B := stopAtBarrier A m L
    let S := {U | (B.explore T n).Same (B.explore U n)}
    (∫⁻ U in S, ENNReal.ofReal (observable m η ((B.explore U (n + 1)).holes.map List.length))
      ∂boltzmann T.perimeter) ≤
      ∫⁻ U in S, ENNReal.ofReal (observable m η ((B.explore U n).holes.map List.length))
        ∂boltzmann T.perimeter := by
  let B := stopAtBarrier A m L
  let H := B.explore T n
  let S := {U | H.Same (B.explore U n)}
  let F (l : List ℕ) := ENNReal.ofReal (observable m η l)
  have hR : (fun U => F ((B.explore U n).holes.map List.length)) =ᵐ[
      (boltzmann T.perimeter).restrict S] fun _ => F (H.holes.map List.length) :=
    (ae_restrict_iff' (measurableSet_history B T n)).mpr
      (Filter.Eventually.of_forall fun _ hU => congrArg F (same_perimeters hU).symm)
  change (∫⁻ U in S, F ((B.explore U (n + 1)).holes.map List.length) ∂boltzmann T.perimeter) ≤ _
  rw [lintegral_congr_ae hR, lintegral_const, Measure.restrict_apply_univ]
  cases hn : B.next T H with
  | none =>
    rw [← Measure.restrict_apply_univ, ← lintegral_const]
    apply lintegral_mono_ae
    apply (ae_restrict_iff' (measurableSet_history B T n)).mpr
    refine Filter.Eventually.of_forall fun U hU => ?_
    obtain ⟨f, hf⟩ := hU
    have hnext : B.next U (B.explore U n) = none := by
      rw [B.next_eq T U H _ f (explore_reachable B T n) (explore_reachable B U n) hf, hn]
      rfl
    rw [explore_succ_of_stop B U n hnext, ← same_perimeters ⟨f, hf⟩]
  | some d =>
    have hA := stopAtBarrier_next_active hn
    obtain ⟨c, hc, hd⟩ := B.mem_hole T H d hn
    obtain ⟨P, Q, hPQ⟩ := List.append_of_mem hc
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
    have hz : 1 ≤ c.length := by omega
    obtain ⟨ho, hi⟩ := hη c.length hz (hA.1 c hc)
    rw [one_step_lintegral reachableRegions B hPQ hk hn]
    rw [mul_comm (F (H.holes.map List.length)) (boltzmann T.perimeter S)]
    have hh := stepMean_ofReal hz
      (fun l => observable m η ((P.map List.length) ++ l ++ (Q.map List.length)))
      (fun l => observable_nonneg m η _)
    rw [hh]
    have hobs := observable_mean_le hz ho hi (P.map List.length) (Q.map List.length)
    rw [show H.holes.map List.length = P.map List.length ++ c.length :: Q.map List.length by
      simp [hPQ]]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hobs) _

/-- The UIPT event of crossing the mean-volume barrier before reaching the perimeter cutoff. -/
def manySmallHoles (A : PeelingAlgorithm) (m : ℕ) (L : ℝ) : Set Triangulation :=
  {T | ∃ n : ℕ, (∀ j ≤ n, ∀ c ∈ (A.explore T j).holes, c.length < m) ∧
      L ≤ LemmaE1.remainingMean (A.explore T n)}

private lemma expectation_decreases {m : ℕ} {L η : ℝ}
    (hη : ∀ z : ℕ, 1 ≤ z → z < m →
      stepMean z (fun l => Real.exp (η * increment m z l)) ≤ 1 ∧
      markedMean z (fun l q => Real.exp (η * increment m z l) * perimeterFactor m q) ≤
        perimeterFactor m z)
    (A : PeelingAlgorithm) (n : ℕ) :
    let B := stopAtBarrier A m L
    let F (t : ℕ) (U : Triangulation) :=
      ENNReal.ofReal (observable m η ((B.explore U t).holes.map List.length))
    (∫⁻ U, F (n + 1) U ∂boltzmann 1) ≤ ∫⁻ U, F n U ∂boltzmann 1 := by
  let B := stopAtBarrier A m L
  let F (t : ℕ) (U : Triangulation) :=
    ENNReal.ofReal (observable m η ((B.explore U t).holes.map List.length))
  let I := FiniteHistory B n 1
  have hm (i : I) : MeasurableSet (historyClass i) :=
    measurableSet_history B (Quotient.out i).val n
  have hd := historyClass_pairwiseDisjoint B n 1
  have he : (boltzmann 1).restrict (⋃ i : I, historyClass i) = boltzmann 1 :=
    Measure.restrict_eq_self_of_ae_mem (ae_mem_historyClasses B n 1)
  change (∫⁻ U, F (n + 1) U ∂boltzmann 1) ≤ ∫⁻ U, F n U ∂boltzmann 1
  rw [← he, lintegral_iUnion hm hd, lintegral_iUnion hm hd]
  refine ENNReal.tsum_le_tsum fun i => ?_
  have h := observable_local_integral (L := L) hη A n (Quotient.out i).val
  simpa only [(Quotient.out i).property.2, historyClass] using h

private lemma start_potential_le {m : ℕ} (hm : 1 ≤ m) : potential m 1 ≤ potential 1 1 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hms : (1 : ℝ) ≤ √(m : ℝ) := Real.one_le_sqrt.mpr hm'
  have hg := (K1Weights.volumeWeight_pos (by decide : 1 ≤ 1)).le
  have hd : 0 ≤ K1Weights.driftWeight 1 := by unfold K1Weights.driftWeight; positivity
  unfold potential
  simp only [Nat.cast_one, one_pow, Real.sqrt_one, mul_one, div_one]
  exact add_le_add (div_le_self hg (one_le_pow₀ hm'))
    (div_le_self hd (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm') hms))

private lemma observable_ge_cycle {m : ℕ} (hm : 1 ≤ m) {η L : ℝ} (hη : 0 ≤ η)
    (l : List ℕ) (hl : ∀ z ∈ l, 1 ≤ z) (hL : L ≤ (l.map volumeWeight).sum) :
    Real.exp (η * L / (m : ℝ) ^ 2) * (l.map cycleWeight).sum ≤ observable m η l := by
  have h1 : (l.map volumeWeight).sum / (m : ℝ) ^ 2 ≤ (l.map (potential m)).sum := by
    clear hL
    induction l with
    | nil => simp
    | cons z l ih =>
      have hz := hl z List.mem_cons_self
      have hh := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      simp only [List.map_cons, List.sum_cons, add_div]
      refine add_le_add ?_ ?_
      · unfold potential K1Weights.driftWeight
        have hg := (K1Weights.volumeWeight_pos hz).le
        exact le_add_of_nonneg_right (by positivity)
      · exact hh
  have h2 : (l.map cycleWeight).sum ≤ (l.map (tiltedCycle m)).sum := by
    clear hL h1 hl
    induction l with
    | nil => simp
    | cons z l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add
        (le_mul_of_one_le_right (cycleWeight_nonneg z) (one_le_perimeterFactor m z)) ih
  have hsum : 0 ≤ (l.map cycleWeight).sum := by
    exact List.sum_nonneg fun x hx => by
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
      exact cycleWeight_nonneg q
  have h3 : η * L / (m : ℝ) ^ 2 ≤ η * (l.map (potential m)).sum := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right hL (by positivity)).trans h1) hη
  exact mul_le_mul (Real.exp_le_exp.mpr h3) h2 hsum (Real.exp_nonneg _)

/-- The many-small-holes probability decays exponentially in `L / m²`, with constants
independent of the deterministic peeling algorithm. -/
theorem uipt_manySmallHoles :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (A : PeelingAlgorithm) (μ : Measure Triangulation), IsUIPT 1 μ →
        ∀ (m : ℕ), 1 ≤ m → ∀ L : ℝ,
          μ (manySmallHoles A m L) ≤ ENNReal.ofReal (C * Real.exp (-c * L / (m : ℝ) ^ 2)) := by
  obtain ⟨η, hη, hexp⟩ := exponential_step
  let C := 2 * Real.exp (η * potential 1 1)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨η, C, hη, hC, fun A μ hμ m hm L => ?_⟩
  let B := stopAtBarrier A m L
  let P := boltzmann 1
  let f₁ := cycleWeight 1
  have hf₁ : 0 < f₁ := cycleWeight_pos le_rfl
  let E (n : ℕ) := {T | L ≤ LemmaE1.remainingMean (B.explore T n)}
  let F (t : ℕ) (T : Triangulation) :=
    ENNReal.ofReal (observable m η ((B.explore T t).holes.map List.length))
  have hcoef (n : ℕ) : MeasurableSet[B.filtration n] (E n) := by
    have hh := stronglyMeasurable_history measurableSet_history B n
      (F := fun T => LemmaE1.remainingMean (B.explore T n)) (fun T U h => by
        simpa only [LemmaE1.remainingMean, List.map_map, Function.comp_def] using
          congrArg (fun l : List ℕ => (l.map volumeWeight).sum) (same_perimeters h))
    exact hh.measurable measurableSet_Ici
  have hbase : (∫⁻ T, F 0 T ∂P) ≤ ENNReal.ofReal (C * f₁) := by
    let : IsProbabilityMeasure P := boltzmannProbability 1 le_rfl
    have hbound : ∀ᵐ T ∂P, F 0 T ≤ ENNReal.ofReal (C * f₁) := by
      filter_upwards [BoltzmannProbability.ae_finite_perimeter 1] with T ht
      apply ENNReal.ofReal_le_ofReal
      change observable m η ((WithHoles.start T.toRootedMap).holes.map List.length) ≤ C * f₁
      simp only [WithHoles.start, List.map_cons, List.map_nil, length_boundary, ht.2, observable,
        List.sum_cons, List.sum_nil, add_zero, tiltedCycle]
      unfold C f₁
      have hh := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (start_potential_le hm) hη.le)
      have hr := mul_le_mul_of_nonneg_left (perimeterFactor_le_two m 1) hf₁.le
      have hl := mul_le_mul hh hr
        (mul_nonneg hf₁.le (zero_le_one.trans (one_le_perimeterFactor m 1))) (Real.exp_nonneg _)
      linarith only [hl]
    exact (lintegral_mono_ae hbound).trans_eq (by simp)
  have hint (n : ℕ) : (∫⁻ T, F n T ∂P) ≤ ENNReal.ofReal (C * f₁) := by
    induction n with
    | zero => exact hbase
    | succ n ih => exact (expectation_decreases (L := L) (hexp m) A n).trans ih
  let a := Real.exp (η * L / (m : ℝ) ^ 2)
  have ha : 0 < a := Real.exp_pos _
  have hEn (n : ℕ) : μ (E n) ≤ ENNReal.ofReal (C * Real.exp (-η * L / (m : ℝ) ^ 2)) := by
    have hM : Measurable (fun T => ENNReal.ofReal (B.M n T)) :=
      ENNReal.continuous_ofReal.measurable.comp
        (((stronglyAdapted_M measurableSet_history B) n).mono (B.filtration.le n)).measurable
    have hlin := lintegral_M_uipt measurableSet_history uipt_history
      (fun _ => cycleWeight_pos) B 1 le_rfl μ hμ n (hcoef n)
    have hpoint : ∀ᵐ T ∂P.restrict (E n), ENNReal.ofReal a * ENNReal.ofReal (B.M n T) ≤ F n T := by
      apply (ae_restrict_iff' (hcoef n).1).mpr
      filter_upwards with T hT
      have hpos : ∀ q ∈ (B.explore T n).holes.map List.length, 1 ≤ q := by
        intro q hq
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hq
        exact List.length_pos_iff.mpr ((valid_of_reachable (explore_reachable B T n)).nonempty l hl)
      rw [← ENNReal.ofReal_mul ha.le]
      apply ENNReal.ofReal_le_ofReal
      have hh := observable_ge_cycle hm hη.le _ hpos
        (show L ≤ (((B.explore T n).holes.map List.length).map volumeWeight).sum by
          simpa only [List.map_map, Function.comp_def, E, LemmaE1.remainingMean, mem_ofPred_eq]
            using hT)
      simpa only [List.map_map, Function.comp_def, PeelingAlgorithm.M] using hh
    have hbound := lintegral_mono_ae hpoint
    rw [lintegral_const_mul _ hM, hlin] at hbound
    have hh : ENNReal.ofReal a * (ENNReal.ofReal f₁ * μ (E n)) ≤ ENNReal.ofReal (C * f₁) :=
      hbound.trans ((lintegral_mono' Measure.restrict_le_self (by rfl)).trans (hint n))
    let k := ENNReal.ofReal a * ENNReal.ofReal f₁
    have hk₀ : k ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr ha).ne'
      (ENNReal.ofReal_pos.mpr hf₁).ne'
    have hkt : k ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hneg : Real.exp (-η * L / (m : ℝ) ^ 2) = a⁻¹ := by
      have he : -η * L / (m : ℝ) ^ 2 = -(η * L / (m : ℝ) ^ 2) := by ring
      rw [he, Real.exp_neg]
    apply (ENNReal.mul_le_mul_iff_right hk₀ hkt).mp
    calc
      k * μ (E n) ≤ ENNReal.ofReal (C * f₁) := by
        simpa only [k, mul_assoc] using hh
      _ = k * ENNReal.ofReal (C * Real.exp (-η * L / (m : ℝ) ^ 2)) := by
        rw [hneg]
        unfold k
        rw [← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
  have hmono : Monotone E := by
    apply monotone_nat_of_le_succ
    intro n T hT
    have hn : B.next T (B.explore T n) = none := by
      classical
      change (if Active m L (B.explore T n) then A.next T (B.explore T n) else none) = none
      exact ite_eq_right (fun h => hT.not_gt h.2)
    show L ≤ LemmaE1.remainingMean (B.explore T (n + 1))
    rw [explore_succ_of_stop B T n hn]
    exact hT
  have hcover : manySmallHoles A m L ⊆ ⋃ j, E j := by
    intro T hT
    obtain ⟨n, hsmall, hL⟩ := hT
    let R (j : ℕ) := L ≤ LemmaE1.remainingMean (A.explore T j)
    have hex : ∃ j, R j := ⟨n, hL⟩
    classical
    let j := Nat.find hex
    have hj : j ≤ n := Nat.find_min' hex hL
    have he (k : ℕ) (hk : k ≤ j) : B.explore T k = A.explore T k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        have hkj : k < j := by omega
        have hr : ¬ R k := Nat.find_min hex hkj
        have hact : Active m L (A.explore T k) :=
          ⟨hsmall k (by omega), lt_of_not_ge hr⟩
        simp only [PeelingAlgorithm.explore, ih hkj.le]
        change (match (if Active m L (A.explore T k) then A.next T (A.explore T k)
          else none) with
          | some d => (A.explore T k).peel d
          | none => A.explore T k) = _
        rw [ite_eq_left hact]
        rfl
    apply mem_iUnion.mpr
    refine ⟨j, ?_⟩
    change L ≤ LemmaE1.remainingMean (B.explore T j)
    rw [he j le_rfl]
    exact Nat.find_spec hex
  refine (measure_mono hcover).trans ?_
  rw [hmono.measure_iUnion]
  exact iSup_le hEn

end LemmaE2
end StageB
end PlanarMapsGrowthFragmentations
