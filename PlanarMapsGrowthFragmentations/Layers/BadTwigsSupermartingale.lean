/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.BadTwigsSuperKernel
public import PlanarMapsGrowthFragmentations.Proofs.MartingaleInputs

/-!
# The bad-twig supermartingale
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace BadTwigs
namespace Super

open WithHoles PeelingD2 Proposition3Finite LocallyLargestChainNode Lemma17Node MartingaleNode Twigs

/-- The adapted version of the total bad-twig weight. -/
noncomputable def taggedProcess (A : PeelingAlgorithm) (b : ℝ) (n : ℕ) (T : Triangulation) :=
  total b (taggedHoles A b T n)

theorem taggedProcess_nonneg (A : PeelingAlgorithm) {b : ℝ} (hb : 0 ≤ b) :
    0 ≤ taggedProcess A b :=
  fun _ _ => total_nonneg hb _

theorem taggedProcess_zero (A : PeelingAlgorithm) {b : ℝ} {T : Triangulation}
    (h : b < T.perimeter) : taggedProcess A b 0 T = b * volumeWeight T.perimeter := by
  simp [taggedProcess, taggedHoles, total, taggedWeight, not_le.mpr h]

private theorem local_drift (A : PeelingAlgorithm) {b : ℝ} (hb : 0 ≤ b)
    (n : ℕ) (T : Triangulation) :
    let S := {U | (A.explore T n).Same (A.explore U n)}
    (∫⁻ U in S, ENNReal.ofReal (taggedProcess A b (n + 1) U) ∂boltzmann T.perimeter) ≤
      ∫⁻ U in S, ENNReal.ofReal (taggedProcess A b n U) ∂boltzmann T.perimeter := by
  classical
  let S := {U | (A.explore T n).Same (A.explore U n)}
  have hm := nullMeasurableSet_history T.perimeter A T n
  have he : (fun U => ENNReal.ofReal (taggedProcess A b n U)) =ᵐ[(boltzmann T.perimeter).restrict S]
      fun _ => ENNReal.ofReal (taggedProcess A b n T) :=
    (ae_restrict_iff'₀ hm).mpr
      (Filter.Eventually.of_forall fun _ ⟨_, hf⟩ =>
        congrArg (fun P => ENNReal.ofReal (total b P)) (taggedHoles_iso A b hf).symm)
  change (∫⁻ U in S, _ ∂_) ≤ ∫⁻ U in S, _ ∂_
  rw [lintegral_congr_ae he, lintegral_const, Measure.restrict_apply_univ]
  cases hn : A.next T (A.explore T n) with
  | none =>
    have hnext : (fun U => ENNReal.ofReal (taggedProcess A b (n + 1) U)) =ᵐ[
        (boltzmann T.perimeter).restrict S] fun _ => ENNReal.ofReal (taggedProcess A b n T) := by
      apply (ae_restrict_iff'₀ hm).mpr
      refine Filter.Eventually.of_forall fun U ⟨f, hf⟩ => ?_
      have hnone : A.next U (A.explore U n) = none := by
        rw [A.next_eq T U _ _ _ (explore_reachable A T n) (explore_reachable A U n) hf, hn]
        rfl
      simp only [taggedProcess, taggedHoles_stop hnone, ← taggedHoles_iso A b hf]
    rw [lintegral_congr_ae hnext, lintegral_const, Measure.restrict_apply_univ]
  | some d =>
    have hT := explore_reachable A T n
    obtain ⟨c, hc, hd⟩ := A.mem_hole T _ _ hn
    obtain ⟨L, R, hh⟩ := List.append_of_mem hc
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
    let m := c.length
    have hmpos : 1 ≤ m := Nat.zero_lt_of_lt hk
    have hp := taggedHoles_fst A b T n
    rw [hh, List.map_append, List.map_cons] at hp
    obtain ⟨P, Q, bad, ht, hP, _⟩ := split_tagged hp
    have hl := congrArg List.length hP
    simp only [List.length_map] at hl
    let K := total b P + total b Q
    have hK : 0 ≤ K := add_nonneg (total_nonneg hb _) (total_nonneg hb _)
    let G (q : List ℕ) := ENNReal.ofReal
      (K + total b (replacement b bad (replacementBlock L.length R.length q)))
    have hG : (fun U => ENNReal.ofReal (taggedProcess A b (n + 1) U)) =ᵐ[
        (boltzmann T.perimeter).restrict S]
        fun U => G ((A.explore U (n + 1)).holes.map List.length) := by
      apply (ae_restrict_iff'₀ hm).mpr
      refine Filter.Eventually.of_forall fun U ⟨f, hf⟩ => ?_
      have hnext : A.next U (A.explore U n) = some (across f c[k]) := by
        rw [A.next_eq T U _ _ _ hT (explore_reachable A U n) hf, hn]
        rfl
      have hh' : (A.explore U n).holes =
          L.map (List.map (across f)) ++ c.map (across f) :: R.map (List.map (across f)) := by
        rw [hf.holes, hh, List.map_append, List.map_cons]
      let B := peelHole (across f c[k]) (after (across f c[k]) (c.map (across f)))
      obtain ⟨S', hS'⟩ := reachableRegions U _ (explore_reachable A U n)
      have hd' := List.mem_map_of_mem (f := across f) (List.getElem_mem hk)
      have hholes : (A.explore U (n + 1)).holes =
          L.map (List.map (across f)) ++ B ++ R.map (List.map (across f)) := by
        rw [explore_succ_some hnext, peel_holes_append hS' hh' hd']
      have hblock := replacementBlock_append ((L.map (List.map (across f))).map List.length)
        (B.map List.length) ((R.map (List.map (across f))).map List.length)
      simp only [List.length_map] at hblock
      change ENNReal.ofReal (taggedProcess A b (n + 1) U) = _
      dsimp only [G]
      rw [taggedProcess, taggedHoles_step hh' hd' hnext ((taggedHoles_iso A b hf).symm.trans ht)
        (by simpa only [List.length_map] using hl), hholes, List.map_append, List.map_append,
        hblock, total_append, total_append]
      congr 1
      unfold K
      ac_rfl
    rw [lintegral_congr_ae hG, one_step_lintegral reachableRegions A hh hk hn G]
    have htotal :
        (∑' e : {e // Admissible m e}, ENNReal.ofReal (eventWeight m e.val)) = 1 := by
      have h := one_step_conditional reachableRegions A hh hk hn (fun _ => 1)
      dsimp only at h
      rw [lintegral_const, Measure.restrict_apply_univ, one_mul,
        ENNReal.div_self (boltzmann_history_pos reachableRegions A T n).ne'
          (by
            let := boltzmannProbability _ T.perimeter_pos
            exact measure_ne_top _ _)] at h
      simpa only [mul_one] using h.symm
    have hCost (e : {e // Admissible m e}) :
        G (L.map List.length ++ replacementPerimeters m e.val ++ R.map List.length) =
          ENNReal.ofReal K +
            ENNReal.ofReal (total b (replacement b bad (replacementPerimeters m e.val))) := by
      have hblock := replacementBlock_append (L.map List.length)
        (replacementPerimeters m e.val) (R.map List.length)
      simp only [List.length_map] at hblock
      dsimp only [G]
      rw [hblock, ENNReal.ofReal_add hK (total_nonneg hb _)]
    change boltzmann T.perimeter S * (∑' e : {e // Admissible m e},
      ENNReal.ofReal (eventWeight m e.val) *
        G (L.map List.length ++ replacementPerimeters m e.val ++ R.map List.length)) ≤ _
    simp only [hCost, mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, htotal, one_mul]
    rw [mul_comm (ENNReal.ofReal (taggedProcess A b n T))]
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ zero_le
    refine (add_le_add_right (replacement_mean_le hb bad hmpos) _).trans ?_
    rw [← ENNReal.ofReal_add hK (taggedWeight_nonneg hb _)]
    apply ENNReal.ofReal_le_ofReal
    simp only [taggedProcess, ht, total_append, K]
    have hc' : total b ((m, bad) :: Q) = taggedWeight b (m, bad) + total b Q := rfl
    rw [hc', add_assoc, add_comm (total b Q) (taggedWeight b (m, bad))]

private theorem setLIntegral_le_of_history (A : PeelingAlgorithm) (n p : ℕ)
    (F G : Triangulation → ℝ≥0∞)
    (h : ∀ T : Triangulation, Finite T.Dart → T.perimeter = p →
      let S := {U | (A.explore T n).Same (A.explore U n)}
      (∫⁻ U in S, F U ∂boltzmann p) ≤ ∫⁻ U in S, G U ∂boltzmann p)
    {S : Set Triangulation} (hS : MeasurableSet[A.filtration n] S) :
    (∫⁻ U in S, F U ∂boltzmann p) ≤ ∫⁻ U in S, G U ∂boltzmann p := by
  let D := {x : FiniteHistory A n p // (Quotient.out x).val ∈ S}
  have he : S =ᵐ[boltzmann p] ⋃ x : D, historyClass x.val := by
    filter_upwards [ae_mem_historyClasses A n p] with T ht
    apply propext
    constructor
    · intro hTS
      obtain ⟨x, hx⟩ := Set.mem_iUnion.mp ht
      exact Set.mem_iUnion.mpr ⟨⟨x, (mem_of_history A hS hx).mpr hTS⟩, hx⟩
    · intro hTS
      obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hTS
      exact (mem_of_history A hS hx).mp x.property
  have hm (x : D) : NullMeasurableSet (historyClass x.val) (boltzmann p) :=
    nullMeasurableSet_history p A (Quotient.out x.val).val n
  have hd : Pairwise (fun x y : D => AEDisjoint (boltzmann p)
      (historyClass x.val) (historyClass y.val)) :=
    fun _ _ hxy => (historyClass_pairwiseDisjoint A n p (fun e => hxy (Subtype.ext e))).aedisjoint
  rw [Measure.restrict_congr_set he, lintegral_iUnion₀ hm hd, lintegral_iUnion₀ hm hd]
  exact ENNReal.tsum_le_tsum fun x =>
    h _ (Quotient.out x.val).property.1 (Quotient.out x.val).property.2

/-- The total tagged weight is a supermartingale in the exploration filtration. -/
theorem taggedProcess_supermartingale (A : PeelingAlgorithm) {p : ℕ} (hp : 1 ≤ p)
    {b : ℝ} (hb : 0 ≤ b) (hbp : b < p) :
    Supermartingale (taggedProcess A b) A.filtration (boltzmann p) := by
  let := boltzmannProbability p hp
  let F := taggedProcess A b
  have hF : StronglyAdapted A.filtration F := fun n =>
    stronglyMeasurable_history measurableSet_history A n fun _ _ ⟨_, hf⟩ =>
      congrArg (total b) (taggedHoles_iso A b hf)
  have hn (n : ℕ) : AEStronglyMeasurable (F n) (boltzmann p) :=
    ((hF n).mono (A.filtration.le n)).aestronglyMeasurable
  have hpos : ∀ n T, 0 ≤ F n T := taggedProcess_nonneg A hb
  have hnorm (n : ℕ) (T : Triangulation) : ‖F n T‖ₑ = ENNReal.ofReal (F n T) := by
    rw [← ofReal_norm, Real.norm_of_nonneg (hpos n T)]
  have he (n : ℕ) {S : Set Triangulation} (hS : MeasurableSet[A.filtration n] S) :
      (∫⁻ U in S, ENNReal.ofReal (F (n + 1) U) ∂boltzmann p) ≤
        ∫⁻ U in S, ENNReal.ofReal (F n U) ∂boltzmann p :=
    setLIntegral_le_of_history A n p _ _ (fun T _ hT => by
      simpa only [hT] using local_drift A hb n T) hS
  have hi (n : ℕ) : Integrable (F n) (boltzmann p) := by
    induction n with
    | zero =>
      apply (integrable_const (b * volumeWeight p)).congr
      filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T hT
      exact (taggedProcess_zero A (hT.2 ▸ hbp) ▸ congrArg (fun q => b * volumeWeight q) hT.2).symm
    | succ n ih =>
      refine ⟨hn _, ?_⟩
      have hh := ih.hasFiniteIntegral
      unfold HasFiniteIntegral at hh ⊢
      simp only [hnorm] at hh ⊢
      have hwhole := he n (MeasurableSet.univ : MeasurableSet[A.filtration n] Set.univ)
      simp only [Measure.restrict_univ] at hwhole
      exact hwhole.trans_lt hh
  apply supermartingale_of_setIntegral_succ_le hF hi
  intro n S hS
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (hpos (n + 1)))
      ((hn (n + 1)).mono_measure Measure.restrict_le_self),
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (hpos n))
      ((hn n).mono_measure Measure.restrict_le_self)]
  apply ENNReal.toReal_mono _ (he n hS)
  have hh := ((hi n).mono_measure (Measure.restrict_le_self (s := S))).hasFiniteIntegral
  simpa only [HasFiniteIntegral, hnorm, lt_top_iff_ne_top] using hh

end Super
end BadTwigs
end PlanarMapsGrowthFragmentations
