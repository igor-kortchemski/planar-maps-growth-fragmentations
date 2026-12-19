/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.ConditionalProbability
public import PlanarMapsGrowthFragmentations.StageB.LemmaE1History
public import PlanarMapsGrowthFragmentations.StageB.Lemma24
public import PlanarMapsGrowthFragmentations.Results.Corollary4
public import PlanarMapsGrowthFragmentations.Results.Proposition7
public import PlanarMapsGrowthFragmentations.Proofs.Corollary8

/-!
# Absolute continuity before a small-mean stopping line

The sum of the Boltzmann means of the holes controls the local probability of completing a
history to a given exact volume. The cycle-martingale density then compares that mass to the UIPT.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace StageB
namespace LemmaE1

open MartingaleNode PeelingD2 Proposition3Finite

/-- The expected number of inner vertices in the unexplored fillings. -/
noncomputable def remainingMean {T : RootedMap} (H : WithHoles T) : ℝ :=
  (H.holes.map fun c => volumeWeight c.length).sum

private theorem remainingMean_eq {T U : RootedMap} {H : WithHoles T} {J : WithHoles U}
    (h : H.Same J) : remainingMean H = remainingMean J := by
  simpa only [remainingMean, List.map_map, Function.comp_def] using
    congrArg (fun l : List ℕ => (l.map volumeWeight).sum) (same_perimeters h)

/-- The finite stopping histories with discovered volume at most half the target and with
small mean remaining volume. -/
def smallMeanLine (A : PeelingAlgorithm) (τ : Triangulation → WithTop ℕ) (n : ℕ) (γ : ℝ) :
    Set Triangulation :=
  {T | τ T ≠ ⊤ ∧ 2 * (A.exploreAt T (τ T)).innerVertices ≤ n ∧
    remainingMean (A.exploreAt T (τ T)) ≤ γ * n}

private theorem history_cycle_density (A : PeelingAlgorithm) (t : ℕ) (T : Triangulation)
    (μ : Measure Triangulation) (hμ : IsUIPT 1 μ) :
    let S := {U | (A.explore T t).Same (A.explore U t)}
    boltzmann 1 S * ENNReal.ofReal (A.M t T) = ENNReal.ofReal (cycleWeight 1) * μ S := by
  let S := {U | (A.explore T t).Same (A.explore U t)}
  have hm := measurableSet_filtration_history measurableSet_history A t T
  have he : (fun U => ENNReal.ofReal (A.M t U)) =ᵐ[(boltzmann 1).restrict S]
      fun _ => ENNReal.ofReal (A.M t T) :=
    (ae_restrict_iff' (measurableSet_history A T t)).mpr
      (Filter.Eventually.of_forall fun _ hU => congrArg ENNReal.ofReal (M_eq A hU).symm)
  have h := lintegral_M_uipt measurableSet_history uipt_history
    (fun _ => cycleWeight_pos) A 1 le_rfl μ hμ t hm
  change (∫⁻ U in S, ENNReal.ofReal (A.M t U) ∂boltzmann 1) = _ at h
  rw [lintegral_congr_ae he, lintegral_const, Measure.restrict_apply_univ] at h
  simpa only [mul_comm (ENNReal.ofReal (A.M t T))] using h

/-- Before the discovered volume or the mean filling volume is large, the stopped history under
exact-volume conditioning is dominated by a universal multiple of its UIPT law. -/
theorem cond_smallMeanLine_le :
    ∃ γ K : ℝ, 0 < γ ∧ 0 < K ∧
      ∀ (A : PeelingAlgorithm) (μ : Measure Triangulation) (_hμ : IsUIPT 1 μ)
        (τ : Triangulation → WithTop ℕ) (hτ : IsStoppingTime A.filtration τ)
        (n : ℕ) (_hn : 1 ≤ n) (S : Set Triangulation)
        (_hS : MeasurableSet[hτ.measurableSpace] S),
        (ProbabilityTheory.cond (boltzmann 1) (exactVolume 1 n)) (S ∩ smallMeanLine A τ n γ) ≤
          ENNReal.ofReal K * μ S := by
  classical
  obtain ⟨B₁, B₂, hB₁, hB₂, hB⟩ := localDeviation_innerVolumeLaw
  obtain ⟨c, hc, hlower⟩ := volumeProbability_lower
  let γ := 1 / (2 * B₁)
  let W := (1 / 2 : ℝ) ^ (-(5 / 2 : ℝ))
  have hW : 0 < W := by dsimp [W]; positivity
  let K := B₂ * W / c
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨γ, K, by dsimp [γ]; positivity, hK, ?_⟩
  intro A μ hμ τ hτ n hn S hS
  let P := boltzmann 1
  let Z := exactVolume 1 n
  let f₁ := cycleWeight 1
  have hf₁ : 0 < f₁ := cycleWeight_pos le_rfl
  have hπ : c * f₁ * (n : ℝ) ^ (-(5 / 2 : ℝ)) ≤ volumeProbability n 1 :=
    hlower n 1 le_rfl (by simpa using hn)
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hZ : P Z = ENNReal.ofReal (volumeProbability n 1) := boltzmann_volume_eq n 1 le_rfl
  have hZ₀ : P Z ≠ 0 := by
    rw [hZ]
    exact (ENNReal.ofReal_pos.mpr ((by positivity : 0 < c * f₁ * (n : ℝ) ^
      (-(5 / 2 : ℝ))).trans_le hπ)).ne'
  let Kπ := ENNReal.ofReal K * P Z
  have hcoefficient :
      ENNReal.ofReal (B₂ * W * (n : ℝ) ^ (-(5 / 2 : ℝ))) * ENNReal.ofReal f₁ ≤ Kπ := by
    unfold Kπ
    rw [← ENNReal.ofReal_mul (by positivity), hZ, ← ENNReal.ofReal_mul hK.le]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = K * (c * f₁ * (n : ℝ) ^ (-(5 / 2 : ℝ))) := by dsimp [K]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hπ hK.le
  let D (t : ℕ) := S ∩ {U | τ U = (t : WithTop ℕ)}
  have hD (t : ℕ) : MeasurableSet[A.filtration t] (D t) :=
    (hτ.measurableSet_inter_eq_iff S t).mp
      (hS.inter (hτ.measurableSet_eq_of_countable' t))
  let good (t : ℕ) : Set Triangulation := {U | 2 * (A.explore U t).innerVertices ≤ n ∧
    remainingMean (A.explore U t) ≤ γ * n}
  have good_same {t : ℕ} {T U : Triangulation}
      (h : (A.explore T t).Same (A.explore U t)) : T ∈ good t ↔ U ∈ good t := by
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [same_innerVertices reachableRegions (explore_reachable A T t)
      (explore_reachable A U t) h, remainingMean_eq h]
  have hclass (t : ℕ) (T : Triangulation) (hT : T.perimeter = 1) (hg : T ∈ good t) :
      let E := {U | (A.explore T t).Same (A.explore U t)}
      P (E ∩ Z) ≤ Kπ * μ E := by
    let H := A.explore T t
    let E := {U | H.Same (A.explore U t)}
    let ℓ (i : Fin H.holes.length) := H.holes[i].length
    let k := n - H.innerVertices
    have gh : 2 * H.innerVertices ≤ n ∧ remainingMean H ≤ γ * n := hg
    have hpos (i : Fin H.holes.length) : 1 ≤ ℓ i :=
      List.length_pos_iff.mpr ((valid_of_reachable (explore_reachable A T t)).nonempty _
        (List.getElem_mem i.isLt))
    have hkn : n ≤ 2 * k := by omega
    have hk : 1 ≤ k := by omega
    have hkv : (n : ℝ) / 2 ≤ k := by
      have hh : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hkn
      linarith
    have hg' : remainingMean H = ∑ i, volumeWeight (ℓ i) := by
      change ((H.holes.map fun c => volumeWeight c.length).sum) = _
      conv_lhs => rw [← List.ofFn_getElem (xs := H.holes), List.map_ofFn, List.sum_ofFn]
      rfl
    have hM : A.M t T = ∑ i, cycleWeight (ℓ i) := by
      change ((H.holes.map fun c => cycleWeight c.length).sum) = _
      conv_lhs => rw [← List.ofFn_getElem (xs := H.holes), List.map_ofFn, List.sum_ofFn]
      rfl
    have hmean : B₁ * (∑ i, volumeWeight (ℓ i)) ≤ k := by
      rw [← hg']
      calc
        _ ≤ B₁ * (γ * n) := mul_le_mul_of_nonneg_left gh.2 hB₁.le
        _ = (n : ℝ) / 2 := by dsimp [γ]; field_simp
        _ ≤ _ := hkv
    have hpow : (k : ℝ) ^ (-(5 / 2 : ℝ)) ≤ W * (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
      have hr : (0 : ℝ) < (n : ℝ) / 2 := by positivity
      have h := Real.rpow_le_rpow_of_nonpos hr hkv (by norm_num : -(5 / 2 : ℝ) ≤ 0)
      rw [show (n : ℝ) / 2 = (1 / 2 : ℝ) * n by ring,
        Real.mul_rpow (by norm_num) hn₀.le] at h
      exact h
    have hnonneg : 0 ≤ A.M t T := (proposition7 A 1 le_rfl).1 t T
    have hbound :
        (Measure.pi (fun i => innerVolumeLaw (ℓ i))) {y | ∑ i, y i = k} ≤
          ENNReal.ofReal (B₂ * W * (n : ℝ) ^ (-(5 / 2 : ℝ))) *
            ENNReal.ofReal (A.M t T) := by
      refine (hB ℓ hpos k hk hmean).trans ?_
      rw [← hM, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (B₂ * A.M t T) * (W * (n : ℝ) ^ (-(5 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = _ := by ring
    have he := boltzmann_history_exactVolume A t T n (by omega : H.innerVertices ≤ n)
    rw [hT] at he
    change P (E ∩ Z) ≤ _
    change P (E ∩ Z) = P E * (Measure.pi (fun i => innerVolumeLaw (ℓ i)))
      {y | ∑ i, y i = k} at he
    calc
      P (E ∩ Z) ≤ P E * (ENNReal.ofReal (B₂ * W * (n : ℝ) ^ (-(5 / 2 : ℝ))) *
          ENNReal.ofReal (A.M t T)) := by rw [he]; gcongr
      _ = (ENNReal.ofReal (B₂ * W * (n : ℝ) ^ (-(5 / 2 : ℝ))) *
          ENNReal.ofReal f₁) * μ E := by
        rw [← mul_assoc, mul_comm (P E), mul_assoc,
          history_cycle_density A t T μ hμ, ← mul_assoc]
      _ ≤ _ := by gcongr
  have hslice (t : ℕ) : P ((D t ∩ good t) ∩ Z) ≤ Kπ * μ (D t) := by
    let J := {x : FiniteHistory A t 1 // (Quotient.out x).val ∈ D t ∩ good t}
    have hsubset (j : J) : historyClass j.val ⊆ D t ∩ good t := by
      intro U hU
      exact ⟨(mem_of_history A (hD t) hU).mp j.property.1,
        (good_same hU).mp j.property.2⟩
    have hcover : ((D t ∩ good t) ∩ Z) =ᵐ[P] ⋃ j : J, historyClass j.val ∩ Z := by
      filter_upwards [ae_mem_historyClasses A t 1] with U hU
      apply propext
      constructor
      · intro h
        obtain ⟨x, hx⟩ := mem_iUnion.mp hU
        let j : J := ⟨x, (mem_of_history A (hD t) hx).mpr h.1.1, (good_same hx).mpr h.1.2⟩
        exact mem_iUnion.mpr ⟨j, hx, h.2⟩
      · intro h
        obtain ⟨j, hj⟩ := mem_iUnion.mp h
        exact ⟨hsubset j hj.1, hj.2⟩
    have hd : Pairwise (fun i j : J => Disjoint (historyClass i.val) (historyClass j.val)) :=
      fun _ _ h => historyClass_pairwiseDisjoint A t 1 (fun e => h (Subtype.ext e))
    have hm (j : J) : MeasurableSet (historyClass j.val) :=
      measurableSet_history A (Quotient.out j.val).val t
    calc
      _ ≤ ∑' j : J, P (historyClass j.val ∩ Z) :=
        (measure_congr hcover).le.trans (measure_iUnion_le _)
      _ ≤ ∑' j : J, Kπ * μ (historyClass j.val) :=
        ENNReal.tsum_le_tsum fun j =>
          hclass t (Quotient.out j.val).val (Quotient.out j.val).property.2 j.property.2
      _ = Kπ * μ (⋃ j : J, historyClass j.val) := by
        rw [measure_iUnion hd hm, ENNReal.tsum_mul_left]
      _ ≤ _ := by
        gcongr
        exact iUnion_subset fun j => (hsubset j).trans inter_subset_left
  have hdisj : Pairwise (fun t u => Disjoint (D t) (D u)) := by
    intro t u htu
    apply Set.disjoint_left.mpr
    intro U ht hu
    exact htu (WithTop.coe_injective (ht.2.symm.trans hu.2))
  have hcover : Z ∩ (S ∩ smallMeanLine A τ n γ) ⊆ ⋃ t, (D t ∩ good t) ∩ Z := by
    rintro U ⟨hZ, hS, hτU, hg₁, hg₂⟩
    lift τ U to ℕ using hτU with t ht
    exact mem_iUnion.mpr ⟨t, ⟨⟨hS, ht.symm⟩, hg₁, hg₂⟩, hZ⟩
  have hbound : P (Z ∩ (S ∩ smallMeanLine A τ n γ)) ≤ Kπ * μ S := by
    calc
      _ ≤ ∑' t, P ((D t ∩ good t) ∩ Z) := (measure_mono hcover).trans (measure_iUnion_le _)
      _ ≤ ∑' t, Kπ * μ (D t) := ENNReal.tsum_le_tsum hslice
      _ = Kπ * μ (⋃ t, D t) := by
        rw [measure_iUnion hdisj (fun t => (hD t).1), ENNReal.tsum_mul_left]
      _ ≤ _ := by gcongr; exact iUnion_subset fun _ => inter_subset_left
  rw [cond_apply (measurableSet_exactVolume 1 n)]
  change (P Z)⁻¹ * P (Z ∩ (S ∩ smallMeanLine A τ n γ)) ≤ _
  refine (mul_le_mul_right hbound _).trans_eq ?_
  have hZ_top : P Z ≠ ∞ := by rw [hZ]; exact ENNReal.ofReal_ne_top
  unfold Kπ
  calc
    (P Z)⁻¹ * (ENNReal.ofReal K * P Z * μ S) =
        ((P Z)⁻¹ * P Z) * (ENNReal.ofReal K * μ S) := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel hZ₀ hZ_top, one_mul]

/-- Conditioning the monogon on a positive exact inner volume gives the uniform law
used in Proposition 23. -/
theorem cond_exactVolume_eq_uniformLaw {n : ℕ} (hn : 1 ≤ n) :
    ProbabilityTheory.cond (boltzmann 1) (exactVolume 1 n) = uniformLaw n 1 := by
  obtain ⟨c, hc, h⟩ := volumeProbability_lower
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hf := cycleWeight_pos (by decide : 1 ≤ 1)
  have hp : 0 < volumeProbability n 1 :=
    (by positivity : 0 < c * cycleWeight 1 * (n : ℝ) ^ (-(5 / 2 : ℝ))).trans_le
      (h n 1 le_rfl (by simpa using hn))
  have hr : (boltzmann 1).restrict (exactVolume 1 n) =
      ENNReal.ofReal (volumeProbability n 1) • uniformLaw n 1 :=
    Lemma24.boltzmann_restrict_exactVolume n 1 le_rfl
  rw [ProbabilityTheory.cond, hr,
    show boltzmann 1 (exactVolume 1 n) = _ from boltzmann_volume_eq n 1 le_rfl,
    smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    one_smul]

/-- The stopped absolute-continuity bound in the uniform monogon law. -/
theorem uniformLaw_smallMeanLine_le :
    ∃ γ K : ℝ, 0 < γ ∧ 0 < K ∧
      ∀ (A : PeelingAlgorithm) (μ : Measure Triangulation) (_hμ : IsUIPT 1 μ)
        (τ : Triangulation → WithTop ℕ) (hτ : IsStoppingTime A.filtration τ)
        (n : ℕ) (_hn : 1 ≤ n) (S : Set Triangulation)
        (_hS : MeasurableSet[hτ.measurableSpace] S),
        uniformLaw n 1 (S ∩ smallMeanLine A τ n γ) ≤ ENNReal.ofReal K * μ S := by
  obtain ⟨γ, K, hγ, hK, h⟩ := cond_smallMeanLine_le
  refine ⟨γ, K, hγ, hK, fun A μ hμ τ hτ n hn S hS => ?_⟩
  rw [← cond_exactVolume_eq_uniformLaw hn]
  exact h A μ hμ τ hτ n hn S hS

end LemmaE1
end StageB
end PlanarMapsGrowthFragmentations
