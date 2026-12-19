/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaGSpinePeeling
public import PlanarMapsGrowthFragmentations.StageB.LemmaGPeeling
public import PlanarMapsGrowthFragmentations.Layers.HeightAfterStop
public import PlanarMapsGrowthFragmentations.Layers.CostHeight
public import PlanarMapsGrowthFragmentations.Proofs.Corollary8

/-!
# The UIPT estimate for layer completion before a large hole
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace StageB.LemmaG

open PeelingAlgorithm WithHoles PeelingD2 MartingaleNode Lemma25Node Proposition3Finite

private def highCost (A : PeelingAlgorithm) (n : ℕ) (r : ℝ) : Set Triangulation :=
  {T | ∀ q ∈ A.costPairs T n, r ≤ q.2}

private theorem highCost_measurable (A : PeelingAlgorithm) (n : ℕ) (r : ℝ) :
    MeasurableSet[A.filtration n] (highCost A n r) := by
  have h (T U : Triangulation) (hTU : (A.explore T n).Same (A.explore U n)) :
      T ∈ highCost A n r ↔ U ∈ highCost A n r := by
    change (∀ q ∈ A.costPairs T n, r ≤ q.2) ↔ (∀ q ∈ A.costPairs U n, r ≤ q.2)
    rw [costPairs_eq_of_same reachableRegions hTU]
  refine ⟨?_, fun T U hs => h T U (hs n le_rfl)⟩
  obtain ⟨I, hI, R, hR⟩ := eq_iUnion_history A n (highCost A n r) h
  rw [hR]
  exact MeasurableSet.iUnion fun i => measurableSet_history A (R i) n

private theorem costTotal_ge_on_highCost {A : PeelingAlgorithm} {rate r : ℝ} (hrate : 0 ≤ rate)
    {V : ℕ → ℝ} (hV : ∀ z, 1 ≤ z → 1 ≤ V z) {n : ℕ} {T : Triangulation}
    (hT : T ∈ highCost A n r) :
    ENNReal.ofReal (Real.exp (rate * r)) * ENNReal.ofReal (A.M n T) ≤ costTotal A rate V n T := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, costTotal]
  apply ENNReal.ofReal_le_ofReal
  have hM : A.M n T = ((A.costPairs T n).map (fun q => cycleWeight q.1)).sum := by
    unfold M
    rw [show ((A.explore T n).holes.map fun c => cycleWeight c.length) =
      (((A.explore T n).holes.map List.length).map cycleWeight) by simp [List.map_map],
      ← costPairs_map_fst, List.map_map]
    rfl
  rw [hM, ← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro q hq
  have hf := (cycleWeight_pos (costPairs_pos hq).1).le
  have hcost : r ≤ q.2 := hT q hq
  have hineq : Real.exp (rate * r) ≤ Real.exp (rate * q.2) * V q.1 := by
    calc
      _ ≤ Real.exp (rate * q.2) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcost hrate)
      _ ≤ _ := le_mul_of_one_le_right (Real.exp_pos _).le (hV _ (costPairs_pos hq).1)
  change Real.exp (rate * r) * cycleWeight q.1 ≤ costWeight rate V q
  rw [mul_comm (Real.exp (rate * r))]
  exact mul_le_mul_of_nonneg_left hineq hf

private theorem highCost_uipt_le {m : ℕ} (hm : 1 ≤ m) (a : ℝ) (ha : 0 < a)
    (h : ∃ V : ℕ → ℝ, (∀ z : ℕ, 1 ≤ z → 1 ≤ V z ∧ V z ≤ 2) ∧
      ∀ z : ℕ, 1 ≤ z → z < m →
        spineStep (fun y => Real.exp (a / √(m : ℝ) * stepCost z y) * V y) z ≤ V z) :
    ∀ (A : PeelingAlgorithm),
      (∀ T j, ∀ d ∈ (A.next T (A.explore T j)).toList, ∀ c ∈ (A.explore T j).holes,
        d ∈ c → c.length < m) →
      ∀ (μ : Measure Triangulation), IsUIPT 1 μ → ∀ (n r : ℕ),
        μ (highCost A n r) ≤ ENNReal.ofReal (2 * Real.exp (-(a / √(m : ℝ)) * r)) := by
  obtain ⟨V, hV, hs⟩ := h
  let rate := a / √(m : ℝ)
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
  have hrate : 0 ≤ rate := by dsimp [rate]; positivity
  intro A hA μ hμ n r
  let S := highCost A n r
  let f := ENNReal.ofReal (cycleWeight 1)
  let e := ENNReal.ofReal (Real.exp (rate * r))
  have hf := cycleWeight_pos (m := 1) le_rfl
  have hfi : f⁻¹ * f = 1 := ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr hf).ne' ENNReal.ofReal_ne_top
  have hei : e⁻¹ * e = 1 := ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top
  have hb : ∫⁻ T, costTotal A rate V n T ∂boltzmann 1 ≤ f * ENNReal.ofReal 2 := by
    refine (costTotal_integral_le A (fun z hz => (hV z hz).1) hs hA 1 le_rfl n).trans ?_
    rw [ENNReal.ofReal_mul hf.le]
    gcongr
    exact (hV 1 le_rfl).2
  have hmeasure : e * (f * μ S) ≤ f * ENNReal.ofReal 2 := by
    rw [← lintegral_M_uipt measurableSet_history uipt_history (fun _ => cycleWeight_pos)
      A 1 le_rfl μ hμ n (highCost_measurable A n r),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (lintegral_mono_ae ?_).trans ((lintegral_mono' Measure.restrict_le_self le_rfl).trans hb)
    apply (ae_restrict_iff' ((A.filtration.le _) _ (highCost_measurable A n r))).mpr
    exact Filter.Eventually.of_forall fun T hT => costTotal_ge_on_highCost hrate
      (fun z hz => (hV z hz).1) hT
  calc
    μ S = f⁻¹ * (e⁻¹ * (e * (f * μ S))) := by
      rw [← mul_assoc e⁻¹, hei, one_mul, ← mul_assoc, hfi, one_mul]
    _ ≤ f⁻¹ * (e⁻¹ * (f * ENNReal.ofReal 2)) := by gcongr
    _ = ENNReal.ofReal (2 * Real.exp (-(a / √(m : ℝ)) * r)) := by
      rw [mul_left_comm f⁻¹ e⁻¹, ← mul_assoc f⁻¹, hfi, one_mul]
      dsimp [e, rate]
      rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, ← ENNReal.ofReal_mul]
      · rw [mul_comm, neg_mul]
      · positivity

/-- The layer stopping condition holds, and no hole has yet reached the perimeter cutoff. -/
def layerCase (A : PeelingAlgorithm) (r m : ℕ) (L : ℝ) : Set Triangulation :=
  {T | ∃ k : ℕ, stoppingLine A r m L T = k ∧
    (∀ c ∈ (A.explore T k).holes, c.length < m) ∧
    ∀ c ∈ (A.explore T k).holes, ∀ e ∈ c, r ≤ T.height (T.origin e)}

private noncomputable def capPeeling (A : PeelingAlgorithm) (m : ℕ) : PeelingAlgorithm := by
  classical
  refine ⟨fun T H => if ∀ c ∈ H.holes, c.length < m then A.next T H else none, ?_, ?_⟩
  · intro T H d hd
    split at hd
    · exact A.mem_hole T H d hd
    · contradiction
  · intro T U H J f hH hJ hf
    have hlen := same_perimeters (show H.Same J from ⟨f, hf⟩)
    have he : (∀ c ∈ H.holes, c.length < m) ↔ ∀ c ∈ J.holes, c.length < m := by
      simpa only [List.forall_mem_map] using
        (show (∀ p ∈ H.holes.map List.length, p < m) ↔
            (∀ p ∈ J.holes.map List.length, p < m) by rw [hlen])
    by_cases h : ∀ c ∈ H.holes, c.length < m
    · rw [ite_eq_left h, ite_eq_left (he.mp h)]
      exact A.next_eq T U H J f hH hJ hf
    · rw [ite_eq_right h, ite_eq_right (he.not.mp h)]
      rfl

private theorem capPeeling_small (A : PeelingAlgorithm) (m : ℕ) (T : Triangulation) (j : ℕ) :
    ∀ d ∈ ((capPeeling A m).next T ((capPeeling A m).explore T j)).toList,
      ∀ c ∈ ((capPeeling A m).explore T j).holes, d ∈ c → c.length < m := by
  intro d hd
  unfold capPeeling at hd
  dsimp only at hd
  split at hd
  · rename_i hsmall
    exact fun c hc _ => hsmall c hc
  · simp at hd

private theorem originLevel_eq_height {A : PeelingAlgorithm} (hA : A.IsLayers)
    (T : Triangulation) {j : ℕ} {c : List T.Dart} (hc : c ∈ (A.explore T j).holes)
    {d : T.Dart} (hd : d ∈ c) : originLevel (A.explore T j) d = T.height (T.origin d) :=
  (layersState_explore reachableRegions hA T j).originLevel_eq
    ((valid_of_reachable (explore_reachable A T j)).right_side _ hc _ hd)

private theorem layerCase_highCost {A : PeelingAlgorithm} (hA : A.IsLayers) {T : Triangulation}
    {k n r m : ℕ} {L : ℝ} (hk : k ≤ n) (hτ : stoppingLine A r m L T = k)
    (hsmall : ∀ c ∈ (A.explore T k).holes, c.length < m)
    (hr : ∀ c ∈ (A.explore T k).holes, ∀ d ∈ c, r ≤ T.height (T.origin d)) :
    T ∈ highCost (capPeeling (Corollary27Proof.stopAtLayer A r) m) n r := by
  classical
  let B := capPeeling (Corollary27Proof.stopAtLayer A r) m
  obtain ⟨j, hj, hbefore, _⟩ := stoppingLine_cases hA T r m L
  have hjk : j = k := WithTop.coe_injective (hj.symm.trans hτ)
  subst j
  have hprefix (j : ℕ) (hj : j ≤ k) :
      B.explore T j = A.explore T j ∧ B.costHoles T j = A.costHoles T j := by
    induction j with
    | zero => exact ⟨rfl, rfl⟩
    | succ j ih =>
      obtain ⟨hs, hc⟩ := ih (Nat.le_of_succ_le hj)
      have hno := hbefore j hj
      have hs' (c) (hc' : c ∈ (A.explore T j).holes) : c.length < m :=
        lt_of_not_ge fun h => hno (Or.inr (Or.inl ⟨c, hc', h⟩))
      have hr' : ¬ ∀ c ∈ (A.explore T j).holes, ∀ d ∈ c, r ≤ originLevel (A.explore T j) d :=
        fun h => hno (Or.inl fun c hc d hd => originLevel_eq_height hA T hc hd ▸ h c hc d hd)
      have he : B.next T (B.explore T j) = A.next T (A.explore T j) := by
        rw [hs]
        change (if ∀ c ∈ (A.explore T j).holes, c.length < m then
          (Corollary27Proof.stopAtLayer A r).next T (A.explore T j) else none) = _
        rw [ite_eq_left hs']
        unfold Corollary27Proof.stopAtLayer
        dsimp only
        rw [ite_eq_right hr']
      exact ⟨by rw [explore, explore, he, hs], by rw [costHoles, costHoles, he, hc]⟩
  have hstop : B.next T (B.explore T k) = none := by
    rw [(hprefix k le_rfl).1]
    change (if ∀ c ∈ (A.explore T k).holes, c.length < m then
      (Corollary27Proof.stopAtLayer A r).next T (A.explore T k) else none) = _
    rw [ite_eq_left hsmall]
    unfold Corollary27Proof.stopAtLayer
    dsimp only
    rw [ite_eq_left (show ∀ c ∈ (A.explore T k).holes, ∀ d ∈ c,
      r ≤ originLevel (A.explore T k) d from fun c hc d hd =>
        (originLevel_eq_height hA T hc hd).symm ▸ hr c hc d hd)]
  have hstable (j : ℕ) (hj : k ≤ j) :
      B.explore T j = B.explore T k ∧ B.costHoles T j = B.costHoles T k := by
    induction j, hj using Nat.le_induction with
    | base => exact ⟨rfl, rfl⟩
    | succ j _ ih =>
      have hn : B.next T (B.explore T j) = none := by rw [ih.1, hstop]
      exact ⟨(explore_succ_of_stop B T j hn).trans ih.1,
        (costHoles_succ_of_none hn).trans ih.2⟩
  change ∀ q ∈ B.costPairs T n, (r : ℝ) ≤ q.2
  unfold costPairs
  rw [(hstable n hk).2, (hprefix k le_rfl).2]
  intro x hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
  exact le_cost_of_above reachableRegions hA hq
    (fun d hd => hr q.1 (mem_holes_of_mem_costHoles hq) d hd)

/-- The UIPT probability of completing the layer before either barrier is exponentially
small in the ratio of radius to square root of the perimeter cutoff. -/
theorem layerCase_uipt_le : ∃ a : ℝ, 0 < a ∧
    ∀ (A : PeelingAlgorithm), A.IsLayers → ∀ (μ : Measure Triangulation), IsUIPT 1 μ →
      ∀ (r m : ℕ), 1 ≤ m → ∀ L : ℝ,
        μ (layerCase A r m L) ≤ ENNReal.ofReal (2 * Real.exp (-(a / √(m : ℝ)) * r)) := by
  obtain ⟨a, ha, h⟩ := spine_exponential_supersolution
  refine ⟨a, ha, fun A hA μ hμ r m hm L => ?_⟩
  let D (n : ℕ) := {T : Triangulation | ∃ k ≤ n, stoppingLine A r m L T = k ∧
    (∀ c ∈ (A.explore T k).holes, c.length < m) ∧
    ∀ c ∈ (A.explore T k).holes, ∀ d ∈ c, r ≤ T.height (T.origin d)}
  have hD : Monotone D := by
    rintro n j hnj T ⟨k, hk, hτ, hs, hr⟩
    exact ⟨k, hk.trans hnj, hτ, hs, hr⟩
  have hUnion : layerCase A r m L = ⋃ n, D n := by
    ext T
    rw [mem_iUnion]
    constructor
    · rintro ⟨k, hk, hs, hr⟩
      exact ⟨k, k, le_rfl, hk, hs, hr⟩
    · rintro ⟨n, k, _, hk, hs, hr⟩
      exact ⟨k, hk, hs, hr⟩
  rw [hUnion, hD.measure_iUnion]
  apply iSup_le
  intro n
  let B := capPeeling (Corollary27Proof.stopAtLayer A r) m
  refine (measure_mono (show D n ⊆ highCost B n r from ?_)).trans ?_
  · rintro T ⟨k, hk, hτ, hs, hr⟩
    exact layerCase_highCost hA hk hτ hs hr
  · exact highCost_uipt_le hm a ha (h m hm) B (capPeeling_small _ _) μ hμ n r

end StageB.LemmaG
end PlanarMapsGrowthFragmentations
