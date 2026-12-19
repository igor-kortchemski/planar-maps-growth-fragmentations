/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaGCaseOne

/-!
# The stopped mean barrier and its overshoot
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace StageB.LemmaG

open PeelingAlgorithm PeelingD2 Proposition3Finite WithHoles MartingaleNode

/-- An event determined by the time-`k` history is measurable at that time. -/
theorem measurable_history_predicate (A : PeelingAlgorithm) (k : ℕ) (S : Set Triangulation)
    (h : ∀ T U, (A.explore T k).Same (A.explore U k) → (T ∈ S ↔ U ∈ S)) :
    MeasurableSet[A.filtration k] S := by
  refine ⟨?_, fun T U hs => h T U (hs k le_rfl)⟩
  obtain ⟨I, hI, U, he⟩ := eq_iUnion_history A k S h
  rw [he]
  exact MeasurableSet.iUnion fun i => measurableSet_history A (U i) k

/-- An event tested at a finite stopped history is measurable in the stopped filtration. -/
theorem measurable_at_finite_stop {A : PeelingAlgorithm} {τ : Triangulation → WithTop ℕ}
    (hτ : IsStoppingTime A.filtration τ) (P : ℕ → Set Triangulation)
    (hP : ∀ k, MeasurableSet[A.filtration k] (P k)) :
    MeasurableSet[hτ.measurableSpace] {T | ∃ k : ℕ, τ T = k ∧ T ∈ P k} := by
  let E (k : ℕ) : Set Triangulation := {T | τ T = (k : WithTop ℕ)} ∩ P k
  have hE (k : ℕ) : MeasurableSet[A.filtration k] (E k) :=
    (hτ.measurableSet_eq_of_countable k).inter (hP k)
  have he : {T | ∃ k : ℕ, τ T = k ∧ T ∈ P k} = ⋃ k, E k := by
    ext T
    simp only [mem_ofPred_eq, mem_iUnion, E, mem_inter_iff]
  rw [he]
  have hg (k : ℕ) : MeasurableSet[⨆ k : ℕ, A.filtration k] (E k) :=
    (le_iSup A.filtration k) _ (hE k)
  refine ⟨MeasurableSet.iUnion hg, ?_⟩
  intro n
  have hn : (⋃ k, E k) ∩ {T | τ T ≤ (n : WithTop ℕ)} = ⋃ k : {k : ℕ // k ≤ n}, E k := by
    ext T
    simp only [mem_inter_iff, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨k, hk⟩, hn⟩
      have ht : τ T = (k : WithTop ℕ) := hk.1
      rw [ht] at hn
      exact ⟨⟨k, by exact_mod_cast hn⟩, hk⟩
    · rintro ⟨k, hk⟩
      have ht : τ T = (k.val : WithTop ℕ) := hk.1
      refine ⟨⟨k.val, hk⟩, ?_⟩
      rw [ht]
      exact_mod_cast k.property
  change MeasurableSet[A.filtration n] ((⋃ k, E k) ∩ {T | τ T ≤ (n : WithTop ℕ)})
  rw [hn]
  exact MeasurableSet.iUnion fun k => (A.filtration.mono k.property) _ (hE k.val)

/-- The expected remaining volume is determined by the sequence of hole perimeters. -/
theorem same_remainingMean {T U : RootedMap} {H : WithHoles T} {I : WithHoles U}
    (h : H.Same I) : remainingMean H = remainingMean I := by
  simpa only [remainingMean, List.map_map, Function.comp_def] using
    congrArg (fun l : List ℕ => (l.map volumeWeight).sum) (same_perimeters h)

private theorem smallHoles_invariant {T U : RootedMap} {H : WithHoles T} {I : WithHoles U}
    (h : H.Same I) (m : ℕ) : (∀ c ∈ H.holes, c.length < m) ↔ ∀ c ∈ I.holes, c.length < m := by
  simpa only [List.forall_mem_map] using
    (show (∀ p ∈ H.holes.map List.length, p < m) ↔ (∀ p ∈ I.holes.map List.length, p < m) by
      rw [same_perimeters h])

/-- The mean-barrier event is an event of the stopped peeling history. -/
theorem meanBarrierCase_measurable {A : PeelingAlgorithm} (hA : A.IsLayers) (r m : ℕ) (L : ℝ) :
    MeasurableSet[(stoppingLine_isStoppingTime hA r m L).measurableSpace]
      (meanBarrierCase A r m L) := by
  apply measurable_at_finite_stop (P := fun k => {T | L ≤ remainingMean (A.explore T k) ∧
    ∀ c ∈ (A.explore T k).holes, c.length < m})
  intro k
  apply measurable_history_predicate
  intro T U h
  exact and_congr (by rw [same_remainingMean h]) (smallHoles_invariant h m)

private theorem children_mean_le {z m : ℕ} (_hm : 1 ≤ m) (hz : z < m)
    {E : Event} (he : Admissible z E) :
    ((childLengths z E).map volumeWeight).sum ≤ 6 * (m : ℝ) ^ 2 := by
  have h (p : ℕ) (hp : 1 ≤ p) (hpm : p ≤ m) : volumeWeight p ≤ 3 * (m : ℝ) ^ 2 := by
    refine (K1Weights.volumeWeight_comparison hp).2.trans ?_
    have hp' : (p : ℝ) ≤ m := by exact_mod_cast hpm
    gcongr
  cases E with
  | close => simp [childLengths]
  | grow =>
    simp only [childLengths, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hp := h (z + 1) (by omega) (by omega)
    nlinarith [sq_nonneg (m : ℝ)]
  | split k =>
    have hk : k < z := he
    simp only [childLengths, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    linarith [h (k + 1) (by omega) (by omega), h (z - k) (by omega) (by omega)]

/-- A peel before the perimeter barrier adds at most six times the square of the cutoff to
the expected remaining volume. -/
theorem remainingMean_step_le (A : PeelingAlgorithm) (T : Triangulation) (k m : ℕ)
    (hm : 1 ≤ m) (hsmall : ∀ c ∈ (A.explore T k).holes, c.length < m) :
    remainingMean (A.explore T (k + 1)) ≤ remainingMean (A.explore T k) + 6 * (m : ℝ) ^ 2 := by
  cases hn : A.next T (A.explore T k) with
  | none =>
    rw [explore_succ_of_stop A T k hn]
    exact le_add_of_nonneg_right (by positivity)
  | some d =>
    obtain ⟨c, hc, hdc⟩ := A.mem_hole T _ _ hn
    obtain ⟨P, Q, hPQ⟩ := List.append_of_mem hc
    obtain ⟨regions, hr⟩ := reachableRegions T _ (explore_reachable A T k)
    have hnew := children_mean_le hm (hsmall c hc) (event_admissible hdc)
    have hnon := (K1Weights.volumeWeight_pos (List.length_pos_of_mem hdc)).le
    unfold remainingMean
    conv_lhs =>
      rw [explore_succ_of_next A T k hn, peel_holes_append hr hPQ hdc]
    rw [hPQ]
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    have he : ((peelHole d (after d c)).map (fun c => volumeWeight c.length)).sum =
        ((childLengths c.length (event d (after d c))).map volumeWeight).sum := by
      rw [← peelHole_lengths hdc, List.map_map]
      rfl
    rw [he]
    linarith

/-- The first stopping time has a bounded overshoot even when the layer, mean, and perimeter
conditions hold at the same time. -/
theorem remainingMean_at_stop {A : PeelingAlgorithm} {T : Triangulation}
    {r m k : ℕ} {L : ℝ} (hm : 1 ≤ m) (hL : 0 ≤ L)
    (hsmallAt : ∀ c ∈ (A.explore T k).holes, c.length < m)
    (hk : ∀ j < k, ¬ stopCondition r m L (A.explore T j)) :
    remainingMean (A.explore T k) ≤ L + 6 * (m : ℝ) ^ 2 := by
  cases k with
  | zero =>
    have hlen : T.perimeter < m := by
      simpa only [length_boundary] using hsmallAt T.boundary (by simp [explore, start])
    have h := (K1Weights.volumeWeight_comparison T.perimeter_pos).2
    have hb : (T.perimeter : ℝ) ≤ m := by exact_mod_cast hlen.le
    have hpow : (T.perimeter : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by gcongr
    simp only [remainingMean, explore, start, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, length_boundary]
    nlinarith [sq_nonneg (m : ℝ)]
  | succ k =>
    have hn := hk k (Nat.lt_succ_self k)
    have hsmall (c) (hc : c ∈ (A.explore T k).holes) : c.length < m :=
      lt_of_not_ge fun h => hn (Or.inr (Or.inl ⟨c, hc, h⟩))
    have hmean : remainingMean (A.explore T k) ≤ L :=
      (lt_of_not_ge (fun h => hn (Or.inr (Or.inr h)))).le
    exact (remainingMean_step_le A T k m hm hsmall).trans (add_le_add_left hmean _)

private theorem same_holes_above {A : PeelingAlgorithm} (hA : A.IsLayers)
    {T U : Triangulation} {k r : ℕ} (h : (A.explore T k).Same (A.explore U k))
    (hT : ∀ c ∈ (A.explore T k).holes, ∀ e ∈ c, r ≤ T.height (T.origin e)) :
    ∀ c ∈ (A.explore U k).holes, ∀ e ∈ c, r ≤ U.height (U.origin e) := by
  obtain ⟨f, hf⟩ := h
  have ht := explore_reachable A T k
  have hu := explore_reachable A U k
  have hv := valid_of_reachable ht
  have hv' := valid_of_reachable hu
  obtain ⟨R, hR⟩ := reachableRegions T _ ht
  obtain ⟨R', hR'⟩ := reachableRegions U _ hu
  intro c hc d hd
  rw [hf.holes] at hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hd
  have hs := hv.right_side _ hc₀ _ hd₀
  have hs' := hv'.right_side _ (mapped_hole_mem hf hc₀) _ (List.mem_map_of_mem hd₀)
  rw [← (layersState_explore reachableRegions hA U k).originLevel_eq hs',
    (levels_across T.perimeter_pos U.perimeter_pos hf hv hv' hR hR' hs).1,
    (layersState_explore reachableRegions hA T k).originLevel_eq hs]
  exact hT c₀ hc₀ d₀ hd₀

/-- Layer completion with small holes is measurable at the stopping line. -/
theorem layerCase_measurable {A : PeelingAlgorithm} (hA : A.IsLayers) (r m : ℕ) (L : ℝ) :
    MeasurableSet[(stoppingLine_isStoppingTime hA r m L).measurableSpace] (layerCase A r m L) := by
  apply measurable_at_finite_stop (P := fun k => {T | (∀ c ∈ (A.explore T k).holes, c.length < m) ∧
    ∀ c ∈ (A.explore T k).holes, ∀ e ∈ c, r ≤ T.height (T.origin e)})
  intro k
  apply measurable_history_predicate
  intro T U h
  exact and_congr (smallHoles_invariant h m) ⟨same_holes_above hA h,
    same_holes_above hA (same_symm (valid_of_reachable (explore_reachable A T k))
      (valid_of_reachable (explore_reachable A U k)) h)⟩

/-- Transfer of both small-perimeter cases from the UIPT to the exact-volume monogon law. -/
theorem two_smallPerimeter_cases_le (hE1 : E1) :
    ∃ γ K : ℝ, 0 < γ ∧ 0 < K ∧ ∀ (A : PeelingAlgorithm) (_hA : A.IsLayers)
      (μ : Measure Triangulation), IsUIPT 1 μ →
      ∀ (r R s n m : ℕ) (L : ℝ), 2 ≤ n → r ≤ R → 1 ≤ s → 2 * s ≤ R → R ^ 4 ≤ n →
        1 ≤ m → 0 ≤ L → L + 6 * (m : ℝ) ^ 2 ≤ γ * (n - 1 : ℕ) →
        uniformLaw (n - 1) 1 (rootSmallBall R s ∩ layerCase A r m L) ≤
          ENNReal.ofReal K * μ (layerCase A r m L) ∧
        uniformLaw (n - 1) 1 (rootSmallBall R s ∩ meanBarrierCase A r m L) ≤
          ENNReal.ofReal K * μ (meanBarrierCase A r m L) := by
  obtain ⟨γ, K, hγ, hK, h⟩ := stopped_badBall_le hE1
  refine ⟨γ, K, hγ, hK, fun A hA μ hμ r R s n m L hn hr hs hrs hR hm hL hscale => ?_⟩
  have hb (T : Triangulation) (k : ℕ) (hk : stoppingLine A r m L T = k)
      (hs' : ∀ c ∈ (A.explore T k).holes, c.length < m) :
      remainingMean (A.exploreAt T (stoppingLine A r m L T)) ≤ γ * (n - 1 : ℕ) := by
    obtain ⟨j, hj, hbefore, _⟩ := stoppingLine_cases hA T r m L
    have hjk : j = k := WithTop.coe_injective (hj.symm.trans hk)
    subst j
    rw [hk]
    exact (remainingMean_at_stop hm hL hs' hbefore).trans hscale
  have ht := h A hA μ hμ r R s n m L hn hr hs hrs hR
  refine ⟨ht _ (layerCase_measurable hA r m L) (fun T ⟨k, hk, hs', _⟩ => hb T k hk hs'),
    ht _ (meanBarrierCase_measurable hA r m L) (fun T ⟨k, hk, _, hs'⟩ => hb T k hk hs')⟩

end StageB.LemmaG
end PlanarMapsGrowthFragmentations
