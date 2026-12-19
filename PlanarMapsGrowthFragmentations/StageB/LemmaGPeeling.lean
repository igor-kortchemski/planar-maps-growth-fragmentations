/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.HeightAfterGeometry
public import PlanarMapsGrowthFragmentations.Proofs.MartingaleAdapted
public import PlanarMapsGrowthFragmentations.Proofs.MartingaleInputs
public import PlanarMapsGrowthFragmentations.StageB.EnumerationProbability
public import PlanarMapsGrowthFragmentations.StageB.EnumerationZero
public import PlanarMapsGrowthFragmentations.StageB.LemmaGInputs
public import PlanarMapsGrowthFragmentations.StageB.Lemma24

/-!
# The layer stopping line and the reservoir volume estimate
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace StageB.LemmaG

open PeelingD2 PeelingAlgorithm WithHoles

/-- The layer exploration stops at its radius, first large perimeter, or mean-volume barrier. -/
def stopCondition {T : Triangulation} (r m : ℕ) (L : ℝ) (H : WithHoles T.toRootedMap) : Prop :=
  (∀ c ∈ H.holes, ∀ e ∈ c, r ≤ T.height (T.origin e)) ∨
    (∃ c ∈ H.holes, m ≤ c.length) ∨ L ≤ remainingMean H

/-- The first index when any of the three stopping conditions holds. -/
noncomputable def stoppingLine (A : PeelingAlgorithm) (r m : ℕ) (L : ℝ)
    (T : Triangulation) : WithTop ℕ := firstTime (fun k => stopCondition r m L (A.explore T k))

/-- The first stopping index is finite, all previous indices are below the barriers, and
at that index a large perimeter can take priority over simultaneous barrier crossings. -/
theorem stoppingLine_cases {A : PeelingAlgorithm} (hA : A.IsLayers) (T : Triangulation)
    (r m : ℕ) (L : ℝ) :
    ∃ k : ℕ, stoppingLine A r m L T = k ∧
      (∀ j < k, ¬ stopCondition r m L (A.explore T j)) ∧
      ((∃ c ∈ (A.explore T k).holes, m ≤ c.length) ∨
        ((∀ j ≤ k, ∀ c ∈ (A.explore T j).holes, c.length < m) ∧
          ((∀ c ∈ (A.explore T k).holes, ∀ e ∈ c, r ≤ T.height (T.origin e)) ∨
            L ≤ remainingMean (A.explore T k)))) := by
  classical
  obtain ⟨j, hj⟩ := exists_holes_above reachableRegions hA T r
  have hex : ∃ k, stopCondition r m L (A.explore T k) := ⟨j, Or.inl hj⟩
  let k := Nat.find hex
  have hk : stoppingLine A r m L T = k := by
    rw [stoppingLine, firstTime, dite_eq_left hex]
  have hs := Nat.find_spec hex
  have hbefore (j : ℕ) (hj : j < k) := Nat.find_min hex hj
  refine ⟨k, hk, hbefore, ?_⟩
  by_cases hm : ∃ c ∈ (A.explore T k).holes, m ≤ c.length
  · exact Or.inl hm
  · refine Or.inr ⟨fun j hj c hc => lt_of_not_ge (fun h => ?_), ?_⟩
    · rcases hj.eq_or_lt with rfl | hj'
      · exact hm ⟨c, hc, h⟩
      · exact hbefore j hj' (Or.inr (Or.inl ⟨c, hc, h⟩))
    · rcases hs with hs | hs | hs
      · exact Or.inl hs
      · exact (hm hs).elim
      · exact Or.inr hs

/-- In a monogon the boundary vertex is the origin of the root loop. -/
theorem boundaryVertices_monogon (T : Triangulation) (hp : T.perimeter = 1) :
    T.boundaryVertices = {T.origin T.root} := by
  change {d : T.Dart | T.leftFace d = T.externalFace}.ncard = 1 at hp
  obtain ⟨d, hd⟩ := Set.ncard_eq_one.mp hp
  have he : T.edge T.root = d := by
    have h : T.edge T.root ∈ {d : T.Dart | T.leftFace d = T.externalFace} := rfl
    simpa [hd] using h
  have hf : T.face (T.edge T.root) = T.edge T.root := by
    have h : T.face (T.edge T.root) ∈ {d : T.Dart | T.leftFace d = T.externalFace} :=
      leftFace_face _
    simpa [hd, he] using h
  have hv : T.vertex T.root = T.edge T.root := by
    simpa [RootedMap.face, T.edge_edge] using hf
  have horigin : T.origin d = T.origin T.root := by
    rw [← he, ← hv]
    exact origin_vertex_step _
  ext x
  change (∃ e, T.origin e = x ∧ e ∈ {e : T.Dart | T.leftFace e = T.externalFace}) ↔ _
  rw [hd]
  constructor
  · rintro ⟨e, h, he'⟩
    rw [Set.mem_singleton_iff] at he' ⊢
    exact h.symm.trans (he' ▸ horigin)
  · intro hx
    exact ⟨d, horigin.trans (Set.mem_singleton_iff.mp hx).symm, Set.mem_singleton _⟩

/-- Before any of the three stops, the discovered vertices and all frontier origins are within
root distance `r`, including at the first stopped state. -/
theorem root_dist_at_stop {A : PeelingAlgorithm} (hA : A.IsLayers) {T : Triangulation}
    (hp : T.perimeter = 1) {r m k : ℕ} {L : ℝ}
    (hk : ∀ j < k, ¬ stopCondition r m L (A.explore T j)) :
    (∀ x ∈ (A.explore T k).vertices, T.graph.dist (T.origin T.root) x ≤ r) ∧
      ∀ c ∈ (A.explore T k).holes, ∀ d ∈ c, T.graph.dist (T.origin T.root) (T.origin d) ≤ r := by
  have h := belowLevel_explore reachableRegions hA (T := T) (r := r)
    (fun j hj h => hk j hj (Or.inl h))
  have height_eq (x : T.Vertex) : T.height x = T.graph.dist (T.origin T.root) x := by
    unfold RootedMap.height
    rw [boundaryVertices_monogon T hp]
    simp [SimpleGraph.dist_comm]
  constructor
  · intro x hx
    rw [← height_eq]
    exact Corollary27Proof.height_le_of_mem_ball_state h.faces hx
  · intro c hc d hd
    rw [← height_eq]
    exact h.holes c hc d hd

/-- On the bad root-ball event the discovered inner volume satisfies the volume cutoff in E1. -/
theorem discovered_volume_at_stop {A : PeelingAlgorithm} (hA : A.IsLayers) {T : Triangulation}
    [Finite T.Dart] (hp : T.perimeter = 1) {r R s n m k : ℕ} {L : ℝ}
    (hk : ∀ j < k, ¬ stopCondition r m L (A.explore T j))
    (hr : r ≤ R) (hs : 1 ≤ s) (hscale : 2 * s ≤ R) (hvol : R ^ 4 ≤ n)
    (hbad : T ∈ rootSmallBall R s) : 2 * (A.explore T k).innerVertices ≤ n - 1 := by
  have hsub : (A.explore T k).vertices \ T.boundaryVertices ⊆
      {x : T.Vertex | T.graph.dist (T.origin T.root) x ≤ R} :=
    fun x hx => ((root_dist_at_stop hA hp hk).1 x hx.1).trans hr
  let : Finite T.Vertex := inferInstanceAs (Finite (Quotient _))
  have hcount : (A.explore T k).innerVertices ≤ s ^ 4 :=
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hbad
  have hpowers : (2 * s) ^ 4 ≤ R ^ 4 := Nat.pow_le_pow_left hscale _
  have hpos : 1 ≤ s ^ 4 := one_le_pow₀ hs
  rw [mul_pow] at hpowers
  norm_num at hpowers
  omega

private theorem stopCondition_of_same {A : PeelingAlgorithm} (hA : A.IsLayers)
    {T U : Triangulation} {k r m : ℕ} {L : ℝ}
    (h : (A.explore T k).Same (A.explore U k)) :
    stopCondition r m L (A.explore T k) → stopCondition r m L (A.explore U k) := by
  obtain ⟨f, hf⟩ := h
  have ht := explore_reachable A T k
  have hu := explore_reachable A U k
  have hv := valid_of_reachable ht
  have hv' := valid_of_reachable hu
  obtain ⟨R, hR⟩ := reachableRegions T _ ht
  obtain ⟨R', hR'⟩ := reachableRegions U _ hu
  have hq := same_perimeters (show (A.explore T k).Same (A.explore U k) from ⟨f, hf⟩)
  rintro (hlayer | hperim | hmean)
  · left
    intro c hc d hd
    rw [hf.holes] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hd
    have hs := hv.right_side _ hc₀ _ hd₀
    have hs' := hv'.right_side _ (mapped_hole_mem hf hc₀) _ (List.mem_map_of_mem hd₀)
    rw [← (layersState_explore reachableRegions hA U k).originLevel_eq hs',
      (levels_across T.perimeter_pos U.perimeter_pos hf hv hv' hR hR' hs).1,
      (layersState_explore reachableRegions hA T k).originLevel_eq hs]
    exact hlayer c₀ hc₀ d₀ hd₀
  · right; left
    obtain ⟨c, hc, hm⟩ := hperim
    refine ⟨c.map (across f), ?_, by simpa using hm⟩
    rw [hf.holes]
    exact List.mem_map_of_mem hc
  · right; right
    have he := congrArg (fun l : List ℕ => (l.map volumeWeight).sum) hq
    simpa only [remainingMean, List.map_map, Function.comp_def] using
      hmean.trans_eq (by simpa only [remainingMean, List.map_map, Function.comp_def] using he)

private theorem firstTime_le_iff {P : ℕ → Prop} {n : ℕ} :
    firstTime P ≤ (n : WithTop ℕ) ↔ ∃ k ≤ n, P k := by
  classical
  by_cases h : ∃ k, P k
  · rw [firstTime, dite_eq_left h]
    exact WithTop.coe_le_coe.trans (Nat.find_le_iff h n)
  · have hn : ¬ ∃ k ≤ n, P k := fun ⟨k, _, hk⟩ => h ⟨k, hk⟩
    simp [firstTime, h, hn]

/-- The three conditions are determined by the explored history, so their first occurrence
is a stopping time for the peeling filtration. -/
theorem stoppingLine_isStoppingTime {A : PeelingAlgorithm} (hA : A.IsLayers)
    (r m : ℕ) (L : ℝ) : IsStoppingTime A.filtration (stoppingLine A r m L) := by
  intro n
  let S := {T | stoppingLine A r m L T ≤ (n : WithTop ℕ)}
  have transfer {T U : Triangulation} (h : (A.explore T n).Same (A.explore U n)) :
      T ∈ S → U ∈ S := by
    change firstTime _ ≤ (n : WithTop ℕ) → firstTime _ ≤ (n : WithTop ℕ)
    rw [firstTime_le_iff, firstTime_le_iff]
    rintro ⟨k, hk, hT⟩
    exact ⟨k, hk, stopCondition_of_same hA (explore_same_of_le reachableRegions A h k hk) hT⟩
  have hS (T U : Triangulation) (h : (A.explore T n).Same (A.explore U n)) : T ∈ S ↔ U ∈ S :=
    ⟨transfer h, transfer (same_symm (valid_of_reachable (explore_reachable A T n))
      (valid_of_reachable (explore_reachable A U n)) h)⟩
  refine ⟨?_, fun T U h => hS T U (h n le_rfl)⟩
  obtain ⟨I, hI, R, hR⟩ := MartingaleNode.eq_iUnion_history A n S hS
  change MeasurableSet S
  rw [hR]
  exact MeasurableSet.iUnion (fun i => MartingaleNode.measurableSet_history A (R i) n)

/-- The mean barrier is reached at the stopping line with no large hole at that index. -/
def meanBarrierCase (A : PeelingAlgorithm) (r m : ℕ) (L : ℝ) : Set Triangulation :=
  {T | ∃ k : ℕ, stoppingLine A r m L T = k ∧ L ≤ remainingMean (A.explore T k) ∧
    ∀ C ∈ (A.explore T k).holes, C.length < m}

/-- The mean-barrier case is bounded under the UIPT by the many-small-holes estimate E2. -/
theorem meanBarrierCase_le (hE2 : E2) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
      ∀ (A : PeelingAlgorithm), A.IsLayers → ∀ (μ : Measure Triangulation), IsUIPT 1 μ →
        ∀ (r m : ℕ) (L : ℝ), 1 ≤ m → K * (m : ℝ) ^ 2 ≤ L →
          μ (meanBarrierCase A r m L) ≤ ENNReal.ofReal (K * Real.exp (-c * L / (m : ℝ) ^ 2)) := by
  obtain ⟨c, K, hc, hK, h⟩ := hE2
  refine ⟨c, K, hc, hK, fun A hA μ hμ r m L hm hL => ?_⟩
  refine (measure_mono ?_).trans (h A μ hμ m L hm hL)
  rintro T ⟨k, hk, hmean, hsmall⟩
  obtain ⟨j, hj, hbefore, _⟩ := stoppingLine_cases hA T r m L
  have hjk : j = k := WithTop.coe_injective (hj.symm.trans hk)
  subst j
  refine ⟨k, hmean, fun j hj C hC => ?_⟩
  rcases hj.eq_or_lt with rfl | hj'
  · exact hsmall C hC
  · exact lt_of_not_ge (fun h => hbefore j hj' (Or.inr (Or.inl ⟨C, hC, h⟩)))

/-- At positive inner volume, conditioning the Boltzmann monogon law gives the uniform law. -/
theorem cond_exactMonogon_eq_uniformLaw {k : ℕ} (hk : 1 ≤ k) :
    ProbabilityTheory.cond (boltzmann 1) (exactMonogonVolume k) = uniformLaw k 1 := by
  obtain ⟨c, hc, h⟩ := volumeProbability_lower
  have hw : 0 < cycleWeight 1 := MartingaleNode.cycleWeight_pos le_rfl
  have hpos : 0 < volumeProbability k 1 :=
    (by positivity : 0 < c * cycleWeight 1 * (k : ℝ) ^ (-(5 / 2 : ℝ))).trans_le
      (h k 1 le_rfl (by simpa using hk))
  change ((boltzmann 1 (Lemma24.exactVolume k 1))⁻¹) • (boltzmann 1).restrict
      (Lemma24.exactVolume k 1) = _
  rw [show boltzmann 1 (Lemma24.exactVolume k 1) = ENNReal.ofReal (volumeProbability k 1) from
    boltzmann_volume_eq k 1 le_rfl, Lemma24.boltzmann_restrict_exactVolume k 1 le_rfl, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top, one_smul]

/-- At the stopping line, the bad-ball part of any stopped event with a small remaining mean
is dominated by the UIPT probability of that event, using E1. -/
theorem stopped_badBall_le (hE1 : E1) :
    ∃ γ K : ℝ, 0 < γ ∧ 0 < K ∧ ∀ (A : PeelingAlgorithm) (hA : A.IsLayers)
      (μ : Measure Triangulation), IsUIPT 1 μ →
      ∀ (r R s n m : ℕ) (L : ℝ), 2 ≤ n → r ≤ R → 1 ≤ s → 2 * s ≤ R → R ^ 4 ≤ n →
        ∀ S : Set Triangulation,
          MeasurableSet[(stoppingLine_isStoppingTime hA r m L).measurableSpace] S →
          (∀ T ∈ S, remainingMean (A.exploreAt T (stoppingLine A r m L T)) ≤ γ * (n - 1 : ℕ)) →
          uniformLaw (n - 1) 1 (rootSmallBall R s ∩ S) ≤ ENNReal.ofReal K * μ S := by
  obtain ⟨γ, K, hγ, hK, h⟩ := hE1
  refine ⟨γ, K, hγ, hK, fun A hA μ hμ r R s n m L hn hr hs hscale hvol S hS hmean => ?_⟩
  have he := h A μ hμ (stoppingLine A r m L) (stoppingLine_isStoppingTime hA r m L)
    (n - 1) (by omega) S hS
  have hmeas : MeasurableSet (exactMonogonVolume (n - 1)) :=
    measurableSet_finite_perimeter_innerVertices (n - 1) 1
  rw [← cond_exactMonogon_eq_uniformLaw (by omega : 1 ≤ n - 1),
    ← ProbabilityTheory.cond_inter_self hmeas (rootSmallBall R s ∩ S) (boltzmann 1)]
  refine (measure_mono ?_).trans he
  rintro T ⟨⟨hfin, hp, _⟩, hbad, hTS⟩
  let : Finite T.Dart := hfin
  obtain ⟨k, hk, hbefore, _⟩ := stoppingLine_cases hA T r m L
  refine ⟨hTS, by simp [hk], ?_, hmean T hTS⟩
  rw [hk]
  exact discovered_volume_at_stop hA hp hbefore hr hs hscale hvol hbad

/-- A reservoir with perimeter of order `s²` contributes at most order `s⁻⁴` to the
probability of any particular remaining volume. -/
theorem reservoir_exact_volume {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ (s p a : ℕ), 1 ≤ s → c * (s : ℝ) ^ 2 ≤ p →
      boltzmann p {T | Finite T.Dart ∧ T.perimeter = p ∧ T.innerVertices = a} ≤
        ENNReal.ofReal (B / (s : ℝ) ^ 4) := by
  obtain ⟨C, hC, h⟩ := EnumerationZero.volumeProbability_le_const_div_sq
  refine ⟨C / c ^ 2, by positivity, fun s p a hs hp => ?_⟩
  have hs₀ : 0 < (s : ℝ) := by exact_mod_cast hs
  have hp₀ : 1 ≤ p := by
    have hpR : 0 < (p : ℝ) := (by positivity : 0 < c * (s : ℝ) ^ 2).trans_le hp
    exact_mod_cast hpR
  rw [boltzmann_volume_eq a p hp₀]
  apply ENNReal.ofReal_le_ofReal
  refine (h a p hp₀).trans ?_
  rw [div_div]
  apply div_le_div_of_nonneg_left hC.le (by positivity)
  calc
    c ^ 2 * (s : ℝ) ^ 4 = (c * (s : ℝ) ^ 2) ^ 2 := by ring
    _ ≤ (p : ℝ) ^ 2 := by gcongr

end StageB.LemmaG
end PlanarMapsGrowthFragmentations
