/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.ConditionedTail
public import PlanarMapsGrowthFragmentations.Statements.StageB

/-!
# Exact-volume decomposition for Lemma 24

Small-ball events are measurable and the Boltzmann law restricted to an exact volume is the
corresponding weighted uniform law. These identities give the finite-scale estimate for Lemma 24.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Real Nat

namespace PlanarMapsGrowthFragmentations
namespace StageB
namespace Lemma24

noncomputable def exactVolume (n p : ℕ) : Set Triangulation :=
  {T | Finite T.Dart ∧ T.perimeter = p ∧ T.innerVertices = n}

private lemma finite_univ_vertices (T : Triangulation) (hfin : Finite T.Dart) :
    (Set.univ : Set T.Vertex).Finite := by
  let ft : Fintype T.Dart := @Fintype.ofFinite T.Dart hfin
  have hd : (Set.univ : Set T.Dart).Finite := @Set.finite_univ _ ft.finite
  have hu : (Set.univ : Set T.Vertex) = RootedMap.origin '' Set.univ := by
    ext x
    constructor
    · intro _
      obtain ⟨d, hd⟩ := Quotient.exists_rep x
      exact ⟨d, Set.mem_univ _, hd⟩
    · intro _
      exact Set.mem_univ _
  rw [hu]
  exact hd.image _

/-- Small balls are monotone in their radius and volume threshold. -/
theorem smallBallEvent_mono {r r' v v' : ℝ} (hr : r' ≤ r) (hv : v ≤ v') :
    smallBallEvent r v ⊆ smallBallEvent r' v' := by
  classical
  rintro T ⟨hfin, x, hx⟩
  refine ⟨hfin, x, ?_⟩
  have hsub : {y : T.Vertex | T.graph.dist x y ≤ ⌊r'⌋₊} ⊆
      {y : T.Vertex | T.graph.dist x y ≤ ⌊r⌋₊} := by
    intro y hy
    exact hy.trans (Nat.floor_mono hr)
  have hfinr : {y : T.Vertex | T.graph.dist x y ≤ ⌊r⌋₊}.Finite :=
    (finite_univ_vertices T hfin).subset (Set.subset_univ _)
  have hc : (({y : T.Vertex | T.graph.dist x y ≤ ⌊r'⌋₊}).ncard : ℝ) ≤
      (({y : T.Vertex | T.graph.dist x y ≤ ⌊r⌋₊}).ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hsub hfinr
  exact hc.trans (hx.trans hv)

/-- A genuine vertex ball has at least one vertex. -/
theorem smallBallEvent_empty_of_lt_one {r v : ℝ} (hv : v < 1) : smallBallEvent r v = ∅ := by
  classical
  ext T
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨hfin, x, hx⟩
  have hm : x ∈ {y : T.Vertex | T.graph.dist x y ≤ ⌊r⌋₊} := by simp
  have hfinr : {y : T.Vertex | T.graph.dist x y ≤ ⌊r⌋₊}.Finite :=
    (finite_univ_vertices T hfin).subset (Set.subset_univ _)
  have hp : 0 < ({y : T.Vertex | T.graph.dist x y ≤ ⌊r⌋₊}).ncard :=
    (Set.ncard_pos hfinr).mpr ⟨x, hm⟩
  have hpR : (1 : ℝ) ≤ ({y : T.Vertex | T.graph.dist x y ≤ ⌊r⌋₊}).ncard := by exact_mod_cast hp
  linarith

private lemma mapIso_vertices_dist {T U : Triangulation}
    (e : Counting.MapIso T.toRootedMap U.toRootedMap)
    (x y : T.Vertex) : U.graph.dist (e.vertices x) (e.vertices y) = T.graph.dist x y := by
  let g : T.graph ≃g U.graph :=
    { toEquiv := e.vertices
      map_rel_iff' := by
        intro a b
        have h (a b : T.Vertex) :
            (∃ d, RootedMap.origin d = e.vertices a ∧ RootedMap.target d = e.vertices b) ↔
              (∃ d, RootedMap.origin d = a ∧ RootedMap.target d = b) := by
          symm
          apply e.darts.exists_congr
          intro d
          simp only [RootedMap.target, ← e.edge, ← e.vertices_origin, e.vertices.apply_eq_iff_eq]
        simp only [RootedMap.graph, SimpleGraph.fromRel_adj, h, ne_eq, e.vertices.apply_eq_iff_eq] }
  change U.graph.dist (g x) (g y) = T.graph.dist x y
  by_cases hr : T.graph.Reachable x y
  · obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
    have hr' : U.graph.Reachable (g x) (g y) := ⟨w.map g.toHom⟩
    obtain ⟨v, hv⟩ := hr'.exists_walk_length_eq_dist
    apply le_antisymm
    · simpa [hw] using SimpleGraph.dist_le (w.map g.toHom)
    · simpa [hv] using SimpleGraph.dist_le (v.map g.symm.toHom)
  · have hr' : ¬ U.graph.Reachable (g x) (g y) := by
      intro h
      apply hr
      simpa using h.map g.symm.toHom
    rw [SimpleGraph.dist_eq_zero_of_not_reachable hr,
      SimpleGraph.dist_eq_zero_of_not_reachable hr']

private lemma smallBallEvent_iso {T U : Triangulation} {r v : ℝ}
    (e : Counting.MapIso T.toRootedMap U.toRootedMap) : T ∈ smallBallEvent r v →
      U ∈ smallBallEvent r v := by
  classical
  rintro ⟨hfin, x, hx⟩
  have hfinU : Finite U.Dart := Finite.of_equiv _ e.darts
  refine ⟨hfinU, e.vertices x, ?_⟩
  have hb : {y : U.Vertex | U.graph.dist (e.vertices x) y ≤ ⌊r⌋₊} =
      e.vertices '' {y : T.Vertex | T.graph.dist x y ≤ ⌊r⌋₊} := by
    ext y
    constructor
    · intro hy
      refine ⟨e.vertices.symm y, ?_, e.vertices.apply_symm_apply y⟩
      change T.graph.dist x (e.vertices.symm y) ≤ ⌊r⌋₊
      rw [← mapIso_vertices_dist e]
      simpa using hy
    · rintro ⟨z, hz, rfl⟩
      change U.graph.dist (e.vertices x) (e.vertices z) ≤ ⌊r⌋₊
      rw [mapIso_vertices_dist]
      exact hz
  have hfinr : {y : T.Vertex | T.graph.dist x y ≤ ⌊r⌋₊}.Finite :=
    (finite_univ_vertices T hfin).subset (Set.subset_univ _)
  rw [hb]
  rw [Set.ncard_image_of_injective _ e.vertices.injective]
  exact hx

/-- Small-ball events on finite monogons are measurable. -/
theorem measurableSet_smallBallEvent (r v : ℝ) :
    MeasurableSet {T : Triangulation | Finite T.Dart ∧ T.perimeter = 1 ∧ T ∈ smallBallEvent r v} :=
  by
  apply Proposition3Finite.measurable_finite_event 1 _
  intro V W h hT
  obtain ⟨e⟩ := Counting.iso_mapIso h
  exact smallBallEvent_iso e hT

private lemma measurableSet_smallBall_raw (r v : ℝ) : MeasurableSet (smallBallEvent r v) := by
  have he : smallBallEvent r v = ⋃ p : ℕ,
      {T : Triangulation | Finite T.Dart ∧ T.perimeter = p ∧ T ∈ smallBallEvent r v} := by
    ext T
    simp only [smallBallEvent, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨hfin, x, hx⟩
      exact ⟨T.perimeter, hfin, rfl, hfin, x, hx⟩
    · rintro ⟨p, hfin, hp, hsmall⟩
      exact hsmall
  rw [he]
  apply MeasurableSet.iUnion
  intro p
  apply Proposition3Finite.measurable_finite_event p _
  intro V W h hT
  obtain ⟨e⟩ := Counting.iso_mapIso h
  exact smallBallEvent_iso e hT

private lemma countingLaw_exact_inter (n p : ℕ) (S : Set Triangulation) (hS : MeasurableSet S) :
    countingLaw n p (exactVolume n p ∩ S) = countingLaw n p S := by
  classical
  have hm : MeasurableSet (exactVolume n p) := measurableSet_finite_perimeter_innerVertices n p
  have hmem (q : triangulations n p) : Quotient.out q.val ∈ exactVolume n p := Counting.out_spec q
  unfold countingLaw
  rw [Measure.sum_apply _ (hm.inter hS), Measure.sum_apply _ hS]
  apply tsum_congr
  intro q
  simp only [Measure.dirac_apply' _ (hm.inter hS), Measure.dirac_apply' _ hS,
    Set.indicator_apply, Pi.one_apply]
  simp only [hmem q, Set.mem_inter_iff, true_and]

private lemma countingLaw_exact_inter_eq_zero {n k p : ℕ} (hkn : k ≠ n)
    (S : Set Triangulation) (hS : MeasurableSet S) : countingLaw k p (exactVolume n p ∩ S) = 0 := by
  classical
  have hm : MeasurableSet (exactVolume n p) := measurableSet_finite_perimeter_innerVertices n p
  have hmem (q : triangulations k p) : Quotient.out q.val ∉ exactVolume n p := by
    intro h
    exact hkn ((Counting.out_spec q).2.2.symm.trans h.2.2)
  unfold countingLaw
  rw [Measure.sum_apply _ (hm.inter hS)]
  simp only [Measure.dirac_apply' _ (hm.inter hS), Set.indicator_apply, Pi.one_apply]
  simp [hmem]

/-- The restriction of the Boltzmann law to one exact volume is its weighted uniform law. -/
theorem boltzmann_restrict_exactVolume (n p : ℕ) (hp : 1 ≤ p) :
    (boltzmann p).restrict (exactVolume n p) =
      ENNReal.ofReal (volumeProbability n p) • uniformLaw n p := by
  classical
  have hm : MeasurableSet (exactVolume n p) := measurableSet_finite_perimeter_innerVertices n p
  ext S hS
  unfold boltzmann uniformLaw
  rw [Measure.restrict_sum _ hm, Measure.sum_apply _ hS]
  simp only [Measure.restrict_smul, Measure.smul_apply, smul_eq_mul]
  simp_rw [Measure.restrict_apply' hm]
  rw [tsum_eq_single n]
  · rw [Set.inter_comm, countingLaw_exact_inter n p S hS]
    by_cases hc : (triangulations n p).ncard = 0
    · have ht : triangulations n p = ∅ :=
        (Set.ncard_eq_zero (Enumeration.finite_triangulations n p)).mp hc
      have hzero : countingLaw n p = 0 := by simp [countingLaw, ht]
      rw [hzero]
      simp [hc, volumeProbability]
    · have hw : 0 < criticalWeight := by unfold criticalWeight; positivity
      have hZ : 0 < Z p := K1Weights.Z_pos partitionFunction hp
      have hne : ((triangulations n p).ncard : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc
      have htop : ((triangulations n p).ncard : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
      rw [ENNReal.ofReal_div_of_pos hZ]
      unfold volumeProbability
      rw [ENNReal.ofReal_div_of_pos hZ, ENNReal.ofReal_mul (pow_nonneg hw.le _),
        ENNReal.ofReal_pow hw.le, ENNReal.ofReal_natCast]
      have hcanc : ((triangulations n p).ncard : ℝ≥0∞) *
          ((triangulations n p).ncard : ℝ≥0∞)⁻¹ = 1 :=
        ENNReal.mul_inv_cancel hne htop
      symm
      calc
        ENNReal.ofReal criticalWeight ^ n * ↑(triangulations n p).ncard /
            ENNReal.ofReal (Z p) * ((↑(triangulations n p).ncard)⁻¹ * (countingLaw n p) S) =
            ENNReal.ofReal criticalWeight ^ n / ENNReal.ofReal (Z p) *
              (↑(triangulations n p).ncard * (↑(triangulations n p).ncard)⁻¹) *
                (countingLaw n p) S := by simp only [div_eq_mul_inv]; ac_rfl
        _ = ENNReal.ofReal criticalWeight ^ n / ENNReal.ofReal (Z p) *
            (countingLaw n p) S := by simp only [hcanc, mul_one]
  · intro k hk
    rw [Set.inter_comm, countingLaw_exact_inter_eq_zero hk S hS]
    simp

private lemma measure_exact_inter (m : ℕ) (S : Set Triangulation) (_hS : MeasurableSet S) :
    boltzmann 1 (S ∩ exactVolume m 1) =
      ENNReal.ofReal (volumeProbability m 1) * uniformLaw m 1 S := by
  calc
    _ = (boltzmann 1).restrict (exactVolume m 1) S :=
      (Measure.restrict_apply' (measurableSet_finite_perimeter_innerVertices m 1)).symm
    _ = _ := by
      rw [boltzmann_restrict_exactVolume m 1 (by norm_num), Measure.smul_apply, smul_eq_mul]

/-- The small-ball event in the support of a finite monogon law. -/
noncomputable def smallBallMonogon (r v : ℝ) : Set Triangulation :=
  {T | Finite T.Dart ∧ T.perimeter = 1 ∧ T ∈ smallBallEvent r v}

private lemma uniformLaw_smallBallMonogon (m : ℕ) (r v : ℝ) :
    uniformLaw m 1 (smallBallMonogon r v) = uniformLaw m 1 (smallBallEvent r v) := by
  classical
  have hc : countingLaw m 1 (smallBallMonogon r v) = countingLaw m 1 (smallBallEvent r v) := by
    have hm : MeasurableSet (smallBallMonogon r v) := measurableSet_smallBallEvent r v
    unfold countingLaw
    rw [Measure.sum_apply _ hm, Measure.sum_apply _ (measurableSet_smallBall_raw r v)]
    apply tsum_congr
    intro q
    have hq := Counting.out_spec q
    simp only [Measure.dirac_apply' _ (measurableSet_smallBall_raw r v), Set.indicator_apply,
      Pi.one_apply]
    by_cases hb : Quotient.out q.val ∈ smallBallEvent r v
    · rw [Measure.dirac_apply' _ hm]
      simp [smallBallMonogon, hq.1, hq.2, hb]
    · rw [Measure.dirac_apply' _ hm]
      simp [smallBallMonogon, hb]
  unfold uniformLaw
  simp only [Measure.smul_apply, smul_eq_mul, hc]

private lemma ncard_triangulations_ne_zero {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    (triangulations n p).ncard ≠ 0 := by
  have he := enumeration n p hp (by intro h; cases h; omega)
  have hr : 0 < 4 ^ n * p * (2 * p)! * (2 * p + 3 * n - 5)‼ := by positivity
  have hne : 4 * p ! ^ 2 * n ! * (2 * p + n - 1)‼ * (triangulations n p).ncard ≠ 0 := by
    rw [he]
    exact hr.ne'
  exact (Nat.pos_of_ne_zero fun hz => hne (by simp [hz])).ne'

private lemma uniformLaw_univ (n p : ℕ) (hn : 1 ≤ n) (hp : 1 ≤ p) : uniformLaw n p univ = 1 := by
  rw [uniformLaw, Measure.smul_apply, BoltzmannProbability.countingLaw_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast ncard_triangulations_ne_zero hn hp)
    (ENNReal.natCast_ne_top _)

private lemma randomTailCondensed (n : ℕ) : MeasurableSet (ConditionedTail.volumeTail n 1) := by
  have he : ConditionedTail.volumeTail n 1 = ⋃ k : {k // k ∈ Set.Ici n}, exactVolume k 1 := by
    ext T
    simp only [ConditionedTail.volumeTail, exactVolume, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨hfin, hp, hn⟩
      exact ⟨⟨T.innerVertices, hn⟩, hfin, hp, rfl⟩
    · rintro ⟨⟨k, hk⟩, hfin, hp, rfl⟩
      exact ⟨hfin, hp, hk⟩
  rw [he]
  exact MeasurableSet.iUnion fun k => measurableSet_finite_perimeter_innerVertices k 1

private noncomputable def lowRawUnion (n M : ℕ) : Set Triangulation :=
  ⋃ m ∈ Finset.Icc n M, exactVolume m 1

private noncomputable def lowEventUnion (n M : ℕ) (S : Set Triangulation) : Set Triangulation :=
  ⋃ m ∈ Finset.Icc n M, exactVolume m 1 ∩ S

private lemma measure_lowRawUnion (n M : ℕ) :
    boltzmann 1 (lowRawUnion n M) =
      ∑ m ∈ Finset.Icc n M, ENNReal.ofReal (volumeProbability m 1) := by
  have hd : PairwiseDisjoint (↑(Finset.Icc n M) : Set ℕ) (fun m => exactVolume m 1) := by
    intro k _ l _ hkl
    apply Set.disjoint_left.mpr
    rintro T ⟨-, -, hk⟩ ⟨-, -, hl⟩
    exact hkl (hk.symm.trans hl)
  rw [lowRawUnion, measure_biUnion_finset hd
    (fun m _ => measurableSet_finite_perimeter_innerVertices m 1)]
  apply Finset.sum_congr rfl
  intro m _
  exact boltzmann_volume_eq m 1 le_rfl

private lemma measure_lowEventUnion (n M : ℕ) (S : Set Triangulation) (hS : MeasurableSet S) :
    boltzmann 1 (lowEventUnion n M S) =
      ∑ m ∈ Finset.Icc n M, ENNReal.ofReal (volumeProbability m 1) * uniformLaw m 1 S := by
  have hd : PairwiseDisjoint (↑(Finset.Icc n M) : Set ℕ) (fun m => exactVolume m 1 ∩ S) := by
    intro k _ l _ hkl
    apply Set.disjoint_left.mpr
    rintro T ⟨hk, -⟩ ⟨hl, -⟩
    exact hkl (hk.2.2.symm.trans hl.2.2)
  have hm (m : ℕ) (_ : m ∈ Finset.Icc n M) : MeasurableSet (exactVolume m 1 ∩ S) :=
    (measurableSet_finite_perimeter_innerVertices m 1).inter hS
  rw [lowEventUnion, measure_biUnion_finset hd hm]
  apply Finset.sum_congr rfl
  intro m _
  rw [Set.inter_comm, measure_exact_inter m S hS]

private lemma raw_subset_tail (n M : ℕ) : lowRawUnion n M ⊆ ConditionedTail.volumeTail n 1 := by
  intro T hT
  simp only [lowRawUnion, mem_iUnion] at hT
  obtain ⟨m, hm, hfin, hp, hn⟩ := hT
  exact ⟨hfin, hp, (Finset.mem_Icc.mp hm).1.trans_eq hn.symm⟩

private lemma radius_volume_mono {ε δ : ℝ} {A n m : ℕ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hA : 1 ≤ A) (hn : 1 ≤ n) (hnm : n ≤ m) (hm : m ≤ A * n) :
    smallBallMonogon (ε * (n : ℝ) ^ (1 / 4 : ℝ)) (δ * n) ⊆
      smallBallMonogon (ε * ((A + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) *
        ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) (δ * (m + 1)) := by
  have hN : ((m + 1 : ℕ) : ℝ) ≤ ((A + 1 : ℕ) : ℝ) * (n : ℝ) := by
    exact_mod_cast (show m + 1 ≤ (A + 1) * n by nlinarith)
  have hR : ε * ((A + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) * ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤
      ε * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hdiv : (((m + 1 : ℕ) : ℝ) / ((A + 1 : ℕ) : ℝ)) ≤ (n : ℝ) := by
      have hp : (0 : ℝ) < (A + 1 : ℕ) := by positivity
      exact (div_le_iff₀ hp).mpr (by nlinarith)
    have hp := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / ((A + 1 : ℕ) : ℝ))
      hdiv (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hscale : (((m + 1 : ℕ) : ℝ) / ((A + 1 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) =
        ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) * ((A + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.div_rpow (by positivity) (by positivity)]
      rw [show ((A + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) = (((A + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ))⁻¹ by
        apply Real.rpow_neg (by positivity)]
      rw [div_eq_mul_inv]
    rw [hscale] at hp
    calc
      _ = ε * (((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) * ((A + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) := by ring
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hp hε
  exact fun T ⟨hfin, hp, hT⟩ => ⟨hfin, hp, smallBallEvent_mono hR (by
      have hnmR : (n : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hnm
      exact mul_le_mul_of_nonneg_left hnmR hδ) hT⟩

/-- The finite-scale estimate used to derive Lemma 24 from Proposition 23 and Lemma I. -/
theorem smallBall_bound {C : ℝ} (_hC : 0 < C)
    (htail : ∀ n A : ℕ, 1 ≤ n → 1 ≤ A →
      ProbabilityTheory.cond (boltzmann 1) (ConditionedTail.volumeTail n 1)
        (ConditionedTail.volumeTail (A * n) 1) ≤ ENNReal.ofReal (C * (A : ℝ) ^ (-(3 / 2 : ℝ))))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ {A n : ℕ}, 2 ≤ n → 1 ≤ A → ∀ δ : ℝ, 0 ≤ δ →
      boltzmannMonogonAtLeast n (smallBallEvent (ε * (n : ℝ) ^ (1 / 4 : ℝ)) (δ * n)) ≤
        ENNReal.ofReal (C * (A : ℝ) ^ (-(3 / 2 : ℝ))) +
          ⨆ (N : ℕ) (_ : 3 ≤ N), uniformLaw (N - 1) 1
            (smallBallEvent (ε * ((A + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (1 / 4 : ℝ))
              (δ * N)) := by
  intro A n hn hA δ hδ
  let : IsProbabilityMeasure (boltzmann 1) := boltzmannProbability 1 le_rfl
  let U : ℝ≥0∞ := ⨆ (N : ℕ) (_ : 3 ≤ N), uniformLaw (N - 1) 1
    (smallBallEvent (ε * ((A + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (1 / 4 : ℝ)) (δ * N))
  let E : Set Triangulation := smallBallMonogon (ε * (n : ℝ) ^ (1 / 4 : ℝ)) (δ * n)
  have hE : MeasurableSet E := measurableSet_smallBallEvent _ _
  have hlow (m : ℕ) (hm : m ∈ Finset.Icc n (A * n)) :
      boltzmann 1 (exactVolume m 1 ∩ E) ≤ ENNReal.ofReal (volumeProbability m 1) * U := by
    have hmono : E ⊆ smallBallMonogon (ε * ((A + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) *
        ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) (δ * (m + 1)) :=
      radius_volume_mono hε.le hδ hA (by omega) (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
    have hU : uniformLaw m 1 (smallBallMonogon (ε * ((A + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) *
          ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) (δ * (m + 1))) ≤ U := by
      rw [uniformLaw_smallBallMonogon]
      apply le_iSup_of_le (m + 1)
      apply le_iSup_of_le (show 3 ≤ m + 1 by
        have hmn : n ≤ m := (Finset.mem_Icc.mp hm).1
        omega)
      simp only [Nat.add_sub_cancel]
      simp
    rw [uniformLaw_smallBallMonogon] at hU
    calc
      boltzmann 1 (exactVolume m 1 ∩ E) ≤
        boltzmann 1 (exactVolume m 1 ∩ smallBallMonogon (ε * ((A + 1 : ℕ) : ℝ) ^
          (-(1 / 4 : ℝ)) * ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) (δ * (m + 1))) :=
        measure_mono (inter_subset_inter_right _ hmono)
      _ = ENNReal.ofReal (volumeProbability m 1) * uniformLaw m 1
          (smallBallEvent (ε * ((A + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) * ((m + 1 : ℕ) : ℝ) ^
            (1 / 4 : ℝ)) (δ * (m + 1))) := by
            rw [Set.inter_comm, measure_exact_inter m
              (smallBallMonogon (ε * ((A + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) * ((m + 1 : ℕ) : ℝ) ^
                (1 / 4 : ℝ)) (δ * (m + 1))) (measurableSet_smallBallEvent _ _),
              uniformLaw_smallBallMonogon]
      _ ≤ ENNReal.ofReal (volumeProbability m 1) * U := mul_le_mul_right hU _
  have hlow' (m : ℕ) (hm : m ∈ Finset.Icc n (A * n)) :
      ENNReal.ofReal (volumeProbability m 1) * uniformLaw m 1 E ≤
        ENNReal.ofReal (volumeProbability m 1) * U := by
    rw [← measure_exact_inter m E hE]
    simpa only [Set.inter_comm] using hlow m hm
  have hraw : boltzmann 1 (lowRawUnion n (A * n)) ≤ boltzmann 1 (ConditionedTail.volumeTail n 1) :=
    measure_mono (raw_subset_tail n (A * n))
  have htailmem : boltzmann 1 (ConditionedTail.volumeTail n 1) ≠ 0 := by
    obtain ⟨c, hc, hl⟩ := ConditionedTail.tail_lower
    have hpos : 0 < ENNReal.ofReal (c * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
      rw [ENNReal.ofReal_pos]
      positivity
    exact (hpos.trans_le (hl n (by omega))).ne'
  have hcover : ConditionedTail.volumeTail n 1 ∩ E ⊆ ConditionedTail.volumeTail (A * n) 1 ∪
      lowEventUnion n (A * n) E := by
    rintro T ⟨⟨hfin, hp, hnT⟩, hE⟩
    by_cases hm : T.innerVertices ≤ A * n
    · apply Or.inr
      simp only [lowEventUnion, mem_iUnion]
      exact ⟨T.innerVertices, Finset.mem_Icc.mpr ⟨hnT, hm⟩, ⟨hfin, hp, rfl⟩, hE⟩
    · exact Or.inl ⟨hfin, hp, by omega⟩
  have hformula : boltzmannMonogonAtLeast n (smallBallEvent (ε * (n : ℝ) ^ (1 / 4 : ℝ)) (δ * n)) =
      (boltzmann 1 (ConditionedTail.volumeTail n 1))⁻¹ *
        boltzmann 1 (ConditionedTail.volumeTail n 1 ∩ E) := by
    change ProbabilityTheory.cond (boltzmann 1) (ConditionedTail.volumeTail n 1)
      (smallBallEvent (ε * (n : ℝ) ^ (1 / 4 : ℝ)) (δ * n)) = _
    rw [ProbabilityTheory.cond_apply (randomTailCondensed n)]
    congr 2
    ext T
    simp only [ConditionedTail.volumeTail, smallBallMonogon, E, smallBallEvent, mem_inter_iff,
      mem_ofPred_eq]
    aesop
  rw [hformula]
  calc
    _ ≤ (boltzmann 1 (ConditionedTail.volumeTail n 1))⁻¹ *
        (boltzmann 1 (ConditionedTail.volumeTail (A * n) 1) +
          boltzmann 1 (lowEventUnion n (A * n) E)) :=
      mul_le_mul_right ((measure_mono hcover).trans (measure_union_le _ _)) _
    _ ≤ (boltzmann 1 (ConditionedTail.volumeTail n 1))⁻¹ *
        (boltzmann 1 (ConditionedTail.volumeTail (A * n) 1) +
          boltzmann 1 (lowRawUnion n (A * n)) * U) := by
      apply mul_le_mul_right
      apply add_le_add_right
      rw [measure_lowEventUnion _ _ _ hE, measure_lowRawUnion]
      calc
        _ ≤ ∑ m ∈ Finset.Icc n (A * n), ENNReal.ofReal (volumeProbability m 1) * U :=
          Finset.sum_le_sum hlow'
        _ = _ := by rw [← Finset.sum_mul]
    _ = (boltzmann 1 (ConditionedTail.volumeTail n 1))⁻¹ *
          boltzmann 1 (ConditionedTail.volumeTail (A * n) 1) +
        (boltzmann 1 (ConditionedTail.volumeTail n 1))⁻¹ *
          boltzmann 1 (lowRawUnion n (A * n)) * U := by ring
    _ ≤ ENNReal.ofReal (C * (A : ℝ) ^ (-(3 / 2 : ℝ))) + 1 * U := by
      apply add_le_add
      · have hh := htail n A (by omega) hA
        rw [ProbabilityTheory.cond_apply (randomTailCondensed n)] at hh
        have hi : ConditionedTail.volumeTail n 1 ∩ ConditionedTail.volumeTail (A * n) 1 =
            ConditionedTail.volumeTail (A * n) 1 := by
          apply Set.inter_eq_right.mpr
          rintro T ⟨hfin, hp, hm⟩
          exact ⟨hfin, hp, (by nlinarith : n ≤ A * n).trans hm⟩
        rw [hi] at hh
        exact hh
      · apply mul_le_mul_left
        calc
          _ ≤ (boltzmann 1 (ConditionedTail.volumeTail n 1))⁻¹ *
              boltzmann 1 (ConditionedTail.volumeTail n 1) := mul_le_mul_right hraw _
          _ = 1 := ENNReal.inv_mul_cancel htailmem (measure_ne_top _ _)
    _ = _ := by rw [one_mul]

end Lemma24
end StageB
end PlanarMapsGrowthFragmentations
