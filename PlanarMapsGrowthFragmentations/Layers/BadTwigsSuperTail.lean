/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.BadTwigsSuperGeometry
public import PlanarMapsGrowthFragmentations.Layers.BadTwigsSupermartingale
public import PlanarMapsGrowthFragmentations.Layers.BadTwigsTail

/-!
# Layer-time domination and the bad-twig tail bound
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace PlanarMapsGrowthFragmentations
namespace BadTwigs
namespace Super

open PeelingD2 Twigs WithHoles

/-- The adapted process agrees with the original weight under the finite Boltzmann law. -/
theorem taggedProcess_ae_eq_weightProcess {A : PeelingAlgorithm} (hA : A.IsLayers)
    (ε : ℝ) (p n : ℕ) :
    taggedProcess A (ε * p) n =ᵐ[boltzmann p] weightProcess A ε p n := by
  filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T ht
  let : Finite T.Dart := ht.1
  exact total_taggedHoles_eq_weightProcess A ε p T (ends_of_finite reachableRegions hA) n

/-- At each layer time the tagged process dominates the scaled cubic mass of any selected bad
twigs on an exploration that ends. -/
theorem layer_domination {A : PeelingAlgorithm} (hA : A.IsLayers) {p : ℕ} (hp : 1 ≤ p)
    {ε : ℝ} (hε : 0 < ε) (T : Triangulation) (hE : Ends A T) (r : ℕ)
    (S : Set Ulam) (hS : S ⊆ (good A ε p T)ᶜ) :
    ∃ n : ℕ, A.theta r T = n ∧
      cubicMass A p (fun _ => S) T r * ENNReal.ofReal ((p : ℝ) ^ 3 / 6) ≤
        ENNReal.ofReal (taggedProcess A (ε * p) n T) := by
  classical
  obtain ⟨n, hn, -⟩ := theta_spec reachableRegions hA T r
  refine ⟨n, hn, ?_⟩
  obtain ⟨W, hW, hholes⟩ := holes_eq_map_cycleAt reachableRegions hE n
  let c (u : Ulam) := cycleAt A T u n
  let f (u : Ulam) : ℝ≥0∞ := ENNReal.ofReal ((1 / 6 : ℝ) * ((c u).length : ℝ) ^ 3)
  let w (u : Ulam) := holeWeight A ε p T n (c u)
  have he (u : Ulam) :
      ENNReal.ofReal (((A.sizeAtHeight T u r : ℝ) / p) ^ 3) *
        ENNReal.ofReal ((p : ℝ) ^ 3 / 6) = f u := by
    rw [sizeAtHeight_eq_length reachableRegions hA hn, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    dsimp [c]
    field_simp
  have hw (u : Ulam) (hu : u ∈ W) : 0 ≤ w u :=
    (holeWeight_pos hp hε (cycleAt_mem_holes ((hW u).mp hu))).le
  have hsum : (∑' u : S, f u) ≤ ∑ u ∈ W, ENNReal.ofReal (w u) := by
    rw [tsum_subtype, sum_eq_tsum_indicator]
    apply ENNReal.tsum_le_tsum
    intro u
    by_cases hm : u ∈ W
    · have hmem : u ∈ (W : Set Ulam) := hm
      rw [Set.indicator_of_mem hmem]
      by_cases hu : u ∈ S
      · rw [Set.indicator_of_mem hu]
        have hbad : BadHole A ε p T n (c u) := ⟨u, rfl, hS hu⟩
        have hlen : 1 ≤ (c u).length :=
          List.length_pos_iff.mpr ((hW u).mp hm)
        exact ENNReal.ofReal_le_ofReal (by
          simpa only [w, holeWeight, ite_eq_left hbad] using cubic_le_uWeight hlen)
      · rw [Set.indicator_of_notMem hu]
        exact zero_le
    · have hm' : u ∉ (W : Set Ulam) := hm
      have hnil : c u = [] := not_not.mp (mt (hW u).mpr hm)
      rw [Set.indicator_of_notMem hm']
      simp [f, hnil]
  have hmass : cubicMass A p (fun _ => S) T r * ENNReal.ofReal ((p : ℝ) ^ 3 / 6) =
      ∑' u : S, f u := by
    rw [cubicMass, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun u => he u
  rw [hmass, taggedProcess, total_taggedHoles_eq_weightProcess A ε p T hE n]
  refine hsum.trans_eq ?_
  rw [← ENNReal.ofReal_sum_of_nonneg hw]
  congr 1
  unfold weightProcess
  change (W.val.map w).sum =
    (((A.explore T n).holes : Multiset (List T.Dart)).map (holeWeight A ε p T n)).sum
  rw [hholes, Multiset.map_map]
  rfl

/-- The expected initial tagged weight is at most `3 ε p³`. -/
theorem initial_integral_le (A : PeelingAlgorithm) {p : ℕ} (hp : 1 ≤ p)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    (∫ T, taggedProcess A (ε * p) 0 T ∂boltzmann p) ≤ 3 * ε * (p : ℝ) ^ 3 := by
  let := boltzmannProbability p hp
  have hbp : ε * (p : ℝ) < p := mul_lt_of_lt_one_left (by positivity) hε'
  have he : taggedProcess A (ε * p) 0 =ᵐ[boltzmann p] fun _ => ε * p * volumeWeight p := by
    filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T ht
    rw [taggedProcess_zero A (by rwa [ht.2]), ht.2]
  rw [integral_congr_ae he, integral_const, probReal_univ, one_smul]
  exact volumeWeight_le_cubic_mul hp hε.le

private theorem cubicMass_congr {A : PeelingAlgorithm} {p : ℕ} {S R : Triangulation → Set Ulam}
    {T : Triangulation} (h : S T = R T) (r : ℕ) :
    cubicMass A p S T r = cubicMass A p R T r :=
  congrArg (fun V : Set Ulam =>
    ∑' u : V, ENNReal.ofReal (((A.sizeAtHeight T u r : ℝ) / p) ^ 3)) h

private theorem selected_bad_tail {A : PeelingAlgorithm} (hA : A.IsLayers)
    {p : ℕ} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    {δ : ℝ} (hδ : 0 < δ) (S : Triangulation → Set Ulam)
    (hS : ∀ T, S T ⊆ (good A ε p T)ᶜ) :
    boltzmann p (crossingEvent A p S δ) ≤ ENNReal.ofReal (18 * ε / δ) := by
  classical
  let R (T : Triangulation) : Set Ulam := if Ends A T then S T else ∅
  have hEq : crossingEvent A p S δ =ᵐ[boltzmann p] crossingEvent A p R δ := by
    filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T ht
    let : Finite T.Dart := ht.1
    have hE := ends_of_finite reachableRegions hA (T := T)
    have hr : R T = S T := ite_eq_left hE
    have hc (r : ℕ) : cubicMass A p R T r = cubicMass A p S T r := cubicMass_congr hr r
    simp only [crossingEvent, Set.mem_ofPred_eq, hc]
  rw [measure_congr hEq]
  have hbp : ε * (p : ℝ) < p := mul_lt_of_lt_one_left (by positivity) hε'
  have hb : 0 ≤ ε * (p : ℝ) := by positivity
  apply crossing_probability_bound R hp hε hδ (taggedProcess_supermartingale A hp hb hbp)
    (taggedProcess_nonneg A hb) (initial_integral_le A hp hε hε')
  intro T r
  by_cases hE : Ends A T
  · have hr : R T = S T := ite_eq_left hE
    have hc : cubicMass A p R T r = cubicMass A p (fun _ => S T) T r := cubicMass_congr hr r
    simpa only [hc] using layer_domination hA hp hε T hE r (S T) (hS T)
  · obtain ⟨n, hn, -⟩ := theta_spec reachableRegions hA T r
    have hr : R T = ∅ := ite_eq_right hE
    have hc : cubicMass A p R T r = cubicMass A p (fun _ => ∅) T r := cubicMass_congr hr r
    refine ⟨n, hn, ?_⟩
    rw [hc]
    simp [cubicMass]

end Super

/-- The bad-twig cubic tail has probability at most `18 ε / δ`. -/
theorem bad_twig_tail_bound {A : PeelingAlgorithm} (hA : A.IsLayers)
    {p : ℕ} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) {δ : ℝ} (hδ : 0 < δ) :
    boltzmann p {T | ENNReal.ofReal δ <
      ⨆ r, ∑' u : ↥(good A ε p T)ᶜ,
        ENNReal.ofReal (((A.sizeAtHeight T u r : ℝ) / p) ^ 3)} ≤
      ENNReal.ofReal (18 * ε / δ) :=
  Super.selected_bad_tail hA hp hε hε' hδ (fun T => (good A ε p T)ᶜ) fun _ => Subset.rfl

/-- The bad twigs outside the block in Lemma 22 obey the same cubic tail bound. -/
theorem bad_outside_block_tail_bound {A : PeelingAlgorithm} (hA : A.IsLayers) (k : ℕ)
    {p : ℕ} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) {δ : ℝ} (hδ : 0 < δ) :
    boltzmann p {T | ENNReal.ofReal δ <
      ⨆ r, ∑' u : ↥((ulamBlock k)ᶜ ∩ (good A ε p T)ᶜ),
        ENNReal.ofReal (((A.sizeAtHeight T u r : ℝ) / p) ^ 3)} ≤
      ENNReal.ofReal (18 * ε / δ) :=
  Super.selected_bad_tail hA hp hε hε' hδ
    (fun T => (ulamBlock k)ᶜ ∩ (good A ε p T)ᶜ) fun _ => inter_subset_right

/-- The full tail term of Lemma 22 is bounded by the good-twig escape probability plus the
bad-twig bound. -/
theorem outside_block_tail_le {A : PeelingAlgorithm} (hA : A.IsLayers) (k : ℕ)
    {p : ℕ} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) {δ : ℝ} (hδ : 0 < δ) :
    boltzmann p {T | ENNReal.ofReal δ <
      ⨆ r, ∑' u : ↥(ulamBlock k)ᶜ, ENNReal.ofReal (((A.sizeAtHeight T u r : ℝ) / p) ^ 3)} ≤
      boltzmann p {T | ¬good A ε p T ⊆ ulamBlock k} + ENNReal.ofReal (18 * ε / δ) := by
  let E := {T | ¬good A ε p T ⊆ ulamBlock k}
  let B := crossingEvent A p (fun T => (ulamBlock k)ᶜ ∩ (good A ε p T)ᶜ) δ
  refine (measure_mono (t := E ∪ B) ?_).trans
    ((measure_union_le E B).trans (add_le_add_right (bad_outside_block_tail_bound
      hA k hp hε hε' hδ) _))
  intro T hT
  by_cases h : good A ε p T ⊆ ulamBlock k
  · right
    have he : (ulamBlock k)ᶜ = (ulamBlock k)ᶜ ∩ (good A ε p T)ᶜ :=
      Subset.antisymm (fun _ hu => ⟨hu, fun hg => hu (h hg)⟩) inter_subset_left
    change ENNReal.ofReal δ < ⨆ r, cubicMass A p (fun T =>
      (ulamBlock k)ᶜ ∩ (good A ε p T)ᶜ) T r
    have hc (r : ℕ) : cubicMass A p (fun T => (ulamBlock k)ᶜ ∩ (good A ε p T)ᶜ) T r =
        cubicMass A p (fun _ => (ulamBlock k)ᶜ) T r := Super.cubicMass_congr he.symm r
    simp only [hc]
    exact hT
  · exact Or.inl h

end BadTwigs
end PlanarMapsGrowthFragmentations
