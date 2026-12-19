/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition15Mass
public import PlanarMapsGrowthFragmentations.Proofs.Proposition15Maximal
public import PlanarMapsGrowthFragmentations.Results.Lemma14
public import PlanarMapsGrowthFragmentations.Results.Proposition7

/-!
# Proposition 15
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Classical Topology

namespace PlanarMapsGrowthFragmentations
namespace Proposition15Node

open WithHoles PeelingD2 Proposition3Finite MartingaleNode

private def stopsAt (A : PeelingAlgorithm) (k : ℕ) : Set Triangulation :=
  {T | (∀ i < k, A.next T (A.explore T i) ≠ none) ∧ A.next T (A.explore T k) = none}

private theorem mem_stopsAt {A : PeelingAlgorithm} {k : ℕ} {T : Triangulation}
    (h : T ∈ stopsAt A k) : A.stopTime T = k := by
  obtain ⟨hmin, hk⟩ := h
  have hex : ∃ n, A.next T (A.explore T n) = none := ⟨k, hk⟩
  let _ : DecidablePred (fun n => A.next T (A.explore T n) = none) :=
    fun _ => Classical.propDecidable _
  have he : Nat.find hex = k := (Nat.find_eq_iff hex).mpr ⟨hk, hmin⟩
  rw [PeelingAlgorithm.stopTime, firstTime, dite_eq_left hex]
  exact congrArg (fun n : ℕ => (n : WithTop ℕ)) he

private theorem stopsAt_measurable (A : PeelingAlgorithm) (k : ℕ) :
    MeasurableSet[(resume A k).filtration k] (stopsAt A k) := by
  let B := resume A k
  obtain ⟨I, hI, U, hU⟩ := eq_iUnion_history B k (stopsAt A k) (fun T V h => by
    change (B.explore T k).Same (B.explore V k) at h
    rw [resume_prefix A T k le_rfl, resume_prefix A V k le_rfl] at h
    obtain ⟨f, hf⟩ := h
    have hnext (i : ℕ) (hi : i ≤ k) :
        A.next V (A.explore V i) = none ↔ A.next T (A.explore T i) = none := by
      rw [explore_next_eq_of_le reachableRegions A hi hf, Option.map_eq_none_iff]
    simp only [stopsAt, mem_ofPred_eq, hnext k le_rfl]
    exact and_congr_left fun _ =>
      forall₂_congr fun i hi => (not_congr (hnext i hi.le)).symm)
  rw [hU]
  exact MeasurableSet.iUnion fun i =>
    measurableSet_filtration_history measurableSet_history B k (U i)

private theorem stopsAt_disjoint (A : PeelingAlgorithm) :
    Pairwise (fun i j => Disjoint (stopsAt A i) (stopsAt A j)) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun T hi hj => hij ?_
  exact WithTop.coe_injective ((mem_stopsAt hi).symm.trans (mem_stopsAt hj))

private theorem exists_stopsAt {A : PeelingAlgorithm} {T : Triangulation} [Finite T.Dart] :
    ∃ k, T ∈ stopsAt A k := by
  obtain ⟨k, hk⟩ : ∃ k, A.next T (A.explore T k) = none := by
    by_contra! h
    simpa [PeelingAlgorithm.stopTime, firstTime, h] using stopTime_lt_top A T
  have hex : ∃ k, A.next T (A.explore T k) = none := ⟨k, hk⟩
  exact ⟨Nat.find hex, (fun _ hi => Nat.find_min hex hi), Nat.find_spec hex⟩

/-- The event that the normalized cubic mass exceeds the threshold at some height. -/
def lostEvent (A : PeelingAlgorithm) (p : ℕ) (δ : ℝ) : Set Triangulation :=
  {T | ENNReal.ofReal δ <
    ⨆ r, (∑' c : T.lostCycles (A.final T) r, ((c : Set T.Dart).ncard : ℝ≥0∞) ^ 3) /
      (p : ℝ≥0∞) ^ 3}

private theorem final_eq_explore {A : PeelingAlgorithm} {T : Triangulation} {k : ℕ}
    (hk : T ∈ stopsAt A k) : A.final T = A.explore T k := by
  rw [PeelingAlgorithm.final, mem_stopsAt hk]
  rfl

/-- The probability of a large lost mass is bounded by the cut's expected cycle weight
divided by the cubic mass threshold times the lower weight comparison. -/
theorem lost_probability_bound {A : PeelingAlgorithm} {b : ℝ} (hA : A.IsLayersFrozenBelow b)
    {p : ℕ} (hp : 1 ≤ p) {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a)
    (hweight : ∀ ℓ : ℕ, 1 ≤ ℓ → a * (ℓ : ℝ) ^ 3 ≤ cycleWeight ℓ) :
    boltzmann p (lostEvent A p δ) ≤
      ((∫⁻ T, ENNReal.ofReal ((A.final T).holes.map fun c => cycleWeight c.length).sum
        ∂boltzmann p) / (p : ℝ≥0∞) ^ 3) / ENNReal.ofReal (a * δ) := by
  let := boltzmannProbability p hp
  let μ := boltzmann p
  let P := (p : ℝ≥0∞) ^ 3
  let W (T : Triangulation) :=
    ENNReal.ofReal ((A.final T).holes.map fun c => cycleWeight c.length).sum
  let threshold : ℝ≥0 := ⟨a * δ * (p : ℝ) ^ 3, by positivity⟩
  let hit (k : ℕ) : Set Triangulation :=
    {T | ∃ n : ℕ, (threshold : ℝ) ≤ (resume A k).M (k + n) T} ∩ stopsAt A k
  have hP0 : P ≠ 0 := by dsimp [P]; positivity
  have hPtop : P ≠ ⊤ := by dsimp [P]; finiteness
  have hthreshold : (threshold : ℝ≥0∞) = ENNReal.ofReal (a * δ) * P := by
    rw [← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal (a * δ * (p : ℝ) ^ 3) = _
    rw [ENNReal.ofReal_mul (mul_nonneg ha.le hδ.le),
      ENNReal.ofReal_pow (Nat.cast_nonneg p), ENNReal.ofReal_natCast]
  have hsub : ∀ᵐ T ∂μ, T ∈ lostEvent A p δ → T ∈ ⋃ k, hit k := by
    filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T ht hT
    let := ht.1
    obtain ⟨k, hk⟩ := exists_stopsAt (A := A) (T := T)
    have hlt : ENNReal.ofReal δ < ⨆ r,
        (∑' c : T.lostCycles (A.explore T k) r, ((c : Set T.Dart).ncard : ℝ≥0∞) ^ 3) / P := by
      rw [← final_eq_explore hk]
      exact hT
    obtain ⟨r, hr⟩ := lt_iSup_iff.mp hlt
    obtain ⟨n, hn, hmass⟩ := lost_mass_le hA hk.1 r ha.le hweight
    have hm : (threshold : ℝ≥0∞) ≤ ENNReal.ofReal ((resume A k).M n T) := by
      have h := (ENNReal.lt_div_iff_mul_lt (Or.inl hP0) (Or.inl hPtop)).mp hr
      rw [hthreshold, ENNReal.ofReal_mul ha.le, mul_assoc]
      exact (mul_le_mul_right h.le _).trans hmass
    apply Set.mem_iUnion.mpr
    refine ⟨k, ⟨⟨n - k, ?_⟩, hk⟩⟩
    rw [Nat.add_sub_of_le hn]
    apply (ENNReal.ofReal_le_ofReal_iff ((proposition7 (resume A k) p hp).1 n T)).mp
    rwa [ENNReal.ofReal_coe_nnreal]
  have hS (k : ℕ) : MeasurableSet (stopsAt A k) :=
    (resume A k).filtration.le k _ (stopsAt_measurable A k)
  have hbound (k : ℕ) : (threshold : ℝ≥0∞) * μ (hit k) ≤ ∫⁻ T in stopsAt A k, W T ∂μ := by
    obtain ⟨hnonneg, -, hm⟩ := proposition7 (resume A k) p hp
    have h := maximal_on_history hm hnonneg k (stopsAt_measurable A k) threshold
    change _ ≤ ∫⁻ T in stopsAt A k, _ ∂μ at h
    refine h.trans_eq (lintegral_congr_ae ?_)
    apply (ae_restrict_iff' (hS k)).mpr
    apply Eventually.of_forall
    intro T hT
    simp [W, PeelingAlgorithm.M, resume_prefix A T k le_rfl, final_eq_explore hT]
  have hmul : (threshold : ℝ≥0∞) * μ (lostEvent A p δ) ≤ ∫⁻ T, W T ∂μ := by
    calc
      _ ≤ (threshold : ℝ≥0∞) * μ (⋃ k, hit k) :=
        mul_le_mul_right (measure_mono_ae hsub) _
      _ ≤ (threshold : ℝ≥0∞) * ∑' k, μ (hit k) :=
        mul_le_mul_right (measure_iUnion_le _) _
      _ ≤ ∑' k, ∫⁻ T in stopsAt A k, W T ∂μ := by
        rw [← ENNReal.tsum_mul_left]
        exact ENNReal.tsum_le_tsum hbound
      _ = ∫⁻ T in ⋃ k, stopsAt A k, W T ∂μ :=
        (lintegral_iUnion hS (stopsAt_disjoint A) W).symm
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
  change μ (lostEvent A p δ) ≤ ((∫⁻ T, W T ∂μ) / P) / ENNReal.ofReal (a * δ)
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (mul_pos ha hδ)).ne')
    (Or.inl ENNReal.ofReal_ne_top), ENNReal.le_div_iff_mul_le (Or.inl hP0) (Or.inl hPtop)]
  rw [hthreshold] at hmul
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hmul

/-- Proposition 15 follows by applying the uniform cut estimate of Lemma 14. -/
theorem law : Proposition15 := by
  intro A hA δ hδ
  let a : ℝ := √6 / (18 * √Real.pi)
  have ha : 0 < a := by dsimp [a]; positivity
  have hweight (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
      a * (ℓ : ℝ) ^ 3 ≤ cycleWeight ℓ :=
    (K1Weights.cycleWeight_comparison partitionFunction hℓ).1
  let F (ε : ℝ) := ⨆ (p : ℕ) (_ : 1 ≤ p), boltzmann p (lostEvent (A (ε * p)) p δ)
  let G (ε : ℝ) := ⨆ (p : ℕ) (_ : 1 ≤ p), (∫⁻ T,
    ENNReal.ofReal (((A (ε * p)).final T).holes.map fun c => cycleWeight c.length).sum
      ∂boltzmann p) / (p : ℝ≥0∞) ^ 3
  change Tendsto F (𝓝[>] 0) (𝓝 0)
  have hG : Tendsto G (𝓝[>] 0) (𝓝 0) := lemma14 A hA
  have hb (ε : ℝ) : F ε ≤ G ε / ENNReal.ofReal (a * δ) := by
    apply iSup_le
    intro p
    apply iSup_le
    intro hp
    refine (lost_probability_bound (hA (ε * p)) hp hδ ha hweight).trans
      (ENNReal.div_le_div_right ?_ _)
    change _ ≤ ⨆ p, ⨆ (_ : 1 ≤ p), _
    apply le_iSup_of_le p
    exact le_iSup_of_le hp le_rfl
  have hne : (ENNReal.ofReal (a * δ))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (mul_pos ha hδ)).ne'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    _ (fun _ => zero_le) hb
  simpa only [div_eq_mul_inv, zero_mul] using ENNReal.Tendsto.mul_const hG (Or.inr hne)

end Proposition15Node
end PlanarMapsGrowthFragmentations
