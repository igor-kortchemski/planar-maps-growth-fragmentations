/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.Lemma25TrialChain
public import PlanarMapsGrowthFragmentations.Proofs.Lemma13PerimeterLaw

/-!
# Uniform hitting and daughter-production probabilities in finite Boltzmann maps
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

open LargestTrial PeelingD2 WithHoles

private theorem hit_event_spec {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℕ → ℕ)
    (p n i : ℕ) {ω : Ω}
    (h : ω ∈ (hitLargest p).event (fun ω i => (X ω (i + 1), Y ω i)) n i (X ω i)) :
    ∃ j, i ≤ j ∧ j ≤ i + n ∧ X ω j = p := by
  induction n generalizing i with
  | zero =>
    by_cases hl : (hitLargest p).live (X ω i)
    · simp only [LargestTrial.event, ite_eq_left hl] at h
      exact (Set.notMem_empty ω h).elim
    · by_cases ht : X ω i = p
      · exact ⟨i, le_rfl, by omega, ht⟩
      · simp [LargestTrial.event, hitLargest, ht] at h
  | succ n ih =>
    simp only [LargestTrial.event] at h
    by_cases hl : (hitLargest p).live (X ω i)
    · rw [ite_eq_left hl] at h
      rcases h with hw | hg | hs
      · simp [hitLargest] at hw
      · have he : X ω (i + 1) = X ω i + 1 := congrArg Prod.fst hg.1
        obtain ⟨j, hj, hj', hp⟩ := ih (i + 1) (he.symm ▸ hg.2)
        exact ⟨j, by omega, by omega, hp⟩
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hs
        obtain ⟨_, hk⟩ := Set.mem_iUnion.mp hk
        have he : X ω (i + 1) = X ω i - k := congrArg Prod.fst hk.1
        obtain ⟨j, hj, hj', hp⟩ := ih (i + 1) (he.symm ▸ hk.2)
        exact ⟨j, by omega, by omega, hp⟩
    · rw [ite_eq_right hl] at h
      split at h
      · exact ⟨i, le_rfl, by omega, by assumption⟩
      · exact (Set.notMem_empty ω h).elim

private theorem daughter_event_spec {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℕ → ℕ)
    {p : ℕ} (_hp : 1 ≤ p) (n i : ℕ) {ω : Ω}
    (h : ω ∈ (daughterLargest p).event (fun ω i => (X ω (i + 1), Y ω i)) n i (X ω i)) :
    ∃ j, i ≤ j ∧ j < i + n ∧
      (∀ k, i ≤ k → k ≤ j + 1 → 16 * p ≤ X ω k ∧ X ω k ≤ 64 * p) ∧
      p + 1 ≤ Y ω j ∧ Y ω j ≤ 2 * p + 1 ∧ X ω (j + 1) = X ω j - (Y ω j - 1) := by
  induction n generalizing i with
  | zero => simp [LargestTrial.event, daughterLargest] at h
  | succ n ih =>
    by_cases hl : (daughterLargest p).live (X ω i)
    · have hband : 18 * p < X ω i ∧ X ω i < 46 * p := hl
      have liftBand (j : ℕ)
          (hb : ∀ k, i + 1 ≤ k → k ≤ j + 1 → 16 * p ≤ X ω k ∧ X ω k ≤ 64 * p) :
          ∀ k, i ≤ k → k ≤ j + 1 → 16 * p ≤ X ω k ∧ X ω k ≤ 64 * p := by
        intro k hk hk'
        by_cases he : k = i
        · subst k
          omega
        · exact hb k (by omega) hk'
      simp only [LargestTrial.event, ite_eq_left hl] at h
      rcases h with hw | hg | hs
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hw
        obtain ⟨hk, hm⟩ := Set.mem_iUnion.mp hk
        change k ∈ Finset.Ico p (2 * p + 1) at hk
        obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.mp hk
        have hx : X ω (i + 1) = X ω i - k := congrArg Prod.fst hm
        have hy : Y ω i = k + 1 := congrArg Prod.snd hm
        refine ⟨i, le_rfl, by omega, liftBand i (fun j hj hj' => ?_), by omega, by omega, ?_⟩
        · have hj0 : j = i + 1 := by omega
          rw [hj0, hx]
          omega
        · omega
      · have he : X ω (i + 1) = X ω i + 1 := congrArg Prod.fst hg.1
        obtain ⟨j, hj, hj', hb, hr⟩ := ih (i + 1) (he.symm ▸ hg.2)
        exact ⟨j, by omega, by omega, liftBand j hb, hr⟩
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hs
        obtain ⟨_, hk⟩ := Set.mem_iUnion.mp hk
        have he : X ω (i + 1) = X ω i - k := congrArg Prod.fst hk.1
        obtain ⟨j, hj, hj', hb, hr⟩ := ih (i + 1) (he.symm ▸ hk.2)
        exact ⟨j, by omega, by omega, liftBand j hb, hr⟩
    · simp only [LargestTrial.event, ite_eq_right hl] at h
      simp [daughterLargest] at h

private theorem map_chain_start (A : PeelingAlgorithm) (b : ℕ) :
    ∀ᵐ T ∂boltzmann b, (A.cycle T [] 0).length = b := by
  filter_upwards [BoltzmannProbability.ae_finite_perimeter b] with T ht
  simp [PeelingAlgorithm.cycle, PeelingAlgorithm.twigStart, PeelingAlgorithm.twigFrom,
    ht.2, length_boundary]

/-- D2 upcrossing, with a finite horizon that is uniform over the allowed starting perimeters. -/
theorem boltzmann_largest_hits :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : ℕ, 16 ≤ p → ∃ n : ℕ,
      ∀ b : ℕ, p ≤ 2 * b → b ≤ p → ∀ A : PeelingAlgorithm, A.IsLayers →
      ENNReal.ofReal ε ≤ boltzmann b {T | ∃ j ≤ n, (A.cycle T [] j).length = p} := by
  obtain ⟨ε, hε, h⟩ := probability_hitLargest
  refine ⟨ε, hε, fun p hp => ?_⟩
  obtain ⟨n, hn⟩ := h p hp
  refine ⟨n, fun b hb₁ hb₂ A hA => ?_⟩
  have hb : 1 ≤ b := by omega
  let := boltzmannProbability b hb
  let X := fun T i => (A.cycle T [] i).length
  let Y := fun T i => A.daughterSize T [] i
  have hm (i : ℕ) : Measurable fun T => X T i :=
    (Lemma13Geometry.measurable_rootState hA i).fst
  have hy (i : ℕ) : Measurable fun T => Y T i := Lemma13Geometry.measurable_daughterSize hA i
  have hLaw : HasLargestCylinderLaw (boltzmann b) b X Y :=
    locallyLargestChain A (fun T _ hn => IsLayers.holes_of_next_none hA hn) b hb
  refine (hn b hb₁ hb₂ (boltzmann b) X Y (hm 0)
    (fun i => (hm (i + 1)).prodMk (hy i)) hLaw).trans (measure_mono_ae ?_)
  filter_upwards [map_chain_start A b] with T hT hmem
  change X T 0 = b at hT
  have hspec := hit_event_spec X Y p n 0 (ω := T) (by rwa [hT])
  obtain ⟨j, _, hj, hj'⟩ := hspec
  exact ⟨j, by simpa using hj, hj'⟩

/-- D2 daughter production, with the whole accepted path staying in the prescribed band,
including the step on which the daughter is produced. -/
theorem boltzmann_largest_daughter :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : ℕ, 1 ≤ p → ∃ n : ℕ,
      ∀ A : PeelingAlgorithm, A.IsLayers →
      ENNReal.ofReal ε ≤ boltzmann (32 * p) {T | ∃ j < n,
        (∀ k ≤ j + 1, 16 * p ≤ (A.cycle T [] k).length ∧
          (A.cycle T [] k).length ≤ 64 * p) ∧
        p + 1 ≤ A.daughterSize T [] j ∧ A.daughterSize T [] j ≤ 2 * p + 1 ∧
        (A.cycle T [] (j + 1)).length = (A.cycle T [] j).length -
          (A.daughterSize T [] j - 1)} := by
  obtain ⟨ε, hε, h⟩ := probability_daughterLargest
  refine ⟨ε, hε, fun p hp => ?_⟩
  obtain ⟨n, hn⟩ := h p hp
  refine ⟨n, fun A hA => ?_⟩
  have hb : 1 ≤ 32 * p := by omega
  let := boltzmannProbability (32 * p) hb
  let X := fun T i => (A.cycle T [] i).length
  let Y := fun T i => A.daughterSize T [] i
  have hm (i : ℕ) : Measurable fun T => X T i :=
    (Lemma13Geometry.measurable_rootState hA i).fst
  have hy (i : ℕ) : Measurable fun T => Y T i := Lemma13Geometry.measurable_daughterSize hA i
  have hLaw : HasLargestCylinderLaw (boltzmann (32 * p)) (32 * p) X Y :=
    locallyLargestChain A (fun T _ hn => IsLayers.holes_of_next_none hA hn) _ hb
  refine (hn (boltzmann (32 * p)) X Y (hm 0) (fun i => (hm (i + 1)).prodMk (hy i)) hLaw).trans
    (measure_mono_ae ?_)
  filter_upwards [map_chain_start A (32 * p)] with T hT hmem
  change X T 0 = 32 * p at hT
  have hspec := daughter_event_spec X Y hp n 0 (ω := T) (by rwa [hT])
  obtain ⟨j, _, hj, hband, hmark⟩ := hspec
  exact ⟨j, by simpa using hj, fun k hk => hband k (Nat.zero_le k) hk, hmark⟩

end Lemma25Node
end PlanarMapsGrowthFragmentations
