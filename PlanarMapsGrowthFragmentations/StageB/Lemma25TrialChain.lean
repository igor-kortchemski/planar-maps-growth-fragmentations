/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.Lemma25LargestBounds
public import PlanarMapsGrowthFragmentations.StageB.Lemma25TrialEvents

/-!
# The two finite-trial bounds under the marked cylinder law
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Classical ENNReal

universe u

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

open LargestTrial

/-- The marked cylinder law of a chain with initial perimeter b. -/
def HasLargestCylinderLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (b : ℕ) (X Y : Ω → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (x y : ℕ → ℕ), x 0 = b →
    μ {ω | (∀ i ≤ n, X ω i = x i) ∧ ∀ i < n, Y ω i = y i} =
      ENNReal.ofReal (∏ i ∈ Finset.range n, markedKernel (x i) (x (i + 1), y i))

/-- The cylinder law implies the one-step mass factorization on marked prefixes. -/
theorem largest_prefix_step {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {b : ℕ} {X Y : Ω → ℕ → ℕ}
    (hLaw : HasLargestCylinderLaw μ b X Y) (hX : Measurable fun ω => X ω 0) :
    let W := fun (ω : Ω) (i : ℕ) => (X ω (i + 1), Y ω i)
    ∀ i x a, μ (pathPrefix W i x ∩ markEvent W i a) =
      μ (pathPrefix W i x) * ENNReal.ofReal (markedKernel (current b i x) a) := by
  intro W i x a
  have hb : ∀ᵐ ω ∂μ, X ω 0 = b := by
    have h := hLaw 0 (fun _ => b) (fun _ => 0) rfl
    have he : {ω | (∀ j ≤ (0 : ℕ), X ω j = b) ∧ ∀ j < (0 : ℕ), Y ω j = 0} =
        {ω | X ω 0 = b} := by simp
    rw [he, Finset.range_zero, Finset.prod_empty, ENNReal.ofReal_one] at h
    exact (mem_ae_iff_prob_eq_one (hX (measurableSet_singleton b))).mpr h
  have hpref (i : ℕ) (x : ℕ → ℕ × ℕ) :
      μ (pathPrefix W i x) =
        ENNReal.ofReal (∏ j ∈ Finset.range i, markedKernel (current b j x) (x j)) := by
    have he : pathPrefix W i x =ᵐ[μ] {ω |
        (∀ j ≤ i, X ω j = current b j x) ∧ ∀ j < i, Y ω j = (x j).2} := by
      filter_upwards [hb] with ω hω
      apply propext
      change (∀ j < i, W ω j = x j) ↔ _
      constructor
      · intro h
        constructor
        · intro j hj
          cases j with
          | zero => simpa [current] using hω
          | succ j =>
            have hh := congrArg Prod.fst (h j (by omega))
            simpa [current, W] using hh
        · intro j hj
          exact congrArg Prod.snd (h j hj)
      · intro h j hj
        exact Prod.ext (by
          have hh := h.1 (j + 1) (by omega)
          simpa [current, W] using hh)
          (h.2 j hj)
    rw [measure_congr he, hLaw _ _ _ (by simp [current])]
    congr 1
  have hcur (j : ℕ) (hj : j ≤ i) :
      current b j (Function.update x i a) = current b j x := by
    by_cases h : j = 0
    · simp [current, h]
    · simp [current, h, Function.update_of_ne (show j - 1 ≠ i by omega)]
  rw [LargestTrial.prefix_extend W i x a, hpref, hpref, Finset.prod_range_succ,
    Function.update_self, hcur i le_rfl]
  have he : (∏ j ∈ Finset.range i,
      markedKernel (current b j (Function.update x i a)) (Function.update x i a j)) =
      ∏ j ∈ Finset.range i, markedKernel (current b j x) (x j) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [hcur j hj'.le, Function.update_of_ne (by omega)]
  rw [he, ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ =>
    K1Weights.markedKernel_nonneg partitionFunction _ _)]

/-- The upcrossing event in the marked locally largest chain has a uniform positive probability. -/
theorem probability_hitLargest :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : ℕ, 16 ≤ p → ∃ n : ℕ,
      ∀ b : ℕ, p ≤ 2 * b → b ≤ p →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X Y : Ω → ℕ → ℕ), (Measurable fun ω => X ω 0) →
      (∀ i, Measurable fun ω => (X ω (i + 1), Y ω i)) →
      HasLargestCylinderLaw μ b X Y →
      ENNReal.ofReal ε ≤ μ ((hitLargest p).event (fun ω i => (X ω (i + 1), Y ω i)) n 0 b) := by
  obtain ⟨ε, hε, hb⟩ := hitLargest_success
  refine ⟨ε, hε, fun p hp => ?_⟩
  obtain ⟨n, hn⟩ := hb p hp
  refine ⟨n, fun b hb₁ hb₂ {Ω} [_] μ [_] X Y hX hmeas hlaw => ?_⟩
  let W := fun (ω : Ω) i => (X ω (i + 1), Y ω i)
  have he := (hitLargest p).measure_event W μ hmeas b
    (largest_prefix_step hlaw hX) (fun z k hk => by simp [hitLargest] at hk)
    n 0 (fun _ => (0, 0))
  simp only [pathPrefix, Nat.not_lt_zero, false_implies, implies_true, ofPred_true, current,
    ↓reduceIte, univ_inter, measure_univ, one_mul] at he
  exact (ENNReal.ofReal_le_ofReal (hn b hb₁ hb₂)).trans_eq he.symm

/-- The daughter event in the marked locally largest chain has a uniform positive probability. -/
theorem probability_daughterLargest :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : ℕ, 1 ≤ p → ∃ n : ℕ,
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X Y : Ω → ℕ → ℕ), (Measurable fun ω => X ω 0) →
      (∀ i, Measurable fun ω => (X ω (i + 1), Y ω i)) →
      HasLargestCylinderLaw μ (32 * p) X Y →
      ENNReal.ofReal ε ≤
        μ ((daughterLargest p).event (fun ω i => (X ω (i + 1), Y ω i)) n 0 (32 * p)) := by
  obtain ⟨ε, hε, hb⟩ := daughterLargest_success
  refine ⟨ε, hε, fun p hp => ?_⟩
  obtain ⟨n, hn⟩ := hb p hp
  refine ⟨n, fun {Ω} [_] μ [_] X Y hX hmeas hlaw => ?_⟩
  let W := fun (ω : Ω) i => (X ω (i + 1), Y ω i)
  have he := (daughterLargest p).measure_event W μ hmeas (32 * p)
    (largest_prefix_step hlaw hX) (fun _ k hk => by
      change k ∈ Finset.Ico p (2 * p + 1) at hk
      exact (Finset.mem_Ico.mp hk).1) n 0 (fun _ => (0, 0))
  simp only [pathPrefix, Nat.not_lt_zero, false_implies, implies_true, ofPred_true, current,
    ↓reduceIte, univ_inter, measure_univ, one_mul] at he
  exact (ENNReal.ofReal_le_ofReal hn).trans_eq he.symm

end Lemma25Node
end PlanarMapsGrowthFragmentations
