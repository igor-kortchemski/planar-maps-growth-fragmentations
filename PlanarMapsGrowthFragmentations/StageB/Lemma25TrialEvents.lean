/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.Lemma25TrialWeights
public import Mathlib.MeasureTheory.Measure.Basic

/-!
# Realizing the trial weights as marked path events
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Classical ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

namespace LargestTrial

variable (R : LargestTrial) {Ω : Type*} [MeasurableSpace Ω]

/-- At time i the mark records the next perimeter and the daughter perimeter. -/
def markEvent (W : Ω → ℕ → ℕ × ℕ) (i : ℕ) (x : ℕ × ℕ) : Set Ω := {ω | W ω i = x}

/-- Accepted paths with at most n steps starting at time i in state z. -/
noncomputable def event (R : LargestTrial) (W : Ω → ℕ → ℕ × ℕ) :
    ℕ → ℕ → ℕ → Set Ω
  | 0 => fun _ z => if R.live z then ∅ else if R.target z then univ else ∅
  | n + 1 => fun i z =>
    if R.live z then
      (⋃ k ∈ R.winning z, markEvent W i (z - k, k + 1)) ∪
        ((markEvent W i (z + 1, 0) ∩ event R W n (i + 1) (z + 1)) ∪
          ⋃ k ∈ Finset.range (R.cutoff z), markEvent W i (z - k, k + 1) ∩
            event R W n (i + 1) (z - k))
    else if R.target z then univ else ∅

theorem measurableSet_event (W : Ω → ℕ → ℕ × ℕ)
    (hW : ∀ i, Measurable fun ω => W ω i) (n i z : ℕ) :
    MeasurableSet (R.event W n i z) := by
  have hm (i : ℕ) (x : ℕ × ℕ) : MeasurableSet (markEvent W i x) :=
    (hW i) (measurableSet_singleton x)
  induction n generalizing i z with
  | zero =>
    simp only [event]
    split <;> (try split) <;> simp
  | succ n ih =>
    simp only [event]
    split
    · exact (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hm _ _).union
        (((hm _ _).inter (ih _ _)).union (MeasurableSet.iUnion fun k =>
          MeasurableSet.iUnion fun _ => (hm _ _).inter (ih _ _)))
    · split <;> simp

/-- A finite marked path prefix of the indicated length. -/
def pathPrefix (W : Ω → ℕ → ℕ × ℕ) (i : ℕ) (x : ℕ → ℕ × ℕ) : Set Ω :=
  {ω | ∀ j < i, W ω j = x j}

/-- Current perimeter at the end of a marked prefix with initial perimeter b. -/
def current (b : ℕ) (i : ℕ) (x : ℕ → ℕ × ℕ) := if i = 0 then b else (x (i - 1)).1

omit [MeasurableSpace Ω] in
theorem prefix_extend (W : Ω → ℕ → ℕ × ℕ) (i : ℕ) (x : ℕ → ℕ × ℕ) (a : ℕ × ℕ) :
    pathPrefix W i x ∩ markEvent W i a = pathPrefix W (i + 1) (Function.update x i a) := by
  ext ω
  change ((∀ j < i, W ω j = x j) ∧ W ω i = a) ↔
    ∀ j < i + 1, W ω j = Function.update x i a j
  constructor
  · intro ⟨h, ha⟩ j hj
    by_cases hji : j = i
    · simpa [hji] using ha
    · rw [Function.update_of_ne hji]
      exact h j (by omega)
  · intro h
    constructor
    · intro j hj
      simpa only [Function.update_of_ne (show j ≠ i by omega)] using h j (by omega)
    · simpa only [Function.update_self] using h i (by omega)

private theorem current_extend (b i : ℕ) (x : ℕ → ℕ × ℕ) (a : ℕ × ℕ) :
    current b (i + 1) (Function.update x i a) = a.1 := by simp [current]

private theorem prefix_meas (W : Ω → ℕ → ℕ × ℕ)
    (hW : ∀ i, Measurable fun ω => W ω i) (i : ℕ) (x : ℕ → ℕ × ℕ) :
    MeasurableSet (pathPrefix W i x) := by
  have he : pathPrefix W i x = ⋂ (j : ℕ) (_ : j < i), markEvent W j (x j) := by
    ext ω
    simp [pathPrefix, markEvent]
  rw [he]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    (hW j) (measurableSet_singleton _)

/-- The finite trial success weight equals the probability of its event, for a
marked chain with the specified prefix law. -/
theorem measure_event (W : Ω → ℕ → ℕ × ℕ) (μ : Measure Ω)
    (hW : ∀ i, Measurable fun ω => W ω i) (b : ℕ)
    (hstep : ∀ i x a, μ (pathPrefix W i x ∩ markEvent W i a) =
      μ (pathPrefix W i x) * ENNReal.ofReal (markedKernel (current b i x) a))
    (hdisj : ∀ z, ∀ k ∈ R.winning z, R.cutoff z ≤ k)
    (n i : ℕ) (x : ℕ → ℕ × ℕ) :
    μ (pathPrefix W i x ∩ R.event W n i (current b i x)) =
      μ (pathPrefix W i x) * ENNReal.ofReal (R.success n (current b i x)) := by
  induction n generalizing i x with
  | zero =>
    simp only [event, success]
    split <;> (try split) <;> simp
  | succ n ih =>
    let z := current b i x
    let P := pathPrefix W i x
    by_cases hz : R.live z
    swap
    · change μ (P ∩ R.event W (n + 1) i z) = μ P * ENNReal.ofReal (R.success (n + 1) z)
      simp only [event, success, ite_eq_right hz]
      split <;> simp
    let G := fun a => P ∩ markEvent W i a ∩ R.event W n (i + 1) a.1
    let D := fun k => P ∩ markEvent W i (z - k, k + 1)
    let L := ⋃ k ∈ R.winning z, D k
    let M := G (z + 1, 0)
    let N := ⋃ k ∈ Finset.range (R.cutoff z), G (z - k, k + 1)
    have hG (a : ℕ × ℕ) : μ (G a) = μ P *
        (ENNReal.ofReal (markedKernel z a) * ENNReal.ofReal (R.success n a.1)) := by
      have hh := ih (i + 1) (Function.update x i a)
      rw [current_extend b i x a, ← prefix_extend W i x a, hstep i x a, mul_assoc] at hh
      exact hh
    have hD (k : ℕ) : μ (D k) = μ P * ENNReal.ofReal (markedKernel z (z - k, k + 1)) :=
      hstep i x _
    have hmeasD (k : ℕ) : MeasurableSet (D k) :=
      (prefix_meas W hW i x).inter ((hW i) (measurableSet_singleton _))
    have hmeasG (a : ℕ × ℕ) : MeasurableSet (G a) :=
      ((prefix_meas W hW i x).inter ((hW i) (measurableSet_singleton _))).inter
        (R.measurableSet_event W hW n (i + 1) a.1)
    have hL : MeasurableSet L :=
      MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hmeasD k
    have hN : MeasurableSet N :=
      MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hmeasG _
    have hLN : Disjoint L (M ∪ N) := by
      apply Set.disjoint_left.mpr
      intro ω hω hω'
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hω
      obtain ⟨hk, hDk⟩ := Set.mem_iUnion.mp hk
      have hm : W ω i = (z - k, k + 1) := hDk.2
      rcases hω' with hM | hN
      · have hm' : W ω i = (z + 1, 0) := hM.1.2
        have hn := congrArg Prod.snd (hm.symm.trans hm')
        omega
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hN
        obtain ⟨hj, hGj⟩ := Set.mem_iUnion.mp hj
        have hm' : W ω i = (z - j, j + 1) := hGj.1.2
        have hn := congrArg Prod.snd (hm.symm.trans hm')
        have hkj := hdisj z k hk
        have hj' := Finset.mem_range.mp hj
        omega
    have hMN : Disjoint M N := by
      apply Set.disjoint_left.mpr
      intro ω hM hN
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hN
      obtain ⟨_, hGj⟩ := Set.mem_iUnion.mp hj
      have hn := congrArg Prod.snd (hM.1.2.symm.trans hGj.1.2)
      omega
    have hlmass : μ L = μ P * ∑ k ∈ R.winning z,
        ENNReal.ofReal (markedKernel z (z - k, k + 1)) := by
      unfold L
      rw [measure_biUnion_finset (fun k _ j _ hne => Set.disjoint_left.mpr fun ω hk hj =>
          hne (by have h := congrArg Prod.snd (hk.2.symm.trans hj.2); omega))
        (fun k _ => hmeasD k), Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => hD k
    have hnmass : μ N = μ P * ∑ k ∈ Finset.range (R.cutoff z),
        ENNReal.ofReal (markedKernel z (z - k, k + 1)) *
          ENNReal.ofReal (R.success n (z - k)) := by
      unfold N
      rw [measure_biUnion_finset (fun k _ j _ hne => Set.disjoint_left.mpr fun ω hk hj =>
          hne (by have h := congrArg Prod.snd (hk.1.2.symm.trans hj.1.2); omega))
        (fun _ _ => hmeasG _), Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => hG _
    have hevent : P ∩ R.event W (n + 1) i z = L ∪ (M ∪ N) := by
      simp only [event, ite_eq_left hz]
      ext ω
      simp only [L, M, N, D, G, mem_union, mem_inter_iff, mem_iUnion]
      constructor
      · rintro ⟨hP, (⟨k, hk, hmark⟩ | ⟨hmark, hrest⟩ | ⟨k, hk, hmark, hrest⟩)⟩
        · exact Or.inl ⟨k, hk, hP, hmark⟩
        · exact Or.inr (Or.inl ⟨⟨hP, hmark⟩, hrest⟩)
        · exact Or.inr (Or.inr ⟨k, hk, ⟨hP, hmark⟩, hrest⟩)
      · rintro (⟨k, hk, hP, hmark⟩ | ⟨⟨hP, hmark⟩, hrest⟩ | ⟨k, hk, ⟨hP, hmark⟩, hrest⟩)
        · exact ⟨hP, Or.inl ⟨k, hk, hmark⟩⟩
        · exact ⟨hP, Or.inr (Or.inl ⟨hmark, hrest⟩)⟩
        · exact ⟨hP, Or.inr (Or.inr ⟨k, hk, hmark, hrest⟩)⟩
    change μ (P ∩ R.event W (n + 1) i z) = _
    rw [hevent, measure_union hLN ((hmeasG _).union hN), measure_union hMN hN,
      hlmass, hG, hnmass, ← mul_add, ← mul_add]
    congr 1
    change _ = ENNReal.ofReal (R.success (n + 1) z)
    simp only [success, ite_eq_left hz]
    have hn' (a : ℕ × ℕ) : 0 ≤ markedKernel z a :=
      K1Weights.markedKernel_nonneg partitionFunction _ _
    rw [ENNReal.ofReal_add (Finset.sum_nonneg fun k _ => hn' _) (add_nonneg
      (mul_nonneg (hn' _) (R.success_nonneg _ _)) (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (hn' _) (R.success_nonneg _ _))),
      ENNReal.ofReal_add (mul_nonneg (hn' _) (R.success_nonneg _ _))
        (Finset.sum_nonneg fun _ _ => mul_nonneg (hn' _) (R.success_nonneg _ _)),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => hn' _), ENNReal.ofReal_mul (hn' _),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (hn' _) (R.success_nonneg _ _))]
    congr 2
    exact Finset.sum_congr rfl fun _ _ => (ENNReal.ofReal_mul (hn' _)).symm

end LargestTrial
end Lemma25Node
end PlanarMapsGrowthFragmentations
