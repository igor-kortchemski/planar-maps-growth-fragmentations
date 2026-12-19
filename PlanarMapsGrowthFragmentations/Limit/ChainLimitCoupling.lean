/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.ChainLimitTrajectory

/-!
# Coupling the original and modified perimeter chains
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Preorder
open scoped ENNReal NNReal
open SelfSimilarMarkovChains
open BGW.Probability.TimeChange

namespace PlanarMapsGrowthFragmentations.D61

/-- Regard a perimeter as a positive integer, sending zero to one. -/
def asPositive (m : ℕ) : ℕ+ :=
  ⟨max 1 m, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩

/-- On the original trajectory space, keep the same steps until reaching one or two. -/
def modified (w : ℕ → ℕ) : ℕ → ℕ+
  | 0 => asPositive (w 0)
  | k + 1 => if (modified w k : ℕ) ≤ 2 then modified w k else asPositive (w (k + 1))

theorem modified_freeze (w : ℕ → ℕ) {j : ℕ} (hj : (modified w j : ℕ) ≤ 2)
    {k : ℕ} (hjk : j ≤ k) : modified w k = modified w j := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k _ ih => simp [modified, ih, hj]

private theorem asPositive_val {m : ℕ} (hm : 0 < m) : (asPositive m : ℕ) = m := by
  simp [asPositive, max_eq_right (show 1 ≤ m from hm)]

private theorem asPositive_val_eq_max (m : ℕ) : (asPositive m : ℕ) = max 1 m := rfl

private theorem modified_eq_of_high {w : ℕ → ℕ} {j k : ℕ} (hjk : j ≤ k)
    (hk : 2 < (modified w k : ℕ)) : (modified w j : ℕ) = w j := by
  have high (i : ℕ) (hi : i ≤ k) : 2 < (modified w i : ℕ) := by
    by_contra! h
    exact (not_le_of_gt hk) ((modified_freeze w h hi).symm ▸ h)
  cases j with
  | zero =>
    have h := high 0 (Nat.zero_le _)
    rw [modified, asPositive_val_eq_max] at h
    rw [modified, asPositive_val (by omega)]
  | succ j =>
    have h := high j (by omega)
    have hh := high (j + 1) hjk
    have he : modified w (j + 1) = asPositive (w (j + 1)) := by
      rw [modified, ite_eq_right (not_le_of_gt h)]
    rw [he, asPositive_val_eq_max] at hh
    rw [he, asPositive_val (by omega)]

private theorem modified_prefix_iff {w : ℕ → ℕ} {x : ℕ → ℕ+} {k : ℕ}
    (hhigh : ∀ i < k, 2 < (x i : ℕ)) (hk : 0 < w k) :
    (∀ i ≤ k, modified w i = x i) ↔ ∀ i ≤ k, w i = (x i : ℕ) := by
  induction k generalizing w x with
  | zero =>
    have h := asPositive_val hk
    simp only [Nat.le_zero, forall_eq, modified]
    exact ⟨fun h' => h ▸ congrArg PNat.val h',
      fun h' => Subtype.ext (h.trans h')⟩
  | succ k ih =>
    have hstep (i : ℕ) (hi : i ≤ k) : 2 < (x i : ℕ) := hhigh i (by omega)
    constructor
    · intro he i hi
      have hh : 2 < (modified w k : ℕ) := by rw [he k (Nat.le_succ k)]; exact hstep k le_rfl
      by_cases hik : i ≤ k
      · rw [← modified_eq_of_high hik hh, he i (by omega)]
      · have hieq : i = k + 1 := by omega
        subst i
        have hn := congrArg PNat.val (he (k + 1) le_rfl)
        simp only [modified, ite_eq_right (not_le_of_gt hh), asPositive_val hk] at hn
        exact hn
    · intro he
      have hprev : ∀ i ≤ k, modified w i = x i :=
        (ih (fun i hi => hstep i hi.le) (by linarith [he k (by omega), hstep k le_rfl])).mpr
          (fun i hi => he i (by omega))
      intro i hi
      by_cases hik : i ≤ k
      · exact hprev i hik
      · have hieq : i = k + 1 := by omega
        subst i
        have hh : 2 < (modified w k : ℕ) := by rw [hprev k le_rfl]; exact hstep k le_rfl
        simp only [modified, ite_eq_right (not_le_of_gt hh)]
        exact Subtype.ext ((asPositive_val hk).trans (he (k + 1) le_rfl))

private theorem ae_positive_after_high (p k : ℕ) :
    ∀ᵐ w ∂trajectory p, 2 < w k → 0 < w (k + 1) := by
  have hz (m : ℕ) (hm : 2 < m) :
      trajectory p {w | w k = m ∧ w (k + 1) = 0} = 0 := by
    let A : Set (ℕ → ℕ) := (fun w : ℕ → ℕ => w k) ⁻¹' {m}
    let B : Set (ℕ → ℕ) := (fun w : ℕ → ℕ => w 1) ⁻¹' {0}
    have hA : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) k] A :=
      measurableSet_historyCoordinate le_rfl {m}
    have hB : MeasurableSet B := measurable_pi_apply 1 (measurableSet_singleton _)
    have h := Lamperti.canonicalChain_shift_inter_of_measurable p k m hA
      (fun _ hw => hw) hB (P := perimeterKernel)
    change trajectory p _ = trajectory p A * trajectory m B at h
    have h0 : trajectory m B = 0 := by
      rw [trajectory, ← Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton _),
        map_one_canonicalChainMeasure, perimeterKernel_singleton,
        kernel_eq_zero_of_outside hm (Or.inl rfl), ENNReal.ofReal_zero]
    rw [h0, mul_zero] at h
    exact h
  have hcover : {w : ℕ → ℕ | ¬ (2 < w k → 0 < w (k + 1))} ⊆
      ⋃ m : ℕ, if 2 < m then {w | w k = m ∧ w (k + 1) = 0} else ∅ := by
    intro w hw
    have hbad : 2 < w k ∧ w (k + 1) = 0 := by simpa using hw
    exact mem_iUnion.mpr ⟨w k, by simp [hbad.1, hbad.2]⟩
  apply ae_iff.mpr (measure_mono_null hcover ?_)
  apply measure_iUnion_null
  intro m
  by_cases hm : 2 < m
  · simpa only [ite_eq_left hm] using hz m hm
  · simp [hm]

/-- On the original probability space the stopped path follows the positive kernel. -/
theorem modified_isChain (n : ℕ+) :
    IsChain positiveKernel n (fun k w => modified w k) (trajectory n) := by
  have hm (k : ℕ) : Measurable (fun w => modified w k) := by
    induction k with
    | zero => exact (measurable_of_countable _).comp (measurable_pi_apply 0)
    | succ k ih =>
      have hnext : Measurable (fun w : ℕ → ℕ => asPositive (w (k + 1))) :=
        (measurable_of_countable asPositive).comp (measurable_pi_apply (k + 1))
      have hs : MeasurableSet {w | (modified w k : ℕ) ≤ 2} :=
        measurableSet_le ((measurable_of_countable PNat.val).comp ih) measurable_const
      simpa only [modified] using ih.ite hs hnext
  have hstart := ae_apply_zero_canonicalChainMeasure perimeterKernel (n : ℕ)
  refine ⟨hm, hstart.mono (fun w hw => ?_), ?_⟩
  · change asPositive (w 0) = n
    exact Subtype.ext (hw ▸ asPositive_val n.pos)
  intro k x
  by_cases hs : (x k : ℕ) ≤ 2
  · rw [positiveKernel_apply_of_lt (by omega : (x k : ℕ) < 3)]
    by_cases he : x (k + 1) = x k
    · rw [ite_eq_left he, mul_one]
      congr 1
      ext w
      exact ⟨fun h i hi => h i (by omega), fun h i hi => by
        by_cases hik : i ≤ k
        · exact h i hik
        · have hieq : i = k + 1 := by omega
          subst i
          have hk := h k le_rfl
          simpa only [modified, hk, ite_eq_left hs] using he.symm⟩
    · rw [ite_eq_right he, mul_zero]
      have hnone : {w | ∀ i ≤ k + 1, modified w i = x i} = (∅ : Set (ℕ → ℕ)) := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro w h
        have hk := h k (by omega)
        have hk' := h (k + 1) le_rfl
        exact he (hk'.symm.trans (by simp only [modified, hk, ite_eq_left hs]))
      rw [hnone, measure_empty]
  · have hge : 3 ≤ (x k : ℕ) := by omega
    rw [positiveKernel_apply_of_ge hge]
    by_cases hhigh : ∀ i ≤ k, 2 < (x i : ℕ)
    · let y : ℕ → ℕ := fun i => x i
      have h0 : (trajectory n) {w | ∀ i ≤ k, modified w i = x i} =
          trajectory n (prefixEvent id k y) := by
        congr 1
        ext w
        constructor
        · intro h i hi
          have hh : 2 < (modified w k : ℕ) := by rw [h k le_rfl]; omega
          have he := modified_eq_of_high hi hh
          exact he.symm.trans (congrArg PNat.val (h i hi))
        · intro h
          have hk : 0 < w k := by
            have hh : w k = (x k : ℕ) := h k le_rfl
            exact hh.symm ▸ (x k).pos
          exact (modified_prefix_iff (fun i hi => hhigh i hi.le) hk).mpr h
      have h1 : (trajectory n) {w | ∀ i ≤ k + 1, modified w i = x i} =
          trajectory n (prefixEvent id (k + 1) y) := by
        apply measure_congr
        filter_upwards [ae_positive_after_high n k] with w hw
        apply propext
        constructor
        · intro h
          have hh : 2 < (modified w k : ℕ) := by rw [h k (by omega)]; omega
          have hwk := modified_eq_of_high le_rfl hh
          have hp := hw (hwk ▸ hh)
          exact (modified_prefix_iff (fun i hi => hhigh i (by omega)) hp).mp h
        · intro h
          have hp : 0 < w (k + 1) := by
            have hh : w (k + 1) = (x (k + 1) : ℕ) := h (k + 1) le_rfl
            exact hh.symm ▸ (x (k + 1)).pos
          exact (modified_prefix_iff (fun i hi => hhigh i (by omega)) hp).mpr h
      rw [h1, h0, trajectory_step]
    · have hnone (j : ℕ) (hj : k ≤ j) :
          {w | ∀ i ≤ j, modified w i = x i} = (∅ : Set (ℕ → ℕ)) := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro w h
        apply hhigh
        intro i hi
        by_contra! hb
        have hi' : (modified w i : ℕ) ≤ 2 := by rw [h i (hi.trans hj)]; exact hb
        have he := modified_freeze w hi' hi
        exact hs (by rw [← h k hj, he]; exact hi')
      rw [hnone k le_rfl, hnone (k + 1) (by omega), measure_empty, zero_mul]

/-- The modified path and the original agree unless a low perimeter has already been visited. -/
theorem modified_agrees_or_low (n : ℕ+) :
    ∀ᵐ w ∂trajectory n, ∀ k, (modified w k : ℕ) = w k ∨
      ∃ j ≤ k, w j ≤ 2 ∧ (modified w k : ℕ) ≤ 2 := by
  have hstart := ae_apply_zero_canonicalChainMeasure perimeterKernel (n : ℕ)
  filter_upwards [hstart, ae_all_iff.mpr (ae_positive_after_high (n : ℕ))] with w hw hp
  intro k
  induction k with
  | zero =>
    exact Or.inl (asPositive_val (hw.symm ▸ n.pos))
  | succ k ih =>
    by_cases h : (modified w k : ℕ) ≤ 2
    · right
      rw [modified, ite_eq_left h]
      rcases ih with he | ⟨j, hj, hj', _⟩
      · exact ⟨k, Nat.le_succ _, he ▸ h, h⟩
      · exact ⟨j, hj.trans (Nat.le_succ _), hj', h⟩
    · left
      rw [modified, ite_eq_right h]
      exact asPositive_val (hp k (modified_eq_of_high le_rfl (not_le.mp h) ▸ not_le.mp h))

/-- The extra stop in the package leaves an already absorbed trajectory fixed. -/
theorem stopped_modified (w : ℕ → ℕ) (k : ℕ) :
    stoppedChain (fun k w => modified w k) 2 k w = modified w k := by
  classical
  by_cases h : ∃ j, 1 ≤ j ∧ modified w j ≤ 2
  · have hj := Nat.find_spec h
    have he : returnTime (fun k w => modified w k) 2 w = (Nat.find h : ℕ∞) := by
      unfold returnTime
      exact le_antisymm (iInf_le_of_le (Nat.find h) (iInf_le _ hj))
        (le_iInf fun i => le_iInf fun hi => by exact_mod_cast Nat.find_min' h hi)
    unfold stoppedChain
    rw [he]
    by_cases hk : Nat.find h ≤ k
    · rw [min_eq_right (show (Nat.find h : ℕ∞) ≤ k by exact_mod_cast hk),
        ENat.toNat_natCast, modified_freeze w hj.2 hk]
    · rw [min_eq_left (show (k : ℕ∞) ≤ Nat.find h by exact_mod_cast (show k ≤ Nat.find h by omega)),
        ENat.toNat_natCast]
  · have he : returnTime (fun k w => modified w k) 2 w = ⊤ := by
      unfold returnTime
      apply top_unique
      exact le_iInf fun j => le_iInf fun hj => (h ⟨j, hj⟩).elim
    simp [stoppedChain, he]

end PlanarMapsGrowthFragmentations.D61
