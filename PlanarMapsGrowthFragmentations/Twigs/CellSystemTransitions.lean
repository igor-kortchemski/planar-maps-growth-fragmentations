/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Twigs.CellSystemModel

/-!
# Recovering the marked transition from successive perimeters
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

/-- The possible marked steps of a twig with old perimeter `p`. -/
def LegalMark (p q d : ℕ) : Prop :=
  (p = 0 ∧ q = 0 ∧ d = 0) ∨ (q = p + 1 ∧ d = 0) ∨
    (p = 2 ∧ q = 0 ∧ d = 0) ∨ (0 < d ∧ 0 < q ∧ q ≤ p ∧ q + d = p + 1)

private theorem markedKernel_eq_zero_of_not_legal {p q d : ℕ} (h : ¬ LegalMark p q d) :
    markedKernel p (q, d) = 0 := by
  classical
  by_cases hp : p = 0
  · have hn : (q, d) ≠ (0, 0) := fun he =>
      h (Or.inl ⟨hp, congrArg Prod.fst he, congrArg Prod.snd he⟩)
    simp [markedKernel, hp, hn]
  · have hnew : (q, d) ≠ (p + 1, 0) := fun he =>
      h (Or.inr (Or.inl ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩))
    have hclose : ¬ (p = 2 ∧ (q, d) = (0, 0)) := fun ⟨hp, he⟩ =>
      h (Or.inr (Or.inr (Or.inl ⟨hp, congrArg Prod.fst he, congrArg Prod.snd he⟩)))
    simp only [markedKernel, hp, ite_false, ite_eq_right hnew, ite_eq_right hclose, zero_add]
    apply Finset.sum_eq_zero
    intro k hk
    have hkp := Finset.mem_range.mp hk
    refine ite_eq_right fun he => h (Or.inr (Or.inr (Or.inr ?_)))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    have hsum : max (k + 1) (p - k) + min (k + 1) (p - k) = p + 1 := by
      rw [max_add_min]
      omega
    exact ⟨lt_min (by omega) (by omega), lt_of_lt_of_le (by omega) (le_max_left _ _),
      max_le (by omega) (by omega), hsum⟩

/-- Reconstruction of a split mark from successive perimeters. -/
def markOfStep (p q : ℕ) : ℕ :=
  if q = 0 ∨ p < q then 0 else p + 1 - q

/-- A legal mark is fully recovered from the two successive perimeters, including
the perimeter-one daughters of unchanged mother perimeter. -/
theorem LegalMark.markOfStep {p q d : ℕ} (h : LegalMark p q d) :
    markOfStep p q = d := by
  unfold Lemma17Node.markOfStep
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨_, hq, hp, hs⟩
  · rfl
  · simp
  · rfl
  · rw [ite_eq_right (not_or.mpr ⟨hq.ne', not_lt_of_ge hp⟩)]
    omega

/-- The mark differs by at most two from the positive part of the one-step decrease.
The discrepancy of two occurs at the closing transition from perimeter two. -/
theorem LegalMark.abs_mark_sub_drop_le {p q d : ℕ} (h : LegalMark p q d) :
    |(d : ℝ) - max ((p : ℝ) - q) 0| ≤ 2 := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨_, _, hp, hs⟩
  · norm_num
  · simp
  · norm_num
  · have hqp : (q : ℝ) ≤ p := by exact_mod_cast hp
    have hsum : (q : ℝ) + d = p + 1 := by exact_mod_cast hs
    rw [max_eq_left (sub_nonneg.mpr hqp), show (d : ℝ) - (p - q) = 1 by linarith]
    norm_num

/-- Under the marked career law every transition obeys the local rules of a peel. -/
theorem markedCareerLaw_ae_legal (A : PeelingAlgorithm) (hA : A.IsLayers) (p : ℕ) :
    ∀ᵐ w ∂markedCareerLaw A p, ∀ n, LegalMark (w n).1 (w (n + 1)).1 (w n).2 := by
  classical
  let μ := markedCareerLaw A p
  let _ : IsProbabilityMeasure μ := markedCareerLaw_isProbability A p
  have hinit : ∀ᵐ w ∂μ, (w 0).1 = p := by
    change {w | (w 0).1 = p} ∈ ae μ
    apply (mem_ae_iff_prob_eq_one (measurableSet_eq_fun
      (measurable_pi_apply 0).fst measurable_const)).mpr
    have h := markedCareerLaw_prefix A hA p 0 (fun _ => p) (fun _ => 0) rfl
    simpa [markedPrefix] using h
  apply ae_all_iff.mpr
  intro n
  let I := {z : (Fin (n + 2) → ℕ) × (Fin (n + 1) → ℕ) //
    z.1 0 = p ∧ ¬ LegalMark (z.1 ⟨n, by omega⟩) (z.1 ⟨n + 1, by omega⟩) (z.2 ⟨n, by omega⟩)}
  let x (z : I) (i : ℕ) : ℕ := if hi : i < n + 2 then z.val.1 ⟨i, hi⟩ else 0
  let y (z : I) (i : ℕ) : ℕ := if hi : i < n + 1 then z.val.2 ⟨i, hi⟩ else 0
  let E (z : I) := markedPrefix (n + 1) (x z) (y z)
  have hnull (z : I) : μ (E z) = 0 := by
    have hx : x z 0 = p := by simpa [x] using z.property.1
    change markedCareerLaw A p (markedPrefix (n + 1) (x z) (y z)) = 0
    rw [markedCareerLaw_prefix A hA p _ _ _ hx,
      Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self n)), ENNReal.ofReal_zero]
    apply markedKernel_eq_zero_of_not_legal
    simpa [x, y, show n < n + 2 by omega] using z.property.2
  have hfree := measure_eq_zero_iff_ae_notMem.mp
    (measure_iUnion_null hnull : μ (⋃ z, E z) = 0)
  filter_upwards [hinit, hfree] with w hw hf
  by_contra hb
  let z : I := ⟨(fun i => (w i).1, fun i => (w i).2), hw, hb⟩
  apply hf
  apply mem_iUnion.mpr
  refine ⟨z, fun i hi => ?_, fun i hi => ?_⟩
  · simp [x, z, show i < n + 2 by omega]
  · have hi' : i ≤ n := Nat.le_of_lt_succ hi
    simp [y, z, hi']

/-- Recovering all marks from the perimeter trajectory preserves the marked career law. -/
theorem ae_recover_marks (A : PeelingAlgorithm) (hA : A.IsLayers) (p : ℕ) :
    ∀ᵐ w ∂markedCareerLaw A p,
      (fun k => ((w k).1, markOfStep (w k).1 (w (k + 1)).1)) = w := by
  filter_upwards [markedCareerLaw_ae_legal A hA p] with w hw
  funext k
  exact Prod.ext rfl (hw k).markOfStep

end Lemma17Node
end PlanarMapsGrowthFragmentations
