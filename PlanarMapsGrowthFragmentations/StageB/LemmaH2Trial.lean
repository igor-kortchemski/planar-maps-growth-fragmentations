/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaH2History
public import PlanarMapsGrowthFragmentations.StageB.LemmaH2Walk

/-!
# Composition of marked daughter trials
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Real

namespace PlanarMapsGrowthFragmentations
namespace LemmaH2

open Lemma25Node

private theorem daughterSpineSuccess_nonneg (p b n z : ℕ) :
    0 ≤ daughterSpineSuccess p b n z := by
  have hw (q : ℕ) : 0 ≤ spineWeight q := by
    unfold spineWeight C
    positivity
  apply div_nonneg _ (hw _)
  induction n generalizing z with
  | zero => exact le_rfl
  | succ n ih =>
    rw [daughterEndpointMass]
    split
    · apply add_nonneg
      · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ =>
          mul_nonneg (spineDown_nonneg k) (hw _))
      · unfold WalkTrial.continuation
        exact add_nonneg (mul_nonneg (by positivity) (ih _))
          (mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ =>
            mul_nonneg (spineDown_nonneg k) (ih _)))
    · exact le_rfl

/-- The retained ordered transitions, keeping the two orientations of a split distinct. -/
abbrev DaughterBranch (p : ℕ) :=
  Unit ⊕ ((↥(Finset.range p) × Bool) ⊕
    (↥(Finset.Ico p (2 * p + 1)) × Bool))

/-- The spine weight of a retained transition. -/
noncomputable def daughterBranchWeight (p b z : ℕ) : DaughterBranch p → ℝ
  | .inl _ => (1 / √3) * (spineWeight (b + (z + 1)) / spineWeight (b + z))
  | .inr (.inl k) => spineDown k.1 * (spineWeight (b + (z - k.1)) / spineWeight (b + z))
  | .inr (.inr k) => spineDown k.1 * (spineWeight (b + (z - k.1)) / spineWeight (b + z))

/-- The next reference perimeter on a retained transition. A winning jump ends the trial. -/
def daughterContinue (p z : ℕ) : DaughterBranch p → Option ℕ
  | .inl _ => some (z + 1)
  | .inr (.inl k) => some (z - k.1)
  | .inr (.inr _) => none

private theorem daughterBranchWeight_nonneg {p b z : ℕ} (a : DaughterBranch p)
    (hz : (daughterTrial p).live z) : 0 ≤ daughterBranchWeight p b z a := by
  change 18 * p < z ∧ z < 46 * p at hz
  have hbase := (spineWeight_pos (by omega : 1 ≤ b + z)).le
  cases a with
  | inl a =>
    exact mul_nonneg (by positivity)
      (div_nonneg (spineWeight_pos (by omega : 1 ≤ b + (z + 1))).le hbase)
  | inr a =>
    cases a with
    | inl k =>
      have hk := Finset.mem_range.mp k.1.prop
      exact mul_nonneg (spineDown_nonneg k.1)
        (div_nonneg (spineWeight_pos (by omega : 1 ≤ b + (z - k.1))).le hbase)
    | inr k =>
      have hk := (Finset.mem_Ico.mp k.1.prop).2
      exact mul_nonneg (spineDown_nonneg k.1)
        (div_nonneg (spineWeight_pos (by omega : 1 ≤ b + (z - k.1))).le hbase)

private theorem daughterSpineSuccess_eq_sum {p b n z : ℕ} (hz : (daughterTrial p).live z) :
    daughterSpineSuccess p b (n + 1) z =
      ∑ a : DaughterBranch p, daughterBranchWeight p b z a *
        ((daughterContinue p z a).elim 1 (daughterSpineSuccess p b n)) := by
  have hz' : 18 * p < z := hz.1
  rw [daughterSpineSuccess_succ hz (by omega) (fun k hk => by omega)]
  simp only [DaughterBranch, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type,
    Fintype.sum_bool, daughterBranchWeight, daughterContinue, Option.elim, mul_one, ← two_mul]
  rw [Finset.sum_coe_sort (Finset.range p) (fun k : ℕ =>
    2 * (spineDown k * (spineWeight (b + (z - k)) / spineWeight (b + z)) *
      daughterSpineSuccess p b n (z - k))),
    Finset.sum_coe_sort (Finset.Ico p (2 * p + 1)) (fun k : ℕ =>
      2 * (spineDown k * (spineWeight (b + (z - k)) / spineWeight (b + z))))]
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

/-- The conditional lower bound for a daughter trial follows by summing disjoint marked
successor events. A winning jump invokes the filling test and a retained small jump continues
the trial with one fewer step. -/
theorem daughter_history_lower {p b : ℕ} {μ : Measure Triangulation}
    {E : Set Triangulation} (γ : ℝ≥0∞)
    (ready : ℕ → ℕ → Set Triangulation → Prop)
    (hstep : ∀ n z S, ready (n + 1) z S → (daughterTrial p).live z →
      ∃ V : DaughterBranch p → Set Triangulation,
        (∀ a, NullMeasurableSet (V a) μ) ∧ (Pairwise fun a a' => AEDisjoint μ (V a) (V a')) ∧
        ∀ a, V a ⊆ S ∧
          μ S * ENNReal.ofReal (daughterBranchWeight p b z a) ≤ μ (V a) ∧
          match daughterContinue p z a with
          | some y => ready n y (V a)
          | none => μ (V a) * γ ≤ μ (V a ∩ E))
    (n z : ℕ) (S : Set Triangulation) (hS : ready n z S) :
    μ S * ENNReal.ofReal (daughterSpineSuccess p b n z) * γ ≤ μ (S ∩ E) := by
  classical
  induction n generalizing z S with
  | zero => simp [daughterSpineSuccess, daughterEndpointMass]
  | succ n ih =>
    by_cases hz : (daughterTrial p).live z
    · obtain ⟨V, hm, hd, hV⟩ := hstep n z S hS hz
      let F (a : DaughterBranch p) := (daughterContinue p z a).elim 1 (daughterSpineSuccess p b n)
      have hn (a : DaughterBranch p) : 0 ≤ F a := by
        cases he : daughterContinue p z a <;> simp only [F, he, Option.elim]
        · exact zero_le_one
        · exact daughterSpineSuccess_nonneg _ _ _ _
      have hterm (a : DaughterBranch p) :
          μ S * ENNReal.ofReal (daughterBranchWeight p b z a * F a) * γ ≤ μ (V a ∩ E) := by
        obtain ⟨_, hw, hh⟩ := hV a
        rw [ENNReal.ofReal_mul (daughterBranchWeight_nonneg a hz), ← mul_assoc]
        apply (mul_le_mul_left (mul_le_mul_left hw _) γ).trans
        cases he : daughterContinue p z a with
        | none =>
          simp only [he] at hh
          simpa only [F, he, Option.elim, ENNReal.ofReal_one, mul_one] using hh
        | some y =>
          simp only [he] at hh
          simpa only [F, he, Option.elim] using ih y (V a) hh
      rw [daughterSpineSuccess_eq_sum hz, ENNReal.ofReal_sum_of_nonneg
        (fun a _ => mul_nonneg (daughterBranchWeight_nonneg a hz) (hn a)),
        Finset.mul_sum, Finset.sum_mul]
      calc
        _ ≤ ∑ a, μ (V a ∩ E) := Finset.sum_le_sum fun a _ => hterm a
        _ = μ (⋃ a, V a ∩ E) := by
          have hmr (a : DaughterBranch p) : NullMeasurableSet (V a) (μ.restrict E) :=
            (hm a).mono Measure.restrict_le_self
          have hdr : Pairwise fun a a' => AEDisjoint (μ.restrict E) (V a) (V a') :=
            fun _ _ h => (hd h).of_le Measure.restrict_le_self
          have hh := measure_iUnion₀ hdr hmr
          simp only [Measure.restrict_apply₀
            (NullMeasurableSet.iUnion hmr), tsum_fintype] at hh
          simpa only [Measure.restrict_apply₀ (hmr _), iUnion_inter] using hh.symm
        _ ≤ μ (S ∩ E) := measure_mono (iUnion_subset fun a => inter_subset_inter_left E (hV a).1)
    · rw [daughterSpineSuccess, daughterEndpointMass, ite_eq_right hz]
      simp

end LemmaH2
end PlanarMapsGrowthFragmentations
