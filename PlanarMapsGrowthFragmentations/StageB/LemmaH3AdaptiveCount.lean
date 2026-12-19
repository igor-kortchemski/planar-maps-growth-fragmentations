/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.AnnulusInnerShift
public import PlanarMapsGrowthFragmentations.StageB.LemmaH3ContactCount

/-!
# Adaptive H1 codes and the contact reward

A choice of peel index is paid for by a volume-preserving permutation of
the bounded census. Splits can update the next state with the orientation
and the entire ordinary sibling.
-/

@[expose] public section

open scoped BigOperators Classical

namespace PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus

open Lemma25Node K1Weights

/-- Prefix data for collections counted by the H1 peel codes. A state
determines the peel index and how a growth or split changes the state. -/
structure PrefixCensus (p r s : ℕ) where
  State : ℕ → ℕ → Type
  accepted : ∀ {m k}, State m k → Finset (BoundedAnnuli m k p)
  position : ∀ {m k}, State (m + 1) k → ℕ
  grow : ∀ {m k}, State (m + 1) k → State m (k + 1)
  split : ∀ {m k}, State (m + 1) k → (i : Fin k) → Bool →
    BoundedDisks (m + 1) (i.val + 1) → State m (k - i.val)
  terminal_ok : ∀ {m k} (q : State (m + 1) k) a, a ∈ accepted q →
    (peelCode (shiftBoundedInnerEquiv (position q) a)).isLeft →
      BadTerminalBounded (shiftBoundedInnerEquiv (position q) a) r s
  grow_ok : ∀ {m k} (q : State (m + 1) k) a, a ∈ accepted q → ∀ b,
    peelCode (shiftBoundedInnerEquiv (position q) a) = .inr (.inl b) → b ∈ accepted (grow q)
  split_ok : ∀ {m k} (q : State (m + 1) k) a, a ∈ accepted q → ∀ (b : SplitCode m k p),
    peelCode (shiftBoundedInnerEquiv (position q) a) = .inr (.inr b) →
      b.2.2.1 ∈ accepted (split q b.1 b.2.1 b.2.2.2)

/-- The weighted size of the collection of completions at a prefix. -/
noncomputable def PrefixCensus.mass {p r s : ℕ} (P : PrefixCensus p r s)
    {m k : ℕ} (q : P.State m k) : ℝ :=
  ∑ a ∈ P.accepted q, criticalWeight ^ a.1.val

theorem badContactReward_nonneg (p r s k : ℕ) (hk : 1 ≤ k) :
    0 ≤ badContactReward p r s k := div_nonneg ENNReal.toReal_nonneg (C_pos hk).le

theorem badContact_spineReward_nonneg (p r s n k : ℕ) (hk : 1 ≤ k) :
    0 ≤ spineReward (badContactReward p r s) n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have h := spineStep_mono (f := fun _ => 0) ih k
    have hz : spineStep (fun _ => 0) k = 0 := by simp [spineStep]
    rw [hz] at h
    exact add_nonneg (badContactReward_nonneg p r s _ hk) h

private theorem sum_mem_classical {X : Type*} [Fintype X] (S : Finset X) (w : X → ℝ) :
    (∑ x, @ite ℝ (x ∈ S) (Classical.propDecidable _) (w x) 0) = ∑ x ∈ S, w x := by
  calc
    _ = ∑ x, if x ∈ S then w x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∈ S <;> simp [hx]
    _ = _ := by
      rw [← Finset.sum_filter]
      congr 1
      ext x
      simp

/-- Any prefix collection whose codes transport to its successor states has
mass bounded by the cumulative terminal reward. -/
theorem PrefixCensus.mass_le_spineReward {p r s : ℕ} (P : PrefixCensus p r s)
    {m k : ℕ} (q : P.State m k) (hk : 1 ≤ k) :
    P.mass q ≤ C k * spineReward (badContactReward p r s) m k := by
  induction m generalizing k with
  | zero =>
    have hnil : P.accepted q = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a _
      have h := a.2.2
      omega
    simp [PrefixCensus.mass, hnil, spineReward]
  | succ m ih =>
    let e : BoundedAnnuli (m + 1) k p ≃ BoundedAnnuli (m + 1) k p :=
      shiftBoundedInnerEquiv (P.position q)
    let S := (P.accepted q).image e
    let grow (a : BoundedAnnuli m (k + 1) p) := a ∈ P.accepted (P.grow q)
    let split (a : SplitCode m k p) :=
      a.2.2.1 ∈ P.accepted (P.split q a.1 a.2.1 a.2.2.2)
    have hw : (∑ a ∈ S, criticalWeight ^ a.1.val) = P.mass q := by
      rw [Finset.sum_image e.injective.injOn]
      rfl
    have hstep := sum_prefix_step_le hk S grow split
      (fun a ha h => by
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
        exact P.terminal_ok q b hb h)
      (fun a ha b hb => by
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
        exact P.grow_ok q d hd b hb)
      (fun a ha b hb => by
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
        exact P.split_ok q d hd b hb)
    rw [hw] at hstep
    have hg : (∑ a, @ite ℝ (grow a) (Classical.propDecidable _) (criticalWeight ^ a.1.val) 0) ≤
        C (k + 1) * spineReward (badContactReward p r s) m (k + 1) :=
      (le_of_eq (sum_mem_classical (P.accepted (P.grow q)) _)).trans (ih (P.grow q) (by omega))
    have hb (i : Fin k) (b : Bool) (t : BoundedDisks (m + 1) (i.val + 1)) :
        (∑ a : BoundedAnnuli m (k - i.val) p,
            @ite ℝ (split ⟨i, b, a, t⟩) (Classical.propDecidable _) (criticalWeight ^ a.1.val) 0) ≤
          C (k - i.val) * spineReward (badContactReward p r s) m (k - i.val) :=
      (le_of_eq (sum_mem_classical (P.accepted (P.split q i b t)) _)).trans
        (ih (P.split q i b t) (by have := i.isLt; omega))
    have hp := split_prefixWeight_le (spineReward (badContactReward p r s) m) split
      (fun z hz => badContact_spineReward_nonneg p r s m z hz) hb
    rw [spineReward, mul_add, prefixWeight_spineStep _ hk, ← add_assoc]
    have hw : 0 ≤ criticalWeight := by unfold criticalWeight; positivity
    exact hstep.trans (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left hg hw) _) hp)

end PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus
