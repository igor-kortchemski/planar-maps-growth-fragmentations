/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaH3PrefixWeight

/-!
# One-step weighted count for a first-contact census

Use the H1 injection for nonterminal records and the restricted census
for terminal records. At a split, the accepted annulus can depend on the
ordinary sibling and on which side the sibling occupies.
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal BigOperators Classical

namespace PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus

open Lemma25Node K1Weights

/-- A terminal bounded annulus whose opened disk meets the small-ball condition. -/
def BadTerminalBounded {m k p : ℕ} (a : BoundedAnnuli m k p) (r s : ℕ) : Prop :=
  ∃ h : Nonempty (boundedRep a).FirstContact,
    (⟨a.2.1, h⟩ : terminalCensus a.1.val k p) ∈ badTerminal a.1.val k p r s

private theorem terminal_tsum_ne_top (k p r s : ℕ) :
    (∑' n, ENNReal.ofReal (criticalWeight ^ n) * (badTerminal n k p r s).ncard) ≠ ∞ := by
  let L := k + p + 1
  let := boltzmannProbability L (show 1 ≤ L by dsimp [L]; omega)
  apply ne_top_of_le_ne_top _ (badTerminal_mass_le k p r s)
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top p) ENNReal.ofReal_ne_top) ?_
  exact ne_top_of_le_ne_top (by simp : boltzmann L Set.univ ≠ ∞) (measure_mono (subset_univ _))

private theorem sum_terminal_le {m k p r s : ℕ} (hk : 1 ≤ k)
    (S : Finset (BoundedAnnuli m k p))
    (hS : ∀ a ∈ S, BadTerminalBounded a r s) :
    (∑ a ∈ S, criticalWeight ^ a.1.val) ≤ C k * badContactReward p r s k := by
  let X := Σ n : ℕ, badTerminal n k p r s
  let f (a : S) : X :=
    ⟨a.val.1.val, ⟨⟨a.val.2.1, (hS a a.property).choose⟩, (hS a a.property).choose_spec⟩⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨n, x⟩, hx⟩ ⟨⟨j, y⟩, hy⟩ h
    have hn : n = j := Fin.ext (congrArg Sigma.fst h)
    subst j
    have he := (Sigma.mk.inj_iff.mp h).2
    have hh : x.val.val = y.val.val := by
      change HEq (⟨⟨x.val, _⟩, _⟩ : badTerminal n.val k p r s)
        (⟨⟨y.val, _⟩, _⟩ : badTerminal n.val k p r s) at he
      exact congrArg (fun z : badTerminal n.val k p r s => z.val.val.val) (eq_of_heq he)
    exact Subtype.ext (congrArg (Sigma.mk n) (Subtype.ext (Subtype.ext hh)))
  have hsum : (∑' x : X, ENNReal.ofReal (criticalWeight ^ x.1)) =
      ∑' n, ENNReal.ofReal (criticalWeight ^ n) * (badTerminal n k p r s).ncard := by
    rw [ENNReal.tsum_sigma' (fun x : X => ENNReal.ofReal (criticalWeight ^ x.1))]
    apply tsum_congr
    intro n
    have : Fintype (badTerminal n k p r s) := Fintype.ofFinite _
    change (∑' _ : badTerminal n k p r s, ENNReal.ofReal (criticalWeight ^ n)) = _
    rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      ← Nat.card_eq_fintype_card, mul_comm]
    rfl
  have hh := ENNReal.tsum_comp_le_tsum_of_injective hf
    (fun x : X => ENNReal.ofReal (criticalWeight ^ x.1))
  have hw : 0 ≤ criticalWeight := by unfold criticalWeight; positivity
  have hh' : ENNReal.ofReal (∑ a ∈ S, criticalWeight ^ a.1.val) ≤
      ∑' n, ENNReal.ofReal (criticalWeight ^ n) * (badTerminal n k p r s).ncard := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => pow_nonneg hw _)]
    rw [hsum, tsum_fintype] at hh
    change (∑ a : S, ENNReal.ofReal (criticalWeight ^ a.val.1.val)) ≤ _ at hh
    calc
      _ = ∑ a : S, ENNReal.ofReal (criticalWeight ^ a.val.1.val) :=
        (Finset.sum_coe_sort S (fun a => ENNReal.ofReal (criticalWeight ^ a.1.val))).symm
      _ ≤ _ := hh
  have hr := ENNReal.toReal_mono (terminal_tsum_ne_top k p r s) hh'
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => pow_nonneg hw _)] at hr
  unfold badContactReward
  rwa [mul_div_cancel₀ _ (C_pos hk).ne']

/-- The H1 records give the one-step recursion for any restricted collection
whose terminal records satisfy the bad-ball condition. -/
theorem sum_prefix_step_le {m k p r s : ℕ} (hk : 1 ≤ k)
    (S : Finset (BoundedAnnuli (m + 1) k p))
    (grow : BoundedAnnuli m (k + 1) p → Prop) (split : SplitCode m k p → Prop)
    (hterminal : ∀ a ∈ S, (peelCode a).isLeft → BadTerminalBounded a r s)
    (hg : ∀ a ∈ S, ∀ b, peelCode a = .inr (.inl b) → grow b)
    (hs : ∀ a ∈ S, ∀ b, peelCode a = .inr (.inr b) → split b) :
    (∑ a ∈ S, criticalWeight ^ a.1.val) ≤ C k * badContactReward p r s k +
      criticalWeight * (∑ a, if grow a then criticalWeight ^ a.1.val else 0) +
      (∑ x : SplitCode m k p, if split x then codeWeight (.inr (.inr x)) else 0) := by
  let terminal (a : BoundedAnnuli (m + 1) k p) : Prop := (peelCode a).isLeft
  let w : PeelCode m k p → ℝ
    | .inl _ => 0
    | .inr (.inl a) => if grow a then codeWeight (.inr (.inl a)) else 0
    | .inr (.inr a) => if split a then codeWeight (.inr (.inr a)) else 0
  have hnon (a : PeelCode m k p) : 0 ≤ w a := by
    rcases a with a | (a | a)
    · exact le_rfl
    all_goals
      change 0 ≤ ite _ _ _
      split <;> first | exact codeWeight_nonneg _ | exact le_rfl
  have ht := sum_terminal_le (r := r) (s := s) hk (S.filter terminal)
    (fun a ha => hterminal a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2)
  have hn : (∑ a ∈ S.filter (fun a => ¬ terminal a), criticalWeight ^ a.1.val) ≤
      ∑ b : PeelCode m k p, w b := by
    refine Finset.sum_le_sum_of_injOn peelCode (peelCode_injective m k p).injOn
      (Finset.subset_univ _) ?_ (fun _ _ _ => hnon _)
    intro a ha
    obtain ⟨ha, ha'⟩ := Finset.mem_filter.mp ha
    rw [← peelCode_weight a]
    cases he : peelCode a with
    | inl b =>
      exfalso
      apply ha'
      change (peelCode a).isLeft = true
      rw [he]
      rfl
    | inr b =>
      cases b with
      | inl x =>
        change _ ≤ if grow x then codeWeight (.inr (.inl x)) else 0
        rw [ite_eq_left (hg a ha x he)]
      | inr x =>
        change _ ≤ if split x then codeWeight (.inr (.inr x)) else 0
        rw [ite_eq_left (hs a ha x he)]
  have he : (∑ b : PeelCode m k p, w b) =
      criticalWeight * (∑ a, if grow a then criticalWeight ^ a.1.val else 0) +
        (∑ x : SplitCode m k p, if split x then codeWeight (.inr (.inr x)) else 0) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [w, Finset.sum_const_zero, zero_add]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [codeWeight]
    split_ifs <;> simp
  calc
    _ = _ :=
      (Finset.sum_filter_add_sum_filter_not S terminal (fun a => criticalWeight ^ a.1.val)).symm
    _ ≤ _ := (add_le_add ht (hn.trans_eq he)).trans_eq (add_assoc _ _ _).symm

end PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus
