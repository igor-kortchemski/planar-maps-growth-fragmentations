/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary18OccupationMartingale
public import PlanarMapsGrowthFragmentations.Proofs.Corollary18OccupationBlocks
public import PlanarMapsGrowthFragmentations.Proofs.Corollary18ChronologicalIdentification

/-!
# Transferring compensated progress to ranked twigs
-/

@[expose] public section

open Set Finset
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations.Corollary18Node

open PeelingD2 Twigs Lemma13Geometry

/-- A one-low split of a chronological representative makes progress in the ranked
career at the same age. -/
theorem twigMakesProgress_of_chronologicalOneLow {A : PeelingAlgorithm} {T : Triangulation}
    {u v : Ulam} {cutoff : ℝ} {k n : ℕ} (hA : A.IsLayers) (hE : Ends A T)
    (hrep : chronologicalTwigStart A T cutoff v = A.twigStart T u)
    (hn : chronologicalPeelTime A cutoff v k T = (n : WithTop ℕ))
    (hm : 4 ≤ (selectedCycle A T n).length) (he : selectedOneLow A n T = 1) :
    twigMakesProgress A T u k := by
  obtain ⟨x, y, d, hx, hy, hal, hd, hnext⟩ :=
    chronologicalPeelEvent_identifies hA hE (chronologicalPeelEvent_of_time_eq hn)
  have hc : Recorded A y := twigFrom_recorded
    (List.of_mem_zip (chronologicalTwigStart_tagged hA hx)).1 hy
  obtain ⟨L, R, hh⟩ := List.append_of_mem (hal.mem_holes hc)
  have hsc := selectedCycle_eq hh hd hnext
  have he' : selectedEvent A T n = .split ((selectedCycle A T n).length - 2) := by
    by_contra ht
    simp [selectedOneLow, ht] at he
  obtain ⟨e, q, hne, hq, hp⟩ := selected_omit_one_low_progress hA hm he'
  have hed : e = d := Option.some.inj (hne.symm.trans hnext)
  subst e
  have hr : A.twigStart T u = some x := hrep.symm.trans hx
  have hcy : A.cycle T u k = y.2 := by simp [PeelingAlgorithm.cycle, hr, hy]
  have hq' : (newCycles d y.2)[0]? = some q := by
    change (newCycles d (selectedCycle A T n))[0]? = some q at hq
    simpa only [hsc] using hq
  have hcz : A.cycle T u (k + 1) = q := by
    simp [PeelingAlgorithm.cycle, hr, twigFrom_succ_of hy, children_of_peel hal hd hnext, hq']
  unfold twigMakesProgress
  rw [hcy, hcz]
  rw [hsc] at hp
  rcases hp with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)

/-- On a representative's ranked career, the boundary count is controlled by its
compensated chronological split count and the deterministic progress count. -/
theorem boundaryVisits_le_oneLowError_add_progress {A : PeelingAlgorithm} {T : Triangulation}
    {u v : Ulam} {cutoff b c : ℝ} {N K : ℕ} (hA : A.IsLayers) (hE : Ends A T)
    (hrep : chronologicalTwigStart A T cutoff v = A.twigStart T u)
    (hb : 3 ≤ b) (hc : ∀ m : ℕ, b < (m : ℝ) → c ≤ bSplit m (m - 2)) :
    ∃ J : ℕ, c * twigBoundaryVisits A T u b N K ≤
      |oneLowErrorSum A (chronologicalBoundaryPeel A cutoff b v N K) J T| +
        ∑ k ∈ range N, twigProgress A T u b K k := by
  let P (k : ℕ) := (A.cycle T u k).length
  let G (k : ℕ) := highCount (A.cycle T u k)
  let i := stoppedIndex P b N
  let τ k := chronologicalPeelTime A cutoff v k T
  let f k := (τ k).untopD 0
  let S := chronologicalBoundaryPeel A cutoff b v N K
  let C := (range i).filter fun k => G k < K ∨ P k - G k < K
  let U := (range (f i)).filter fun n => T ∈ S n
  have hiN : i ≤ N := stoppedIndex_le_cap _ _ _
  have hpre (k : ℕ) (hk : k < i) : b < (P k : ℝ) := lt_perimeter_of_lt_stoppedIndex hk
  by_cases hi : i = 0
  · refine ⟨0, ?_⟩
    change c * (C.card : ℝ) ≤ _
    have hC : C = ∅ := by simp [C, hi]
    rw [hC, Finset.card_empty, Nat.cast_zero, mul_zero]
    apply add_nonneg (abs_nonneg _) (sum_nonneg fun k _ => ?_)
    unfold twigProgress
    split <;> norm_num
  have hne (k : ℕ) (hk : k ≤ i) : A.cycle T u k ≠ [] := by
    rcases lt_or_eq_of_le hk with h | rfl
    · intro he
      have hh := hpre k h
      rw [show P k = 0 by simp [P, he], Nat.cast_zero] at hh
      linarith
    · have hlt : i - 1 < i := by omega
      have hl : 3 ≤ P (i - 1) := by exact_mod_cast (show 2 ≤ b by linarith).trans_lt (hpre _ hlt)
      have hh := (twig_height_increment hA hl).choose_spec.choose_spec.2.2.2.1
      rwa [show i - 1 + 1 = i by omega] at hh
  have hf (k : ℕ) (hk : k ≤ i) :
      τ k = (f k : WithTop ℕ) ∧ selectedCycle A T (f k) = A.cycle T u k := by
    obtain ⟨n, hn, hcy⟩ := chronologicalPeelTime_ranked_cycle hA hE hrep (hne k hk)
    have hfn : f k = n := by simp only [f, τ, hn]; rfl
    rw [hfn]
    exact ⟨hn, hcy⟩
  have hf_lt (k l : ℕ) (hkl : k < l) (hl : l ≤ i) : f k < f l :=
    chronologicalPeelTime_lt hA hE hkl (hf k (hkl.le.trans hl)).1 (hf l hl).1
  have hmem (k : ℕ) (hk : k ∈ C) : f k ∈ U := by
    obtain ⟨hk, hG⟩ := mem_filter.mp hk
    have hk' := mem_range.mp hk
    obtain ⟨n, hn, hcy, hS⟩ := mem_chronologicalCutoffPeel_of_ranked hA hE hrep
      (hk'.trans_le hiN) (by linarith) (fun l hl => hpre l (hl.trans_lt hk'))
    have he : f k = n := WithTop.coe_injective ((hf k hk'.le).1.symm.trans hn)
    refine mem_filter.mpr ⟨mem_range.mpr (hf_lt k i hk' le_rfl), ?_⟩
    rw [he]
    refine ⟨hS, ?_⟩
    change highCount (selectedCycle A T n) < K ∨
      (selectedCycle A T n).length - highCount (selectedCycle A T n) < K
    rwa [hcy]
  have honto (n : ℕ) (hn : n ∈ U) : ∃ k ∈ C, f k = n := by
    obtain ⟨hn, hS, hbd⟩ := mem_filter.mp hn
    obtain ⟨k, hk, htime, -⟩ := hS
    have hn' := mem_range.mp hn
    have hki : k < i := by
      rcases lt_trichotomy k i with h | h | h
      · exact h
      · subst k
        have hni : n = f i := WithTop.coe_injective (htime.symm.trans (hf i le_rfl).1)
        omega
      · have hh : f i < n := chronologicalPeelTime_lt hA hE h (hf i le_rfl).1 htime
        omega
    have he : f k = n := WithTop.coe_injective ((hf k hki.le).1.symm.trans htime)
    have hcy := (hf k hki.le).2
    rw [he] at hcy
    change highCount (selectedCycle A T n) < K ∨
      (selectedCycle A T n).length - highCount (selectedCycle A T n) < K at hbd
    rw [hcy] at hbd
    exact ⟨k, mem_filter.mpr ⟨mem_range.mpr hki, hbd⟩, he⟩
  have hs : (∑ k ∈ C, oneLowError A S (f k) T) = oneLowErrorSum A S (f i) T := by
    unfold oneLowErrorSum
    have he : (∑ n ∈ U, oneLowError A S n T) = ∑ n ∈ range (f i), oneLowError A S n T := by
      rw [show U = (range (f i)).filter (fun n => T ∈ S n) from rfl, sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases hn : T ∈ S n <;> simp [hn, oneLowError]
    rw [← he]
    apply sum_bij (fun k _ => f k)
    · exact hmem
    · intro k hk l hl h
      have hk' := (mem_range.mp (mem_filter.mp hk).1).le
      have hl' := (mem_range.mp (mem_filter.mp hl).1).le
      rcases lt_trichotomy k l with hh | hh | hh
      · exact absurd h (ne_of_lt (hf_lt k l hh hl'))
      · exact hh
      · exact absurd h.symm (ne_of_lt (hf_lt l k hh hk'))
    · intro n hn
      obtain ⟨k, hk, h⟩ := honto n hn
      exact ⟨k, hk, h⟩
    · simp
  have hineq (k : ℕ) (hk : k ∈ C) :
      c ≤ oneLowError A S (f k) T + twigProgress A T u b K k := by
    have hk' := mem_range.mp (mem_filter.mp hk).1
    have hS := (mem_filter.mp (hmem k hk)).2
    have hcy := (hf k hk'.le).2
    have hp : c ≤ selectedOneLowProbability A (f k) T := by
      unfold selectedOneLowProbability
      rw [hcy]
      exact hc _ (hpre k hk')
    rw [oneLowError, indicator_of_mem hS]
    suffices selectedOneLow A (f k) T ≤ twigProgress A T u b K k by linarith
    by_cases h : selectedOneLow A (f k) T = 1
    · have hp : twigMakesProgress A T u k := by
        apply twigMakesProgress_of_chronologicalOneLow hA hE hrep (hf k hk'.le).1 _ h
        rw [hcy]
        exact_mod_cast hb.trans_lt (hpre k hk')
      have hbd : twigActiveBoundary A T u b K k :=
        ⟨fun j hj => hpre j (hj.trans_lt hk'), (mem_filter.mp hk).2⟩
      simp [h, twigProgress, hp, hbd]
    · have hz : selectedOneLow A (f k) T = 0 := by
        unfold selectedOneLow at h ⊢
        split
        · rename_i he
          exact (h (ite_eq_left he)).elim
        · rfl
      rw [hz]
      unfold twigProgress
      split <;> norm_num
  refine ⟨f i, ?_⟩
  change c * (C.card : ℝ) ≤ _
  calc
    _ = ∑ _k ∈ C, c := by simp [nsmul_eq_mul, mul_comm]
    _ ≤ ∑ k ∈ C, (oneLowError A S (f k) T + twigProgress A T u b K k) :=
      sum_le_sum hineq
    _ ≤ _ := by
      rw [sum_add_distrib, hs]
      have hsum : ∑ k ∈ C, twigProgress A T u b K k ≤
          ∑ k ∈ range N, twigProgress A T u b K k := by
        apply sum_le_sum_of_subset_of_nonneg
          ((filter_subset _ _).trans (range_mono hiN))
        intro k _ _
        unfold twigProgress
        split <;> norm_num
      exact add_le_add (le_abs_self _) hsum

end PlanarMapsGrowthFragmentations.Corollary18Node
