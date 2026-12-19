/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.TailAtomlessCutScaling

/-!
# Identification of a positive tail supremum at a small cut
-/

@[expose] public section

open Function Set
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.TailAtomless

/-- An increasing list of surviving ranks starts with the original first k ranks if all
those ranks survive. -/
theorem rank_initial_segment {r : ℕ → ℕ} (hr : StrictMono r) {k : ℕ}
    (hs : ∀ j < k, j ∈ range r) : ∀ j < k, r j = j := by
  intro j
  induction j with
  | zero =>
    intro hj
    obtain ⟨i, hi⟩ := hs 0 hj
    exact le_antisymm ((hr.monotone (Nat.zero_le i)).trans_eq hi) bot_le
  | succ j ih =>
    intro hj
    obtain ⟨i, hi⟩ := hs (j + 1) hj
    have hj' : j < k := Nat.lt_of_succ_lt hj
    have hi' : j < i := hr.lt_iff_lt.mp (by rw [ih hj', hi]; omega)
    have hlow : r j < r (j + 1) := hr (Nat.lt_succ_self j)
    rw [ih hj'] at hlow
    exact le_antisymm ((hr.monotone (Nat.succ_le_of_lt hi')).trans_eq hi) (by omega)

/-- Preserving the first k daughter labels preserves membership in the Ulam block. -/
theorem relabelWord_mem_block {r : ℕ → ℕ} (hr : Injective r) {k : ℕ}
    (hfix : ∀ j < k, r j = j) (u : Ulam) :
    relabelWord r u ∈ ulamBlock k ↔ u ∈ ulamBlock k := by
  have hiff (j : ℕ) : r j < k ↔ j < k := by
    refine ⟨fun h => ?_, fun h => (hfix j h).symm ▸ h⟩
    have he := hr (hfix (r j) h)
    exact he ▸ h
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton v j _ =>
    rw [relabelWord_append_singleton]
    have hmem (i : ℕ) :
        (∀ l ∈ v ++ [i], l < k) ↔ (∀ l ∈ v, l < k) ∧ i < k := by
      simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq]
    simp only [ulamBlock, mem_ofPred_eq, List.length_append, List.length_singleton, hmem, hiff]

/-- Every word over a surviving root daughter comes from a restarted word. -/
theorem append_singleton_mem_range_relabelWord (r : ℕ → ℕ) (v : Ulam) {j : ℕ}
    (hj : j ∈ range r) : v ++ [j] ∈ range (relabelWord r) := by
  obtain ⟨i, rfl⟩ := hj
  exact ⟨v ++ [i], relabelWord_append_singleton r v i⟩

/-- The cut and full tail suprema agree when the deleted cells vanish after a time before
which the full tail stays strictly below its supremum. -/
theorem cutTailSup_eq_of_deleted_eq_zero {γ : ℝ} {c : ℝ≥0} {y : Ulam → ℝ≥0 → ℝ}
    {k : ℕ} {r : ℕ → ℕ} (hr : Injective r) (hfix : ∀ j < k, r j = j)
    {T : ℝ≥0} {b : ℝ≥0∞} (hb : b < tailSup γ c (fun _ : Unit => y) k ())
    (hearly : ∀ t < T, (∑' u : ↥(ulamBlock k)ᶜ,
      ENNReal.ofReal (cellAt γ c y u t ^ 3)) ≤ b)
    (hdead : ∀ t ≥ T, ∀ u ∉ range (relabelWord r), cellAt γ c y u t = 0) :
    cutTailSup γ c y k r = tailSup γ c (fun _ : Unit => y) k () := by
  let I := ↥(ulamBlock k)ᶜ
  let e (u : I) : I := ⟨relabelWord r u, fun h => u.2 ((relabelWord_mem_block hr hfix u).mp h)⟩
  have he : Injective e := fun _ _ h =>
    Subtype.ext (relabelWord_injective hr (congrArg Subtype.val h))
  let M (t : ℝ≥0) (u : I) := ENNReal.ofReal (cellAt γ c y u t ^ 3)
  change (⨆ t, ∑' u, M t (e u)) = ⨆ t, ∑' u, M t u
  have hle (t : ℝ≥0) : ∑' u, M t (e u) ≤ ∑' u, M t u :=
    ENNReal.tsum_comp_le_tsum_of_injective he (M t)
  have heq (t : ℝ≥0) (ht : T ≤ t) : ∑' u, M t (e u) = ∑' u, M t u := by
    have hout (u : I) (hu : u ∉ range e) : M t u = 0 := by
      have hu' : u.1 ∉ range (relabelWord r) := by
        rintro ⟨v, hv⟩
        have hv' : v ∉ ulamBlock k := by
          intro h
          exact u.2 (hv ▸ (relabelWord_mem_block hr hfix v).mpr h)
        exact hu ⟨⟨v, hv'⟩, Subtype.ext hv⟩
      simp [M, hdead t ht u hu']
    calc
      _ = ∑' u : range e, M t u := (Equiv.ofInjective e he).tsum_eq _
      _ = (∑' u, (range e).indicator (M t) u) := tsum_subtype _ _
      _ = _ := by
        apply tsum_congr
        intro u
        by_cases hu : u ∈ range e <;> simp [hu, hout]
  refine le_antisymm (iSup_mono hle) ?_
  have hsup : (⨆ t, ∑' u, M t u) ≤ b ⊔ ⨆ t, ∑' u, M t (e u) := by
    apply iSup_le
    intro t
    by_cases ht : T ≤ t
    · rw [← heq t ht]
      exact le_sup_of_le_right (le_iSup (fun t => ∑' u, M t (e u)) t)
    · exact le_sup_of_le_left (hearly t (lt_of_not_ge ht))
  rw [sup_eq_right.mpr (le_of_not_gt fun h => hb.not_ge (hsup.trans (sup_le le_rfl h.le)))]
    at hsup
  exact hsup

end PlanarMapsGrowthFragmentations.TailAtomless
