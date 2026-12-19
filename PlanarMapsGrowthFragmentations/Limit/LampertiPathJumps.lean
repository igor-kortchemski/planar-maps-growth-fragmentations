/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Data.Finset.Sort
public import PlanarMapsGrowthFragmentations.Limit.LampertiPath

/-!
# Ranking the jumps of an absorbed càdlàg path

Positive jumps are ordered by decreasing drop and, for equal drops, increasing time. Finite initial
segments make this order isomorphic locally to an initial segment of the naturals.
-/

@[expose] public section

open Filter Function Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.LampertiPath

private theorem exists_encard_Iio_ge {J : Type*} [LinearOrder J] [Infinite J]
    (hfin : ∀ b : J, (Iio b).Finite) (j : ℕ) : ∃ b : J, (j : ℕ∞) ≤ (Iio b).encard := by
  induction j with
  | zero => exact ⟨Classical.choice inferInstance, by simp⟩
  | succ j ih =>
      obtain ⟨b, hb⟩ := ih
      have hIic : (Iic b).Finite := by
        rw [← Iio_insert]
        exact (hfin b).insert b
      obtain ⟨a, -, ha⟩ := (Set.infinite_univ (α := J)).exists_notMem_finite hIic
      have hba : b < a := lt_of_not_ge ha
      refine ⟨a, ?_⟩
      have hsub : Iic b ⊆ Iio a := fun c hc => hc.trans_lt hba
      calc
        (j.succ : ℕ∞) = (j : ℕ∞) + 1 := by rfl
        _ ≤ (Iio b).encard + 1 := by simpa using add_le_add hb (le_refl 1)
        _ = (insert b (Iio b)).encard := (encard_insert_of_notMem (by simp)).symm
        _ = (Iic b).encard := congrArg encard Iio_insert
        _ ≤ (Iio a).encard := encard_mono hsub

/-- In an infinite linear order with finite lower intervals, every natural occurs as a rank. -/
private theorem exists_exact_encard_Iio {J : Type*} [LinearOrder J] [Infinite J]
    (hfin : ∀ b : J, (Iio b).Finite) (j : ℕ) : ∃ b : J, (Iio b).encard = j := by
  obtain ⟨b, hb⟩ := exists_encard_Iio_ge hfin j
  let S : Set J := Iic b
  have hS : S.Finite := by
    dsimp only [S]
    rw [← Iio_insert]
    exact (hfin b).insert b
  let _ : Fintype S := hS.fintype
  have hcard : (j + 1 : ℕ∞) ≤ S.encard := by
    calc
      (j + 1 : ℕ∞) ≤ (Iio b).encard + 1 := by simpa using add_le_add hb (le_refl 1)
      _ = (insert b (Iio b)).encard := (encard_insert_of_notMem (by simp)).symm
      _ = S.encard := congrArg encard Iio_insert
  have hjS : (j : ℕ∞) < S.encard :=
    lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self j) hcard
  have hj : j < Fintype.card S := by
    apply ENat.natCast_lt_natCast.mp
    rwa [Set.coe_fintypeCard]
  let e := Fintype.orderIsoFinOfCardEq S rfl
  let i : Fin (Fintype.card S) := ⟨j, hj⟩
  let aS : S := e i
  let a : J := aS.1
  refine ⟨a, ?_⟩
  have hI : Iio a = Subtype.val '' (Iio aS) := by
    ext c
    constructor
    · intro hc
      have hcS : c ∈ S := by
        dsimp only [S]
        exact (show c < a from hc).le.trans aS.2
      exact ⟨⟨c, hcS⟩, hc, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact hc
  have hIe : e.symm '' (Iio aS) = Iio i := by
    rw [e.symm.image_Iio]
    have he : e.symm aS = i := e.symm_apply_apply i
    rw [he]
  calc
    (Iio a).encard = (Iio aS).encard := by
      rw [hI, Subtype.val_injective.encard_image]
    _ = (e.symm '' (Iio aS)).encard := (e.symm.injective.encard_image _).symm
    _ = (Iio i).encard := by rw [hIe]
    _ = j := by
      rw [Set.encard_eq_coe_toFinset_card]
      simp
      rfl


/-- The subtype consisting of the positive drops of `f`. -/
private structure PositiveJump (f : ℝ≥0 → ℝ) where
  val : ℝ≥0
  pos : 0 < drop f val

private theorem positiveJump_ext {f : ℝ≥0 → ℝ} {s t : PositiveJump f}
    (h : s.1 = t.1) : s = t := by
  cases s
  cases t
  cases h
  rfl

private theorem positiveJump_val_injective {f : ℝ≥0 → ℝ} :
    Injective (fun t : PositiveJump f => t.1) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  cases h
  rfl

private noncomputable def positiveJumpEquivSubtype {f : ℝ≥0 → ℝ} (S : Set ℝ≥0)
    (hS : S = {t | 0 < drop f t}) : PositiveJump f ≃ S where
  toFun t := ⟨t.1, hS.symm ▸ t.2⟩
  invFun t := ⟨t.1, hS ▸ t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def jumpKey (f : ℝ≥0 → ℝ) : PositiveJump f → ℝᵒᵈ ×ₗ ℝ≥0 :=
  fun t => toLex (OrderDual.toDual (drop f t.1), t.1)

private theorem jumpKey_injective (f : ℝ≥0 → ℝ) : Injective (jumpKey f) := by
  intro s t h
  apply positiveJump_ext
  exact congrArg (fun z : ℝᵒᵈ ×ₗ ℝ≥0 => (ofLex z).2) h

private noncomputable local instance positiveJumpLinearOrder (f : ℝ≥0 → ℝ) :
    LinearOrder (PositiveJump f) := LinearOrder.lift' (jumpKey f) (jumpKey_injective f)

private theorem mem_Iio_jump_iff {f : ℝ≥0 → ℝ} (s t : PositiveJump f) :
    s < t ↔ drop f t.1 < drop f s.1 ∨ (drop f s.1 = drop f t.1 ∧ s.1 < t.1) := by
  change jumpKey f s < jumpKey f t ↔ _
  rw [Prod.Lex.lt_iff]
  rfl

private theorem jump_Iio_finite {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {T : ℝ≥0}
    (habs : ∀ t ≥ T, f t = 0) (t : PositiveJump f) : (Iio t).Finite := by
  have hreal : {s : ℝ≥0 | drop f t.1 / 2 < drop f s}.Finite :=
    finite_drop_gt hf habs (half_pos t.2)
  apply (hreal.preimage positiveJump_val_injective.injOn).subset
  intro s hs
  have hs' := (mem_Iio_jump_iff s t).mp hs
  have hd : drop f t.1 ≤ drop f s.1 := by
    rcases hs' with h | h
    · exact h.le
    · exact h.1.ge
  exact (half_lt_self t.2).trans_le hd

private theorem isRankedJump_iff {f : ℝ≥0 → ℝ} (j : ℕ) (t : PositiveJump f) :
    IsRankedJump f j t.1 ↔ (Iio t).encard = j := by
  have himage : {s : ℝ≥0 |
      drop f t.1 < drop f s ∨ (drop f s = drop f t.1 ∧ s < t.1)} =
      PositiveJump.val '' (Iio t) := by
    ext s
    constructor
    · intro hs
      change drop f t.1 < drop f s ∨ (drop f s = drop f t.1 ∧ s < t.1) at hs
      have hpos : 0 < drop f s := by
        rcases hs with h | h
        · exact t.2.trans h
        · exact h.1 ▸ t.2
      refine ⟨⟨s, hpos⟩, ?_, rfl⟩
      show (⟨s, hpos⟩ : PositiveJump f) < t
      exact (mem_Iio_jump_iff (f := f) ⟨s, hpos⟩ t).mpr hs
    · rintro ⟨s, hs, rfl⟩
      exact (mem_Iio_jump_iff (f := f) s t).mp (show s < t from hs)
  have hcard : {s : ℝ≥0 |
      drop f t.1 < drop f s ∨ (drop f s = drop f t.1 ∧ s < t.1)}.encard =
      (Iio t).encard :=
    (congrArg encard himage).trans (positiveJump_val_injective.encard_image _)
  constructor
  · intro h
    exact hcard.symm.trans h.2
  · intro h
    exact ⟨t.2, hcard.trans h⟩

/-- A rank has at most one jump time. -/
theorem isRankedJump_unique {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {T : ℝ≥0}
    (habs : ∀ t ≥ T, f t = 0) {j : ℕ} {s t : ℝ≥0}
    (hs : IsRankedJump f j s) (ht : IsRankedJump f j t) : s = t := by
  let S : PositiveJump f := ⟨s, hs.1⟩
  let U : PositiveJump f := ⟨t, ht.1⟩
  have hcard : (Iio S).encard = (Iio U).encard :=
    ((isRankedJump_iff j S).mp hs).trans ((isRankedJump_iff j U).mp ht).symm
  have heq : S = U := by
    rcases lt_trichotomy S U with h | h | h
    · have hsub : Iio S ⊂ Iio U := Iio_ssubset_Iio h
      have hlt : (Iio S).encard < (Iio U).encard :=
        (jump_Iio_finite hf habs S).encard_lt_encard hsub
      exact (hlt.ne hcard).elim
    · exact h
    · have hsub : Iio U ⊂ Iio S := Iio_ssubset_Iio h
      have hlt : (Iio U).encard < (Iio S).encard :=
        (jump_Iio_finite hf habs U).encard_lt_encard hsub
      exact (hlt.ne hcard.symm).elim
  exact congrArg (fun t : PositiveJump f => t.1) heq

/-- Every rank has a jump when there are infinitely many positive drops. -/
theorem exists_isRankedJump {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {T : ℝ≥0}
    (habs : ∀ t ≥ T, f t = 0) (hinf : {t | 0 < drop f t}.Infinite) (j : ℕ) :
    ∃ t, IsRankedJump f j t := by
  let _ : Infinite {t : ℝ≥0 // 0 < drop f t} := infinite_coe_iff.mpr hinf
  let _ : Infinite (PositiveJump f) := Infinite.of_injective
    (fun t : {t : ℝ≥0 // 0 < drop f t} => (⟨t.1, t.2⟩ : PositiveJump f))
    (fun _ _ h => Subtype.ext (congrArg (fun t : PositiveJump f => t.1) h))
  obtain ⟨t, ht⟩ := exists_exact_encard_Iio (jump_Iio_finite hf habs) j
  exact ⟨t.1, (isRankedJump_iff j t).mpr ht⟩

/-- A positive jump has exactly one rank. -/
theorem exists_isRankedJump_of_pos {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {T : ℝ≥0}
    (habs : ∀ t ≥ T, f t = 0) {t : ℝ≥0} (ht : 0 < drop f t) :
    ∃ j, IsRankedJump f j t := by
  let U : PositiveJump f := ⟨t, ht⟩
  obtain ⟨j, hj⟩ := (jump_Iio_finite hf habs U).exists_encard_eq_coe
  exact ⟨j, (isRankedJump_iff j U).mpr hj⟩

/-- The frozen infimum defining `jumpTime` is the time of the unique ranked jump. -/
theorem jumpTime_of_isRankedJump {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {T : ℝ≥0}
    (habs : ∀ t ≥ T, f t = 0) {j : ℕ} {t : ℝ≥0} (ht : IsRankedJump f j t) :
    jumpTime f j = (t : ℝ≥0∞) := by
  apply le_antisymm
  · exact iInf_le_of_le t (iInf_le_of_le ht le_rfl)
  · refine le_iInf fun s => le_iInf fun hs => ?_
    rw [isRankedJump_unique hf habs hs ht]

/-- The size of a ranked jump is the drop at its ranked time. -/
theorem jumpSize_of_isRankedJump {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {T : ℝ≥0}
    (habs : ∀ t ≥ T, f t = 0) {j : ℕ} {t : ℝ≥0} (ht : IsRankedJump f j t) :
    jumpSize f j = drop f t := by
  rw [jumpSize, jumpTime_of_isRankedJump hf habs ht, ENNReal.toNNReal_coe]

private noncomputable def rankedJump {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {T : ℝ≥0}
    (habs : ∀ t ≥ T, f t = 0) (hinf : {t | 0 < drop f t}.Infinite) (j : ℕ) :
    PositiveJump f :=
  ⟨Classical.choose (exists_isRankedJump hf habs hinf j),
    (Classical.choose_spec (exists_isRankedJump hf habs hinf j)).1⟩

private theorem isRankedJump_rankedJump {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {T : ℝ≥0}
    (habs : ∀ t ≥ T, f t = 0) (hinf : {t | 0 < drop f t}.Infinite) (j : ℕ) :
    IsRankedJump f j (rankedJump hf habs hinf j).1 :=
  Classical.choose_spec (exists_isRankedJump hf habs hinf j)

private noncomputable def positiveJumpEquiv {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {T : ℝ≥0}
    (habs : ∀ t ≥ T, f t = 0) (hinf : {t | 0 < drop f t}.Infinite) :
    ℕ ≃ PositiveJump f := by
  apply Equiv.ofBijective (rankedJump hf habs hinf)
  constructor
  · intro j k hjk
    have htime := congrArg PositiveJump.val hjk
    have hj := isRankedJump_rankedJump hf habs hinf j
    have hk := isRankedJump_rankedJump hf habs hinf k
    rw [← htime] at hk
    have hcardj := (isRankedJump_iff j (rankedJump hf habs hinf j)).mp hj
    have hcardk := (isRankedJump_iff k (rankedJump hf habs hinf j)).mp hk
    exact_mod_cast hcardj.symm.trans hcardk
  · intro t
    obtain ⟨j, hj⟩ := (jump_Iio_finite hf habs t).exists_encard_eq_coe
    refine ⟨j, ?_⟩
    apply positiveJump_ext
    exact isRankedJump_unique hf habs (isRankedJump_rankedJump hf habs hinf j)
      ((isRankedJump_iff j t).mpr hj)

/-- The ranked times and sizes enumerate exactly the pairs `(t, drop f t)` with positive drop. -/
theorem jumpTime_jumpSize_enumeration {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {T : ℝ≥0}
    (habs : ∀ t ≥ T, f t = 0) (hinf : {t | 0 < drop f t}.Infinite) :
    (∀ j, IsRankedJump f j (jumpTime f j).toNNReal) ∧
    (∀ t, 0 < drop f t →
      ∃! j, (jumpTime f j).toNNReal = t ∧ jumpSize f j = drop f t) := by
  constructor
  · intro j
    have hj := isRankedJump_rankedJump hf habs hinf j
    rw [jumpTime_of_isRankedJump hf habs hj, ENNReal.toNNReal_coe]
    exact hj
  · intro t ht
    obtain ⟨j, hj⟩ := exists_isRankedJump_of_pos hf habs ht
    refine ⟨j, ?_, ?_⟩
    · exact ⟨by rw [jumpTime_of_isRankedJump hf habs hj, ENNReal.toNNReal_coe],
        jumpSize_of_isRankedJump hf habs hj⟩
    · rintro k ⟨hkt, -⟩
      have hrank : IsRankedJump f k (jumpTime f k).toNNReal := by
        have hk0 := isRankedJump_rankedJump hf habs hinf k
        rw [jumpTime_of_isRankedJump hf habs hk0, ENNReal.toNNReal_coe]
        exact hk0
      rw [hkt] at hrank
      have hkc := (isRankedJump_iff k ⟨t, ht⟩).mp hrank
      have hjc := (isRankedJump_iff j ⟨t, ht⟩).mp hj
      exact_mod_cast hkc.symm.trans hjc

private theorem positiveJumpEquiv_apply {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {T : ℝ≥0}
    (habs : ∀ t ≥ T, f t = 0) (hinf : {t | 0 < drop f t}.Infinite) (j : ℕ) :
    positiveJumpEquiv hf habs hinf j = rankedJump hf habs hinf j := rfl

private theorem rankedJump_jumpSize {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {T : ℝ≥0}
    (habs : ∀ t ≥ T, f t = 0) (hinf : {t | 0 < drop f t}.Infinite) (j : ℕ) :
    jumpSize f j = drop f (rankedJump hf habs hinf j).1 :=
  jumpSize_of_isRankedJump hf habs (isRankedJump_rankedJump hf habs hinf j)

/-- Ranked jump sizes are strictly decreasing when positive drops have distinct sizes. -/
theorem strictAnti_jumpSize {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {T : ℝ≥0}
    (habs : ∀ t ≥ T, f t = 0) (hinf : {t | 0 < drop f t}.Infinite)
    (hties : InjOn (drop f) {t | 0 < drop f t}) : StrictAnti (jumpSize f) := by
  intro j k hjk
  rw [rankedJump_jumpSize hf habs hinf, rankedJump_jumpSize hf habs hinf]
  let a := rankedJump hf habs hinf j
  let b := rankedJump hf habs hinf k
  have hab : a < b := by
    rcases lt_trichotomy a b with h | h | h
    · exact h
    · have h' : rankedJump hf habs hinf j = rankedJump hf habs hinf k := h
      have hk := isRankedJump_rankedJump hf habs hinf k
      rw [← h'] at hk
      have hca := (isRankedJump_iff j a).mp (isRankedJump_rankedJump hf habs hinf j)
      have hcb := (isRankedJump_iff k a).mp hk
      have hjkEq : j = k := by exact_mod_cast hca.symm.trans hcb
      exact (ne_of_lt hjk hjkEq).elim
    · have hsub : Iio b ⊂ Iio a := Iio_ssubset_Iio h
      have hc : (Iio b).encard < (Iio a).encard :=
        (jump_Iio_finite hf habs b).encard_lt_encard hsub
      have hca := (isRankedJump_iff k b).mp (isRankedJump_rankedJump hf habs hinf k)
      have hcb := (isRankedJump_iff j a).mp (isRankedJump_rankedJump hf habs hinf j)
      rw [hca, hcb] at hc
      exact (not_lt_of_ge (by exact_mod_cast hjk.le) hc).elim
  rcases (mem_Iio_jump_iff a b).mp hab with h | h
  · exact h
  · have heq := hties a.2 b.2 h.1
    exact ((ne_of_lt hab) (positiveJump_ext heq)).elim

/-- Ranked jump sizes tend to zero. -/
theorem tendsto_jumpSize {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {T : ℝ≥0}
    (habs : ∀ t ≥ T, f t = 0) (hinf : {t | 0 < drop f t}.Infinite)
    (hnonneg : ∀ t, 0 ≤ drop f t) : Tendsto (jumpSize f) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let e := positiveJumpEquiv hf habs hinf
  have hreal : {t : ℝ≥0 | ε / 2 < drop f t}.Finite :=
    finite_drop_gt hf habs (half_pos hε)
  have hbad : {j | ε / 2 < jumpSize f j}.Finite := by
    apply (hreal.preimage (positiveJump_val_injective.comp e.injective).injOn).subset
    intro j hj
    change ε / 2 < jumpSize f j at hj
    change ε / 2 < drop f (e j).1
    have hej : e j = rankedJump hf habs hinf j := positiveJumpEquiv_apply hf habs hinf j
    rw [hej, ← rankedJump_jumpSize hf habs hinf]
    exact hj
  have hev : ∀ᶠ j in atTop, j ∉ {j | ε / 2 < jumpSize f j} := by
    rw [← Nat.cofinite_eq_atTop]
    exact hbad.eventually_cofinite_notMem
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, fun j hj => ?_⟩
  have hle : jumpSize f j ≤ ε / 2 := le_of_not_gt (hN j hj)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg]
  · exact hle.trans_lt (half_lt_self hε)
  · rw [rankedJump_jumpSize hf habs hinf]
    exact hnonneg _

/-- Functions vanishing at zero have the same sum over ranked jumps and over all jump times. -/
theorem tsum_jumpSize {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {T : ℝ≥0}
    (habs : ∀ t ≥ T, f t = 0) (hinf : {t | 0 < drop f t}.Infinite)
    (hnonneg : ∀ t, 0 ≤ drop f t) (g : ℝ → ℝ≥0∞) (hg : g 0 = 0) :
    (∑' j, g (jumpSize f j)) = ∑' t, g (drop f t) := by
  let S : Set ℝ≥0 := {t | 0 < drop f t}
  let e : ℕ ≃ PositiveJump f := positiveJumpEquiv hf habs hinf
  let eS : PositiveJump f ≃ S := positiveJumpEquivSubtype S rfl
  calc
    (∑' j, g (jumpSize f j)) = ∑' j, g (drop f (e j).1) := by
      apply tsum_congr
      intro j
      apply congrArg g
      have he : e j = rankedJump hf habs hinf j := positiveJumpEquiv_apply hf habs hinf j
      exact (rankedJump_jumpSize hf habs hinf j).trans
        (congrArg (fun t : PositiveJump f => drop f t.1) he.symm)
    _ = ∑' t : PositiveJump f, g (drop f t.1) :=
      e.tsum_eq (fun t : PositiveJump f => g (drop f t.1))
    _ = ∑' t : S, g (drop f t.1) := eS.tsum_eq (fun t : S => g (drop f t.1))
    _ = ∑' t, S.indicator (fun t => g (drop f t)) t := tsum_subtype S (fun t : ℝ≥0 => g (drop f t))
    _ = ∑' t, g (drop f t) := by
      apply tsum_congr
      intro t
      by_cases ht : t ∈ S
      · simp [ht]
      · simp only [indicator_of_notMem ht]
        have hz : drop f t = 0 := le_antisymm (le_of_not_gt ht) (hnonneg t)
        rw [hz, hg]

end PlanarMapsGrowthFragmentations.LampertiPath
