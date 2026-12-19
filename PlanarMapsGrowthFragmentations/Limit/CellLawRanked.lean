/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.CellLawCounts
public import PlanarMapsGrowthFragmentations.Limit.LampertiPathJumps

/-!
# Measurability of ranked jump sizes

Positive thresholds of the ranked size are described by the number of drops above the threshold,
including when jump sizes are tied.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.CellLaw.Ranked

open CellLaw.Counts LampertiPath

private structure PositiveJump (f : ℝ≥0 → ℝ) where
  val : ℝ≥0
  pos : 0 < drop f val

private theorem positiveJump_val_injective {f : ℝ≥0 → ℝ} :
    Injective (fun t : PositiveJump f => t.1) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  cases h
  rfl

private noncomputable def positiveJumpEquivSubtype (f : ℝ≥0 → ℝ) :
    PositiveJump f ≃ {t : ℝ≥0 // 0 < drop f t} where
  toFun t := ⟨t.1, t.2⟩
  invFun t := ⟨t.1, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def jumpKey (f : ℝ≥0 → ℝ) :
    PositiveJump f → ℝᵒᵈ ×ₗ ℝ≥0 :=
  fun t => toLex (OrderDual.toDual (drop f t.1), t.1)

private theorem jumpKey_injective (f : ℝ≥0 → ℝ) : Injective (jumpKey f) := by
  intro s t h
  apply positiveJump_val_injective
  exact congrArg (fun z : ℝᵒᵈ ×ₗ ℝ≥0 => (ofLex z).2) h

private noncomputable local instance positiveJumpLinearOrder (f : ℝ≥0 → ℝ) :
    LinearOrder (PositiveJump f) := LinearOrder.lift' (jumpKey f) (jumpKey_injective f)

private theorem mem_Iio_jump_iff {f : ℝ≥0 → ℝ} (s t : PositiveJump f) :
    s < t ↔ drop f t.1 < drop f s.1 ∨ (drop f s.1 = drop f t.1 ∧ s.1 < t.1) := by
  change jumpKey f s < jumpKey f t ↔ _
  rw [Prod.Lex.lt_iff]
  rfl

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
      exact (mem_Iio_jump_iff (f := f) ⟨s, hpos⟩ t).mpr hs
    · rintro ⟨s, hs, rfl⟩
      exact (mem_Iio_jump_iff (f := f) s t).mp hs
  have hcard : {s : ℝ≥0 |
      drop f t.1 < drop f s ∨ (drop f s = drop f t.1 ∧ s < t.1)}.encard =
      (Iio t).encard :=
    (congrArg encard himage).trans (positiveJump_val_injective.encard_image _)
  constructor
  · intro h
    exact hcard.symm.trans h.2
  · intro h
    exact ⟨t.2, hcard.trans h⟩

private theorem exists_exact_encard_Iio_finite {J : Type*} [LinearOrder J] [Finite J]
    (j : ℕ) (hj : (j : ℕ∞) < (univ : Set J).encard) :
    ∃ a : J, (Iio a).encard = j := by
  induction j with
  | zero =>
      obtain ⟨a, -, hamin⟩ := Set.exists_min_image (univ : Set J) id (Set.toFinite _)
        (nonempty_of_encard_ne_zero (ne_of_gt hj))
      have hIio : Iio a = ∅ := by
        ext b
        simp only [mem_Iio, mem_empty_iff_false, iff_false]
        intro hba
        exact (not_le_of_gt hba) (hamin b (mem_univ b))
      exact ⟨a, by simp [hIio]⟩
  | succ j ih =>
      have hjle : (j : ℕ∞) ≤ ((j + 1 : ℕ) : ℕ∞) := by exact_mod_cast j.le_succ
      have hjlt : (j : ℕ∞) < (univ : Set J).encard := hjle.trans_lt hj
      obtain ⟨b, hb⟩ := ih hjlt
      have hA : (Ioi b).Nonempty := by
        by_contra hne
        have hsub : (univ : Set J) ⊆ Iic b := by
          intro c _
          by_contra hcb
          exact hne ⟨c, lt_of_not_ge hcb⟩
        have hcard : (Iic b).encard = (j + 1 : ℕ) := by
          rw [← Iio_insert, encard_insert_of_notMem (by simp), hb]
          simp
        have hle : (univ : Set J).encard ≤ (Iic b).encard := encard_mono hsub
        rw [hcard] at hle
        exact (not_lt_of_ge hle) hj
      obtain ⟨a, haA, hamin⟩ := Set.exists_min_image (Ioi b) id (Set.toFinite _) hA
      have hIio : Iio a = Iic b := by
        ext c
        simp only [mem_Iio, mem_Iic]
        constructor
        · intro hca
          by_contra hcb
          exact (not_lt_of_ge (hamin c (lt_of_not_ge hcb))) hca
        · intro hcb
          exact hcb.trans_lt haA
      refine ⟨a, ?_⟩
      rw [hIio, ← Iio_insert, encard_insert_of_notMem (by simp), hb]
      simp

private theorem exists_isRankedJump_of_dropCount {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    {T : ℝ≥0} (habs : ∀ t ≥ T, f t = 0) {a : ℝ} (ha : 0 < a) {j : ℕ}
    (hj : (j : ℕ∞) < dropCount f a T) : ∃ t, IsRankedJump f j t := by
  by_cases hinf : {t : ℝ≥0 | 0 < drop f t}.Infinite
  · exact exists_isRankedJump hf habs hinf j
  have hfin : {t : ℝ≥0 | 0 < drop f t}.Finite := Set.not_infinite.mp hinf
  let _ : Finite {t : ℝ≥0 // 0 < drop f t} := Set.finite_coe_iff.mpr hfin
  have hposcard : (j : ℕ∞) < {t : ℝ≥0 | 0 < drop f t}.encard := hj.trans_le (encard_mono (by
    intro t ht
    exact ha.trans ht.2))
  let _ : Finite (PositiveJump f) := Finite.of_equiv {t : ℝ≥0 // 0 < drop f t}
    (positiveJumpEquivSubtype f).symm
  have himage : PositiveJump.val '' (univ : Set (PositiveJump f)) =
      {t : ℝ≥0 | 0 < drop f t} := by
    ext t
    constructor
    · rintro ⟨s, -, rfl⟩
      exact s.2
    · intro ht
      exact ⟨⟨t, ht⟩, mem_univ _, rfl⟩
  have hcard : (univ : Set (PositiveJump f)).encard = {t : ℝ≥0 | 0 < drop f t}.encard := by
    rw [← himage, positiveJump_val_injective.encard_image]
  obtain ⟨t, ht⟩ := exists_exact_encard_Iio_finite j (by rwa [← hcard] at hposcard)
  exact ⟨t.1, (isRankedJump_iff j t).mpr ht⟩

private theorem jumpSize_of_pos {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {T : ℝ≥0}
    (habs : ∀ t ≥ T, f t = 0) {j : ℕ} (hj : 0 < jumpSize f j) :
    ∃ t, IsRankedJump f j t ∧ jumpSize f j = drop f t := by
  by_cases h : ∃ t, IsRankedJump f j t
  · obtain ⟨t, ht⟩ := h
    exact ⟨t, ht, jumpSize_of_isRankedJump hf habs ht⟩
  · simp [jumpSize, jumpTime, not_exists.mp h, drop,
      leftLim_eq_of_isBot (a := (0 : ℝ≥0)) isBot_zero] at hj

private theorem jumpSize_nonneg {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {T : ℝ≥0}
    (habs : ∀ t ≥ T, f t = 0) (j : ℕ) : 0 ≤ jumpSize f j := by
  by_cases h : ∃ t, IsRankedJump f j t
  · obtain ⟨t, ht⟩ := h
    rw [jumpSize_of_isRankedJump hf habs ht]
    exact ht.1.le
  · simp [jumpSize, jumpTime, not_exists.mp h, drop,
      leftLim_eq_of_isBot (a := (0 : ℝ≥0)) isBot_zero]

/-- Above a positive threshold, the ranked size is the cardinality threshold for all drops. -/
theorem jumpSize_gt_iff_lt_dropCount {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {T : ℝ≥0}
    (habs : ∀ t ≥ T, f t = 0) {a : ℝ} (ha : 0 < a) (j : ℕ) :
    a < jumpSize f j ↔ (j : ℕ∞) < dropCount f a T := by
  have hleT {t : ℝ≥0} (ht : 0 < drop f t) : t ≤ T := by
    by_contra htT
    rw [drop_eq_zero_of_absorbed habs (not_le.1 htT)] at ht
    exact (lt_irrefl 0 ht)
  constructor
  · intro hjump
    obtain ⟨r, hr, hsize⟩ := jumpSize_of_pos hf habs (ha.trans hjump)
    have hsub : insert r {s : ℝ≥0 |
        drop f r < drop f s ∨ (drop f s = drop f r ∧ s < r)} ⊆
        {s : ℝ≥0 | s ≤ T ∧ a < drop f s} := by
      intro s hs
      rcases hs with rfl | hs
      · exact ⟨hleT hr.1, by rwa [← hsize]⟩
      · have hspos : 0 < drop f s := by
          rcases hs with h | h
          · exact hr.1.trans h
          · exact h.1.symm ▸ hr.1
        refine ⟨hleT hspos, ?_⟩
        rw [hsize] at hjump
        rcases hs with h | h
        · exact hjump.trans h
        · simpa only [h.1] using hjump
    have hle := encard_mono hsub
    rw [encard_insert_of_notMem (by simp), hr.2] at hle
    apply (ENat.add_one_le_iff (m := (j : ℕ∞)) (by simp)).mp
    exact hle
  · intro hj
    obtain ⟨r, hr⟩ := exists_isRankedJump_of_dropCount hf habs ha hj
    have hdrop : a < drop f r := by
      by_contra hnot
      have hsub : {s : ℝ≥0 | s ≤ T ∧ a < drop f s} ⊆ {s : ℝ≥0 |
          drop f r < drop f s ∨ (drop f s = drop f r ∧ s < r)} := by
        intro s hs
        exact Or.inl (lt_of_le_of_lt (le_of_not_gt hnot) hs.2)
      have hle := encard_mono hsub
      rw [hr.2] at hle
      exact (not_lt_of_ge hle) hj
    rw [jumpSize_of_isRankedJump hf habs hr]
    exact hdrop

/-- Ranked jump sizes are measurable for a common absorption horizon, with no no-ties
assumption. -/
theorem measurable_jumpSize_bounded {Ω : Type*} [MeasurableSpace Ω] {Z : Ω → ℝ≥0 → ℝ}
    (hZ : ∀ ω, IsCadlag (Z ω)) (hmeas : ∀ t, Measurable fun ω => Z ω t)
    {T : ℝ≥0} (habs : ∀ ω, ∀ t ≥ T, Z ω t = 0) (j : ℕ) :
    Measurable fun ω => jumpSize (Z ω) j := by
  apply measurable_of_Ioi
  intro a
  change MeasurableSet {ω | a < jumpSize (Z ω) j}
  by_cases ha : 0 < a
  · have heq : {ω | a < jumpSize (Z ω) j} =
        {ω | (j : ℕ∞) < dropCount (Z ω) a T} := by
      ext ω
      exact jumpSize_gt_iff_lt_dropCount (hZ ω) (habs ω) ha j
    rw [heq]
    exact (measurable_dropCount hZ hmeas T ha) MeasurableSet.of_discrete
  · by_cases ha0 : a = 0
    · subst a
      have heq : {ω | 0 < jumpSize (Z ω) j} = ⋃ n : ℕ,
          {ω | (j : ℕ∞) < dropCount (Z ω) (1 / (n + 1 : ℝ)) T} := by
        ext ω
        simp only [mem_ofPred_eq, mem_iUnion]
        constructor
        · intro hjump
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hjump
          exact ⟨n, (jumpSize_gt_iff_lt_dropCount (hZ ω) (habs ω)
            (by positivity) j).mp hn⟩
        · rintro ⟨n, hn⟩
          have h := (jumpSize_gt_iff_lt_dropCount (hZ ω) (habs ω)
            (show 0 < 1 / (n + 1 : ℝ) by positivity) j).mpr hn
          exact (show 0 < 1 / (n + 1 : ℝ) by positivity).trans h
      rw [heq]
      exact MeasurableSet.iUnion fun n =>
        (measurable_dropCount hZ hmeas T (by positivity)) MeasurableSet.of_discrete
    · have haNeg : a < 0 := (le_of_not_gt ha).lt_of_ne ha0
      have heq : {ω | a < jumpSize (Z ω) j} = Set.univ := by
        ext ω
        simp only [mem_ofPred_eq, mem_univ, iff_true]
        exact haNeg.trans_le (jumpSize_nonneg (hZ ω) (habs ω) j)
      rw [heq]
      exact MeasurableSet.univ

private theorem jumpSize_gt_iff_exists_nat {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    (habs : ∃ T : ℝ≥0, ∀ t ≥ T, f t = 0) {a : ℝ} (ha : 0 < a) (j : ℕ) :
    a < jumpSize f j ↔ ∃ N : ℕ, (j : ℕ∞) < dropCount f a N := by
  obtain ⟨T, hT⟩ := habs
  constructor
  · intro h
    have hc := (jumpSize_gt_iff_lt_dropCount hf hT ha j).mp h
    obtain ⟨N, hN⟩ := exists_nat_ge T
    refine ⟨N, hc.trans_le (encard_mono ?_)⟩
    intro t ht
    exact ⟨ht.1.trans hN, ht.2⟩
  · rintro ⟨N, hc⟩
    apply (jumpSize_gt_iff_lt_dropCount hf hT ha j).mpr
    exact hc.trans_le (encard_mono (fun t ht => by
      have hdrop := ht.2
      have htT : t ≤ T := by
        by_contra htT'
        rw [drop_eq_zero_of_absorbed hT (not_le.1 htT')] at hdrop
        exact (not_lt_of_ge ha.le) hdrop
      exact ⟨htT, ht.2⟩))

/-- Ranked jump sizes are measurable with an absorption time depending on the sample,
and without any no-ties assumption. -/
theorem measurable_jumpSize {Ω : Type*} [MeasurableSpace Ω] {Z : Ω → ℝ≥0 → ℝ}
    (hZ : ∀ ω, IsCadlag (Z ω)) (hmeas : ∀ t, Measurable fun ω => Z ω t)
    (habs : ∀ ω, ∃ T : ℝ≥0, ∀ t ≥ T, Z ω t = 0) (j : ℕ) :
    Measurable fun ω => jumpSize (Z ω) j := by
  apply measurable_of_Ioi
  intro a
  change MeasurableSet {ω | a < jumpSize (Z ω) j}
  by_cases ha : 0 < a
  · have heq : {ω | a < jumpSize (Z ω) j} = ⋃ N : ℕ,
        {ω | (j : ℕ∞) < dropCount (Z ω) a N} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion]
      exact jumpSize_gt_iff_exists_nat (hZ ω) (habs ω) ha j
    rw [heq]
    exact MeasurableSet.iUnion fun N =>
      (measurable_dropCount hZ hmeas N ha) MeasurableSet.of_discrete
  · by_cases ha0 : a = 0
    · subst a
      have heq : {ω | 0 < jumpSize (Z ω) j} = ⋃ n : ℕ, ⋃ N : ℕ,
          {ω | (j : ℕ∞) < dropCount (Z ω) (1 / (n + 1 : ℝ)) N} := by
        ext ω
        simp only [mem_ofPred_eq, mem_iUnion]
        constructor
        · intro hjump
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hjump
          obtain ⟨N, hN⟩ :=
            (jumpSize_gt_iff_exists_nat (hZ ω) (habs ω) (by positivity) j).mp hn
          exact ⟨n, N, hN⟩
        · rintro ⟨n, N, hc⟩
          have h := (jumpSize_gt_iff_exists_nat (hZ ω) (habs ω)
            (show 0 < 1 / (n + 1 : ℝ) by positivity) j).mpr ⟨N, hc⟩
          exact (show 0 < 1 / (n + 1 : ℝ) by positivity).trans h
      rw [heq]
      exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun N =>
        (measurable_dropCount hZ hmeas N (by positivity)) MeasurableSet.of_discrete
    · have haNeg : a < 0 := (le_of_not_gt ha).lt_of_ne ha0
      have heq : {ω | a < jumpSize (Z ω) j} = Set.univ := by
        ext ω
        simp only [mem_ofPred_eq, mem_univ, iff_true]
        obtain ⟨T, hT⟩ := habs ω
        exact haNeg.trans_le (jumpSize_nonneg (hZ ω) hT j)
      rw [heq]
      exact MeasurableSet.univ

end PlanarMapsGrowthFragmentations.CellLaw.Ranked
