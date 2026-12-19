/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.CellLawCounts
public import PlanarMapsGrowthFragmentations.Limit.LampertiPathJumps

/-!
# Measurability of ranked jump times

A countable first-drop cover, deduplicated by first occurrence, makes the ranked-order predecessor
set measurable. The rank condition can then be checked along the original countable cover.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.CellLaw.Time

open CellLaw.Jumps CellLaw.Counts CellMeasurable LampertiPath

private noncomputable def jumpParameter : ℕ → ℚ≥0 × {a : ℚ // 0 < a} :=
  Classical.choose (exists_surjective_nat (ℚ≥0 × {a : ℚ // 0 < a}))

private theorem jumpParameter_surjective : Surjective jumpParameter :=
  Classical.choose_spec (exists_surjective_nat (ℚ≥0 × {a : ℚ // 0 < a}))

private noncomputable def dropTimeCover (f : ℝ≥0 → ℝ) (n : ℕ) : ℝ≥0∞ :=
  firstDropAbove ((jumpParameter n).1 : ℝ≥0) (((jumpParameter n).2 : ℚ) : ℝ) f

private theorem dropTimeCover_spec {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {s : ℝ≥0}
    (hs : 0 < drop f s) : ∃ n, dropTimeCover f n = (s : ℝ≥0∞) := by
  obtain ⟨q, a, ha, h⟩ := exists_rat_firstDropAbove_eq hf hs
  obtain ⟨n, hn⟩ := jumpParameter_surjective (q, ⟨a, ha⟩)
  exact ⟨n, by simp only [dropTimeCover, hn, h]⟩

private noncomputable def dropTime (f : ℝ≥0 → ℝ) (n : ℕ) : ℝ≥0 :=
  (dropTimeCover f n).toNNReal

private noncomputable def dropSizeCover (f : ℝ≥0 → ℝ) (n : ℕ) : ℝ :=
  drop f (dropTime f n)

private def IsFirstCover (f : ℝ≥0 → ℝ) (n : ℕ) : Prop :=
  ∀ m < n, dropTimeCover f m ≠ dropTimeCover f n

private noncomputable def predecessorIndices (f : ℝ≥0 → ℝ) (r : ℝ≥0) : Set ℕ :=
  {m | dropTimeCover f m ≠ ⊤ ∧ IsFirstCover f m ∧
    (drop f r < dropSizeCover f m ∨
      (dropSizeCover f m = drop f r ∧ dropTime f m < r))}

private theorem cover_injective_of_first {f : ℝ≥0 → ℝ} {m n : ℕ}
    (hm : IsFirstCover f m) (hn : IsFirstCover f n)
    (heq : dropTimeCover f m = dropTimeCover f n) : m = n := by
  rcases lt_trichotomy m n with h | h | h
  · exact (hn m h heq).elim
  · exact h
  · exact (hm n h heq.symm).elim

private noncomputable def firstCoverIndex (f : ℝ≥0 → ℝ) {s : ℝ≥0∞}
    (h : ∃ n, dropTimeCover f n = s) : ℕ := Nat.find h

private theorem dropTimeCover_firstCoverIndex (f : ℝ≥0 → ℝ) {s : ℝ≥0∞}
    (h : ∃ n, dropTimeCover f n = s) : dropTimeCover f (firstCoverIndex f h) = s :=
  Nat.find_spec h

private theorem isFirstCover_firstCoverIndex (f : ℝ≥0 → ℝ) {s : ℝ≥0∞}
    (h : ∃ n, dropTimeCover f n = s) : IsFirstCover f (firstCoverIndex f h) := by
  intro m hm heq
  exact (Nat.not_lt_of_le (Nat.find_min' h
    (heq.trans (dropTimeCover_firstCoverIndex f h)))) hm

private theorem predecessor_image {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {r : ℝ≥0}
    (hr : 0 < drop f r) : dropTime f '' predecessorIndices f r = {s : ℝ≥0 |
      drop f r < drop f s ∨ (drop f s = drop f r ∧ s < r)} := by
  ext s
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact hm.2.2
  · intro hs
    have hspos : 0 < drop f s := by
      rcases hs with h | h
      · exact hr.trans h
      · exact h.1.symm ▸ hr
    obtain ⟨n, hn⟩ := dropTimeCover_spec hf hspos
    let hex : ∃ n, dropTimeCover f n = (s : ℝ≥0∞) := ⟨n, hn⟩
    let k := firstCoverIndex f hex
    have hk : dropTimeCover f k = (s : ℝ≥0∞) := dropTimeCover_firstCoverIndex f hex
    have hkfirst : IsFirstCover f k := isFirstCover_firstCoverIndex f hex
    have hks : dropTime f k = s := by
      change (dropTimeCover f k).toNNReal = s
      rw [hk, ENNReal.toNNReal_coe]
    refine ⟨k, ?_, hks⟩
    refine ⟨by rw [hk]; exact ENNReal.coe_ne_top, hkfirst, ?_⟩
    rw [dropSizeCover, hks]
    exact hs

private theorem encard_predecessorIndices {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {r : ℝ≥0}
    (hr : 0 < drop f r) : (predecessorIndices f r).encard = {s : ℝ≥0 |
      drop f r < drop f s ∨ (drop f s = drop f r ∧ s < r)}.encard := by
  have hinj : InjOn (dropTime f) (predecessorIndices f r) := by
    intro m hm n hn heq
    apply cover_injective_of_first hm.2.1 hn.2.1
    have h := congrArg (fun t : ℝ≥0 => (t : ℝ≥0∞)) heq
    rw [dropTime, dropTime, ENNReal.coe_toNNReal hm.1, ENNReal.coe_toNNReal hn.1] at h
    exact h
  rw [← hinj.encard_image, predecessor_image hf hr]

private theorem isRankedJump_iff_encard_predecessorIndices {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    {r : ℝ≥0} (hr : 0 < drop f r) (j : ℕ) :
    IsRankedJump f j r ↔ (predecessorIndices f r).encard = j := by
  rw [encard_predecessorIndices hf hr]
  exact ⟨fun h => h.2, fun h => ⟨hr, h⟩⟩

private theorem measurable_dropTimeCover {Ω : Type*} [MeasurableSpace Ω]
    {Z : Ω → ℝ≥0 → ℝ} (hZ : ∀ ω, IsCadlag (Z ω))
    (hmeas : ∀ t, Measurable fun ω => Z ω t) (n : ℕ) :
    Measurable fun ω => dropTimeCover (Z ω) n := by
  exact measurable_firstDropAbove_rat hZ hmeas (jumpParameter n).1 (jumpParameter n).2.2

private theorem measurable_dropTime {Ω : Type*} [MeasurableSpace Ω]
    {Z : Ω → ℝ≥0 → ℝ} (hZ : ∀ ω, IsCadlag (Z ω))
    (hmeas : ∀ t, Measurable fun ω => Z ω t) (n : ℕ) :
    Measurable fun ω => dropTime (Z ω) n :=
  ENNReal.measurable_toNNReal.comp (measurable_dropTimeCover hZ hmeas n)

private theorem measurable_dropSizeCover {Ω : Type*} [MeasurableSpace Ω]
    {Z : Ω → ℝ≥0 → ℝ} (hZ : ∀ ω, IsCadlag (Z ω))
    (hmeas : ∀ t, Measurable fun ω => Z ω t) (n : ℕ) :
    Measurable fun ω => dropSizeCover (Z ω) n := by
  have htime := measurable_dropTime hZ hmeas n
  have hpair : Measurable fun ω : Ω => (ω, dropTime (Z ω) n) := measurable_id.prodMk htime
  exact ((measurable_leftLim hZ hmeas).sub (measurable_eval hZ hmeas)).comp hpair

private theorem measurableSet_isFirstCover {Ω : Type*} [MeasurableSpace Ω]
    {Z : Ω → ℝ≥0 → ℝ} (hZ : ∀ ω, IsCadlag (Z ω))
    (hmeas : ∀ t, Measurable fun ω => Z ω t) (n : ℕ) :
    MeasurableSet {ω | IsFirstCover (Z ω) n} := by
  have hset : {ω | IsFirstCover (Z ω) n} = ⋂ m : ℕ,
      {ω | m < n → dropTimeCover (Z ω) m ≠ dropTimeCover (Z ω) n} := by
    ext ω
    simp only [IsFirstCover, mem_ofPred_eq, mem_iInter]
  rw [hset]
  apply MeasurableSet.iInter
  intro m
  by_cases hm : m < n
  · have heq : {ω | m < n → dropTimeCover (Z ω) m ≠ dropTimeCover (Z ω) n} =
        {ω | dropTimeCover (Z ω) m = dropTimeCover (Z ω) n}ᶜ := by
      ext ω
      simp [hm]
    rw [heq]
    exact (measurableSet_eq_fun (measurable_dropTimeCover hZ hmeas m)
      (measurable_dropTimeCover hZ hmeas n)).compl
  · have heq : {ω | m < n → dropTimeCover (Z ω) m ≠ dropTimeCover (Z ω) n} = Set.univ := by
      ext ω
      simp [hm]
    rw [heq]
    exact MeasurableSet.univ

private theorem measurableSet_encard_eq_nat {Ω : Type*} [MeasurableSpace Ω]
    {S : Ω → Set ℕ} (hS : ∀ n, MeasurableSet {ω | n ∈ S ω}) (j : ℕ) :
    MeasurableSet {ω | (S ω).encard = j} := by
  have hle (n : ℕ) : MeasurableSet {ω | (n : ℕ∞) ≤ (S ω).encard} := by
    have heq : {ω | (n : ℕ∞) ≤ (S ω).encard} =
        ⋃ F : {F : Finset ℕ // F.card = n}, ⋂ k : F.1, {ω | k.1 ∈ S ω} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
      constructor
      · intro h
        obtain ⟨t, ht, htn⟩ := exists_subset_encard_eq h
        have hfin : t.Finite := finite_of_encard_eq_coe htn
        refine ⟨⟨hfin.toFinset, ?_⟩, fun k => ht (hfin.mem_toFinset.1 k.2)⟩
        rw [hfin.encard_eq_coe_toFinset_card] at htn
        exact_mod_cast htn
      · rintro ⟨⟨F, hF⟩, h⟩
        rw [← hF, ← encard_coe_eq_coe_finsetCard]
        exact encard_mono fun k hk => h ⟨k, hk⟩
    rw [heq]
    exact MeasurableSet.iUnion fun F => MeasurableSet.iInter fun k => hS k.1
  cases j with
  | zero =>
      have heq : {ω | (S ω).encard = (0 : ℕ∞)} =
          {ω | ¬(1 : ℕ∞) ≤ (S ω).encard} := by
        ext ω
        change (S ω).encard = 0 ↔ ¬(1 : ℕ∞) ≤ (S ω).encard
        rw [encard_eq_zero]
        constructor
        · intro h
          rw [h]
          simp
        · intro h
          apply not_nonempty_iff_eq_empty.mp
          intro hne
          have hpos : 0 < (S ω).encard := encard_pos.mpr hne
          have hone : (1 : ℕ∞) ≤ (S ω).encard :=
            (ENat.add_one_le_iff (m := (0 : ℕ∞)) (by simp)).mpr (by simpa using hpos)
          exact h hone
      change MeasurableSet {ω | (S ω).encard = (0 : ℕ∞)}
      rw [heq]
      exact (hle 1).compl
  | succ j =>
      have heq : {ω | (S ω).encard = j.succ} =
          {ω | (j.succ : ℕ∞) ≤ (S ω).encard} \
            {ω | ((j.succ + 1 : ℕ) : ℕ∞) ≤ (S ω).encard} := by
        ext ω
        change (S ω).encard = (j.succ : ℕ∞) ↔
          (j.succ : ℕ∞) ≤ (S ω).encard ∧ ¬((j.succ + 1 : ℕ) : ℕ∞) ≤ (S ω).encard
        constructor
        · intro h
          rw [h]
          constructor
          · exact le_rfl
          · exact not_le_of_gt (by exact_mod_cast Nat.lt_succ_self j.succ)
        · rintro ⟨hlo, hhi⟩
          apply le_antisymm ?_ hlo
          apply le_of_not_gt
          intro hgt
          apply hhi
          have hs := (ENat.add_one_le_iff (m := (j.succ : ℕ∞)) (by simp)).mpr hgt
          simpa only [Nat.cast_add, Nat.cast_one] using hs
      rw [heq]
      exact (hle j.succ).diff (hle (j.succ + 1))

private theorem measurableSet_predecessorIndices {Ω : Type*} [MeasurableSpace Ω]
    {Z : Ω → ℝ≥0 → ℝ} (hZ : ∀ ω, IsCadlag (Z ω))
    (hmeas : ∀ t, Measurable fun ω => Z ω t) (j : ℕ) :
    MeasurableSet {p : Ω × ℝ≥0 | (predecessorIndices (Z p.1) p.2).encard = j} := by
  have hdrop : Measurable fun p : Ω × ℝ≥0 => drop (Z p.1) p.2 :=
    (measurable_leftLim hZ hmeas).sub (measurable_eval hZ hmeas)
  have hmem (m : ℕ) : MeasurableSet {p : Ω × ℝ≥0 | m ∈ predecessorIndices (Z p.1) p.2} := by
    have hfinite : MeasurableSet {p : Ω × ℝ≥0 | dropTimeCover (Z p.1) m ≠ ⊤} :=
      (((measurable_dropTimeCover hZ hmeas m).comp measurable_fst)
        (measurableSet_singleton ⊤)).compl
    have hfirst : MeasurableSet {p : Ω × ℝ≥0 | IsFirstCover (Z p.1) m} :=
      measurable_fst (measurableSet_isFirstCover hZ hmeas m)
    have hsize : Measurable fun p : Ω × ℝ≥0 => dropSizeCover (Z p.1) m :=
      (measurable_dropSizeCover hZ hmeas m).comp measurable_fst
    have htime : Measurable fun p : Ω × ℝ≥0 => dropTime (Z p.1) m :=
      (measurable_dropTime hZ hmeas m).comp measurable_fst
    have hrel : MeasurableSet {p : Ω × ℝ≥0 |
        drop (Z p.1) p.2 < dropSizeCover (Z p.1) m ∨
          (dropSizeCover (Z p.1) m = drop (Z p.1) p.2 ∧ dropTime (Z p.1) m < p.2)} :=
      (measurableSet_lt hdrop hsize).union
        ((measurableSet_eq_fun hsize hdrop).inter (measurableSet_lt
          (NNReal.continuous_coe.measurable.comp htime)
          (NNReal.continuous_coe.measurable.comp measurable_snd)))
    exact hfinite.inter (hfirst.inter hrel)
  exact measurableSet_encard_eq_nat hmem j

private theorem measurableSet_isRankedJump_cover {Ω : Type*} [MeasurableSpace Ω]
    {Z : Ω → ℝ≥0 → ℝ} (hZ : ∀ ω, IsCadlag (Z ω))
    (hmeas : ∀ t, Measurable fun ω => Z ω t) (n j : ℕ) :
    MeasurableSet {ω | IsRankedJump (Z ω) j (dropTime (Z ω) n)} := by
  have hpos : MeasurableSet {ω | 0 < dropSizeCover (Z ω) n} :=
    measurableSet_lt measurable_const (measurable_dropSizeCover hZ hmeas n)
  have hcard : MeasurableSet {ω | (predecessorIndices (Z ω) (dropTime (Z ω) n)).encard = j} :=
    (measurable_id.prodMk (measurable_dropTime hZ hmeas n))
      (measurableSet_predecessorIndices hZ hmeas j)
  have heq : {ω | IsRankedJump (Z ω) j (dropTime (Z ω) n)} =
      {ω | 0 < dropSizeCover (Z ω) n} ∩
        {ω | (predecessorIndices (Z ω) (dropTime (Z ω) n)).encard = j} := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff]
    constructor
    · intro h
      exact ⟨h.1, (isRankedJump_iff_encard_predecessorIndices (hZ ω) h.1 j).mp h⟩
    · rintro ⟨hp, hc⟩
      exact (isRankedJump_iff_encard_predecessorIndices (hZ ω) hp j).mpr hc
  rw [heq]
  exact hpos.inter hcard

/-- Ranked jump times are measurable, with no no-ties assumption and with sample-dependent
absorption horizons. -/
theorem measurable_jumpTime {Ω : Type*} [MeasurableSpace Ω] {Z : Ω → ℝ≥0 → ℝ}
    (hZ : ∀ ω, IsCadlag (Z ω)) (hmeas : ∀ t, Measurable fun ω => Z ω t)
    (habs : ∀ ω, ∃ T : ℝ≥0, ∀ t ≥ T, Z ω t = 0) (j : ℕ) :
    Measurable fun ω => jumpTime (Z ω) j := by
  apply measurable_of_Iic
  intro z
  induction z using ENNReal.recTopCoe with
  | top => simp
  | coe S =>
      change MeasurableSet {ω | jumpTime (Z ω) j ≤ (S : ℝ≥0∞)}
      have heq : {ω | jumpTime (Z ω) j ≤ (S : ℝ≥0∞)} = ⋃ n : ℕ,
          {ω | dropTimeCover (Z ω) n ≤ (S : ℝ≥0∞) ∧
            IsRankedJump (Z ω) j (dropTime (Z ω) n)} := by
        ext ω
        simp only [mem_ofPred_eq, mem_iUnion]
        constructor
        · intro h
          by_cases hr : ∃ r, IsRankedJump (Z ω) j r
          · obtain ⟨r, hr⟩ := hr
            obtain ⟨T, hT⟩ := habs ω
            have htime := jumpTime_of_isRankedJump (hZ ω) hT hr
            rw [htime] at h
            have hrS : r ≤ S := by exact_mod_cast h
            obtain ⟨n, hn⟩ := dropTimeCover_spec (hZ ω) hr.1
            refine ⟨n, ?_, ?_⟩
            · rw [hn]
              exact_mod_cast hrS
            · have htn : dropTime (Z ω) n = r := by
                change (dropTimeCover (Z ω) n).toNNReal = r
                rw [hn, ENNReal.toNNReal_coe]
              rwa [htn]
          · simp [jumpTime, not_exists.mp hr] at h
        · rintro ⟨n, hn, hr⟩
          have hfinite : dropTimeCover (Z ω) n ≠ ⊤ := by
            intro htop
            have hzero : dropTime (Z ω) n = 0 := by simp [dropTime, htop]
            rw [hzero] at hr
            have hpos := hr.1
            simp [drop, leftLim_eq_of_isBot (a := (0 : ℝ≥0)) isBot_zero] at hpos
          have hco : ((dropTime (Z ω) n : ℝ≥0) : ℝ≥0∞) = dropTimeCover (Z ω) n :=
            ENNReal.coe_toNNReal hfinite
          rw [← hco] at hn
          rw [jumpTime]
          apply (iInf_le_of_le (dropTime (Z ω) n) (iInf_le_of_le hr le_rfl)).trans hn
      rw [heq]
      exact MeasurableSet.iUnion fun n =>
        (measurableSet_le (measurable_dropTimeCover hZ hmeas n) measurable_const).inter
          (measurableSet_isRankedJump_cover hZ hmeas n j)

end PlanarMapsGrowthFragmentations.CellLaw.Time
