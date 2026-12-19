/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.CellLawJumps

/-!
# Measurable counts of downward jumps on compact time intervals

Recursive first-drop times enumerate the jumps larger than a fixed positive threshold. Their
thresholds are exactly the cardinal thresholds of the set of drop times on a compact interval.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.CellLaw.Counts

open CellLaw.Jumps

/-- Number of drops larger than `a` at times at most `T`. -/
noncomputable def dropCount (f : ℝ≥0 → ℝ) (a : ℝ) (T : ℝ≥0) : ℕ∞ :=
  {t : ℝ≥0 | t ≤ T ∧ a < drop f t}.encard

/-- Successive times of drops larger than `a`. -/
noncomputable def nthDropTime (f : ℝ≥0 → ℝ) (a : ℝ) : ℕ → ℝ≥0∞
  | 0 => firstDropAbove 0 a f
  | n + 1 =>
    if nthDropTime f a n = ⊤ then ⊤
    else firstDropAbove (nthDropTime f a n).toNNReal a f

private lemma drop_zero (f : ℝ≥0 → ℝ) : drop f 0 = 0 := by
  simp [drop, leftLim_eq_of_isBot (a := (0 : ℝ≥0)) isBot_zero]

private lemma monotone_dropCount (f : ℝ≥0 → ℝ) (a : ℝ) {S T : ℝ≥0} (hST : S ≤ T) :
    dropCount f a S ≤ dropCount f a T := by
  apply encard_mono
  intro t ht
  exact ⟨ht.1.trans hST, ht.2⟩

private lemma dropCount_first {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {a : ℝ} (ha : 0 < a)
    {s : ℝ≥0} (hs : firstDropAbove 0 a f = s) : dropCount f a s = 1 := by
  obtain ⟨h0s, hdrop, hmin⟩ := firstDropAbove_attained hf 0 ha hs
  have hset : {t : ℝ≥0 | t ≤ s ∧ a < drop f t} = {s} := by
    ext t
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hts, ht⟩
      have ht0 : 0 < t := by
        apply pos_iff_ne_zero.mpr
        intro h
        subst t
        rw [drop_zero] at ht
        exact (not_lt_of_ge ha.le) ht
      exact le_antisymm hts (hmin t ht0 ht)
    · rintro rfl
      exact ⟨le_rfl, hdrop⟩
  simp [dropCount, hset]

private lemma dropCount_nthDropTime {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {a : ℝ}
    (ha : 0 < a) (n : ℕ) {s : ℝ≥0} (hs : nthDropTime f a n = (s : ℝ≥0∞)) :
    dropCount f a s = (n + 1 : ℕ) := by
  induction n generalizing s with
  | zero => exact dropCount_first hf ha hs
  | succ n ih =>
      have hn : nthDropTime f a n ≠ ⊤ := by
        intro htop
        simp [nthDropTime, htop] at hs
      let q := (nthDropTime f a n).toNNReal
      have hq : nthDropTime f a n = (q : ℝ≥0∞) := (ENNReal.coe_toNNReal hn).symm
      have hqCount : dropCount f a q = (n + 1 : ℕ) := ih hq
      have hfirst : firstDropAbove q a f = s := by
        simpa only [nthDropTime, hn, ↓reduceIte] using hs
      obtain ⟨hqs, hdrop, hmin⟩ := firstDropAbove_attained hf q ha hfirst
      have hset : {t : ℝ≥0 | t ≤ s ∧ a < drop f t} =
          insert s {t : ℝ≥0 | t ≤ q ∧ a < drop f t} := by
        ext t
        simp only [mem_ofPred_eq, mem_insert_iff]
        constructor
        · rintro ⟨hts, ht⟩
          by_cases htq : t ≤ q
          · exact Or.inr ⟨htq, ht⟩
          · have hqt : q < t := lt_of_not_ge htq
            have hst : s ≤ t := hmin t hqt ht
            exact Or.inl (le_antisymm hts hst)
        · rintro (rfl | ⟨htq, ht⟩)
          · exact ⟨le_rfl, hdrop⟩
          · exact ⟨htq.trans hqs.le, ht⟩
      have hsnot : s ∉ {t : ℝ≥0 | t ≤ q ∧ a < drop f t} := by
        intro hs'
        exact (not_le_of_gt hqs) hs'.1
      rw [dropCount, hset, encard_insert_of_notMem hsnot]
      change dropCount f a q + 1 = ((n.succ + 1 : ℕ) : ℕ∞)
      rw [hqCount]
      norm_num [Nat.cast_add, add_assoc]

/-- The recursive drop time is at most `T` exactly when at least `n + 1` drops occur by `T`. -/
theorem nthDropTime_le_iff_lt_dropCount {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {a : ℝ}
    (ha : 0 < a) (T : ℝ≥0) (n : ℕ) :
    nthDropTime f a n ≤ (T : ℝ≥0∞) ↔ (n : ℕ∞) < dropCount f a T := by
  induction n generalizing T with
  | zero =>
      constructor
      · intro h
        have hs : nthDropTime f a 0 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top h
        let s := (nthDropTime f a 0).toNNReal
        have hseq : nthDropTime f a 0 = (s : ℝ≥0∞) := (ENNReal.coe_toNNReal hs).symm
        have hsT : s ≤ T := by exact_mod_cast (hseq ▸ h)
        have hle := monotone_dropCount f a hsT
        rw [dropCount_nthDropTime hf ha 0 hseq] at hle
        exact zero_lt_one.trans_le hle
      · intro h
        obtain ⟨t, htT, ht⟩ := nonempty_of_encard_ne_zero (ne_of_gt h)
        have ht0 : 0 < t := by
          apply pos_iff_ne_zero.mpr
          intro htz
          subst t
          rw [drop_zero] at ht
          exact (not_lt_of_ge ha.le) ht
        exact (firstDropAbove_le_of_mem (f := f) (q := 0) ⟨ht0, ht⟩).trans
          (by exact_mod_cast htT)
  | succ n ih =>
      constructor
      · intro h
        have hs : nthDropTime f a n.succ ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.coe_ne_top h
        let s := (nthDropTime f a n.succ).toNNReal
        have hseq : nthDropTime f a n.succ = (s : ℝ≥0∞) := (ENNReal.coe_toNNReal hs).symm
        have hsT : s ≤ T := by exact_mod_cast (hseq ▸ h)
        have hc := dropCount_nthDropTime hf ha n.succ hseq
        have hle := monotone_dropCount f a hsT
        rw [hc] at hle
        exact (show ((n + 1 : ℕ) : ℕ∞) < ((n.succ + 1 : ℕ) : ℕ∞) by
          exact_mod_cast Nat.lt_succ_self (n + 1)).trans_le hle
      · intro h
        have hprev : (n : ℕ∞) < dropCount f a T := by
          have hle : (n : ℕ∞) ≤ n.succ := by exact_mod_cast n.le_succ
          exact hle.trans_lt h
        have hnT : nthDropTime f a n ≤ (T : ℝ≥0∞) := (ih T).mpr hprev
        have hn : nthDropTime f a n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hnT
        let q := (nthDropTime f a n).toNNReal
        have hq : nthDropTime f a n = (q : ℝ≥0∞) := (ENNReal.coe_toNNReal hn).symm
        have hqT : q ≤ T := by exact_mod_cast (hq ▸ hnT)
        have hqCount : dropCount f a q = (n + 1 : ℕ) :=
          dropCount_nthDropTime hf ha n hq
        have hafter : ∃ t : ℝ≥0, q < t ∧ t ≤ T ∧ a < drop f t := by
          by_contra hnone
          have hbound : ∀ t : ℝ≥0, t ≤ T → a < drop f t → t ≤ q := by
            intro t htT ht
            by_contra htq
            exact hnone ⟨t, lt_of_not_ge htq, htT, ht⟩
          have hset : {t : ℝ≥0 | t ≤ T ∧ a < drop f t} =
              {t : ℝ≥0 | t ≤ q ∧ a < drop f t} := by
            ext t
            simp only [mem_ofPred_eq]
            constructor
            · rintro ⟨htT, ht⟩
              exact ⟨hbound t htT ht, ht⟩
            · rintro ⟨htq, ht⟩
              exact ⟨htq.trans hqT, ht⟩
          change dropCount f a q = (n + 1 : ℕ) at hqCount
          have hc : dropCount f a q = dropCount f a T := by
            simp only [dropCount, hset]
          rw [← hc, hqCount] at h
          simp at h
        obtain ⟨t, hqt, htT, ht⟩ := hafter
        have hle : firstDropAbove q a f ≤ (t : ℝ≥0∞) :=
          firstDropAbove_le_of_mem ⟨hqt, ht⟩
        have hnext : nthDropTime f a n.succ = firstDropAbove q a f := by
          simp only [nthDropTime, hn, ↓reduceIte]
          rfl
        rw [hnext]
        exact hle.trans (by exact_mod_cast htT)

/-- The successive drop times are measurable. -/
theorem measurable_nthDropTime {Ω : Type*} [MeasurableSpace Ω] {Z : Ω → ℝ≥0 → ℝ}
    (hZ : ∀ ω, IsCadlag (Z ω)) (hmeas : ∀ t, Measurable fun ω => Z ω t)
    {a : ℝ} (ha : 0 < a) (n : ℕ) : Measurable fun ω => nthDropTime (Z ω) a n := by
  induction n with
  | zero =>
      change Measurable ((fun p : Ω × ℝ≥0 => firstDropAbove p.2 a (Z p.1)) ∘
        (fun ω : Ω => (ω, 0)))
      exact (measurable_firstDropAbove hZ hmeas ha).comp
        (measurable_id.prodMk measurable_const)
  | succ n ih =>
      have htime : Measurable fun ω => (nthDropTime (Z ω) a n).toNNReal :=
        ENNReal.measurable_toNNReal.comp ih
      have hnext : Measurable fun ω => firstDropAbove (nthDropTime (Z ω) a n).toNNReal a (Z ω) := by
        change Measurable ((fun p : Ω × ℝ≥0 => firstDropAbove p.2 a (Z p.1)) ∘
          (fun ω => (ω, (nthDropTime (Z ω) a n).toNNReal)))
        exact (measurable_firstDropAbove hZ hmeas ha).comp (measurable_id.prodMk htime)
      have hset : MeasurableSet {ω | nthDropTime (Z ω) a n = ⊤} :=
        ih (measurableSet_singleton ⊤)
      have hif : Measurable fun ω =>
          if nthDropTime (Z ω) a n = ⊤ then ⊤
          else firstDropAbove (nthDropTime (Z ω) a n).toNNReal a (Z ω) :=
        Measurable.ite hset measurable_const hnext
      simpa only [nthDropTime] using hif

/-- The number of drops larger than a positive threshold on `[0, T]` is measurable. -/
theorem measurable_dropCount {Ω : Type*} [MeasurableSpace Ω] {Z : Ω → ℝ≥0 → ℝ}
    (hZ : ∀ ω, IsCadlag (Z ω)) (hmeas : ∀ t, Measurable fun ω => Z ω t)
    (T : ℝ≥0) {a : ℝ} (ha : 0 < a) : Measurable fun ω => dropCount (Z ω) a T := by
  have hlt (n : ℕ) : MeasurableSet {ω | (n : ℕ∞) < dropCount (Z ω) a T} := by
    have heq : {ω | (n : ℕ∞) < dropCount (Z ω) a T} =
        {ω | nthDropTime (Z ω) a n ≤ (T : ℝ≥0∞)} := by
      ext ω
      exact (nthDropTime_le_iff_lt_dropCount (hZ ω) ha T n).symm
    rw [heq]
    exact measurableSet_le (measurable_nthDropTime hZ hmeas ha n) measurable_const
  rw [ENat.measurable_iff]
  intro n
  cases n with
  | zero =>
      have heq : {ω | dropCount (Z ω) a T = (0 : ℕ∞)} =
          {ω | ¬(0 : ℕ∞) < dropCount (Z ω) a T} := by
        ext ω
        simp
      change MeasurableSet ((fun ω => dropCount (Z ω) a T) ⁻¹' {0})
      rw [show ((fun ω => dropCount (Z ω) a T) ⁻¹' {0}) =
        {ω | dropCount (Z ω) a T = (0 : ℕ∞)} by rfl, heq]
      exact (hlt 0).compl
  | succ n =>
      have heq : {ω | dropCount (Z ω) a T = ((n + 1 : ℕ) : ℕ∞)} =
          {ω | (n : ℕ∞) < dropCount (Z ω) a T} \
            {ω | ((n + 1 : ℕ) : ℕ∞) < dropCount (Z ω) a T} := by
        ext ω
        change dropCount (Z ω) a T = ((n + 1 : ℕ) : ℕ∞) ↔
          ((n : ℕ∞) < dropCount (Z ω) a T ∧
            ¬((n + 1 : ℕ) : ℕ∞) < dropCount (Z ω) a T)
        constructor
        · intro h
          rw [h]
          constructor
          · exact_mod_cast Nat.lt_succ_self n
          · simp
        · rintro ⟨hlow, hhigh⟩
          apply le_antisymm (le_of_not_gt hhigh)
          have hsucc : (n : ℕ∞) + 1 ≤ dropCount (Z ω) a T :=
            (ENat.add_one_le_iff (m := (n : ℕ∞)) (by simp)).mpr hlow
          simpa only [Nat.cast_add, Nat.cast_one] using hsucc
      change MeasurableSet ((fun ω => dropCount (Z ω) a T) ⁻¹' {↑(n + 1)})
      rw [show ((fun ω => dropCount (Z ω) a T) ⁻¹' {↑(n + 1)}) =
        {ω | dropCount (Z ω) a T = ((n + 1 : ℕ) : ℕ∞)} by rfl, heq]
      exact (hlt n).diff (hlt (n + 1))

private theorem lt_dropCount_iff_exists_rat {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    (T : ℝ≥0) {a : ℝ} (ha : 0 < a) (j : ℕ) :
    (j : ℕ∞) < dropCount f a T ↔ ∃ b : ℚ, a < (b : ℝ) ∧ 0 < (b : ℝ) ∧
      (j : ℕ∞) < dropCount f (b : ℝ) T := by
  constructor
  · intro hj
    let S := {t : ℝ≥0 | t ≤ T ∧ a < drop f t}
    have hj0 : (0 : ℕ∞) ≤ (j : ℕ∞) := by exact_mod_cast Nat.zero_le j
    have hpos : 0 < dropCount f a T := hj0.trans_lt hj
    have hS : S.Nonempty := nonempty_of_encard_ne_zero hpos.ne'
    have hfin : S.Finite := (BGW.Skorokhod.finite_setOf_jump_gt_cadlag hf ha T).subset (by
      intro t ht
      refine ⟨ht.1, ?_⟩
      have hdrop : a < leftLim f t - f t := ht.2
      change a < |f t - leftLim f t|
      have hsign : f t < leftLim f t := by linarith [ha.trans hdrop]
      rw [abs_of_neg (sub_neg.mpr hsign)]
      simpa only [neg_sub] using hdrop)
    obtain ⟨m, hmS, hmmin⟩ := Set.exists_min_image S (drop f) hfin hS
    obtain ⟨b, hab, hbm⟩ := exists_rat_btwn hmS.2
    have hb : 0 < (b : ℝ) := ha.trans hab
    refine ⟨b, hab, hb, hj.trans_le (encard_mono ?_)⟩
    intro t ht
    exact ⟨ht.1, hbm.trans_le (hmmin t ht)⟩
  · rintro ⟨b, hab, -, hj⟩
    exact hj.trans_le (encard_mono (fun _ ht => ⟨ht.1, hab.trans ht.2⟩))

/-- The event that more than `j` drops exceed a threshold is jointly measurable in the sample and
the threshold, restricted to positive thresholds. -/
theorem measurableSet_pos_and_lt_dropCount {Ω : Type*} [MeasurableSpace Ω]
    {Z : Ω → ℝ≥0 → ℝ} (hZ : ∀ ω, IsCadlag (Z ω))
    (hmeas : ∀ t, Measurable fun ω => Z ω t) (T : ℝ≥0) (j : ℕ) :
    MeasurableSet {p : Ω × ℝ | 0 < p.2 ∧ (j : ℕ∞) < dropCount (Z p.1) p.2 T} := by
  have hset : {p : Ω × ℝ | 0 < p.2 ∧ (j : ℕ∞) < dropCount (Z p.1) p.2 T} =
      ⋃ b : ℚ, {p : Ω × ℝ | 0 < p.2 ∧ p.2 < (b : ℝ)} ∩
        {p : Ω × ℝ | (j : ℕ∞) < dropCount (Z p.1) (b : ℝ) T} := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨ha, hj⟩
      obtain ⟨b, hab, hb, hj⟩ := (lt_dropCount_iff_exists_rat (hZ p.1) T ha j).mp hj
      exact ⟨b, ⟨ha, hab⟩, hj⟩
    · rintro ⟨b, ⟨hp, hab⟩, hj⟩
      exact ⟨hp, (lt_dropCount_iff_exists_rat (hZ p.1) T hp j).mpr
        ⟨b, hab, hp.trans hab, hj⟩⟩
  rw [hset]
  apply MeasurableSet.iUnion
  intro b
  by_cases hb : 0 < (b : ℝ)
  · apply MeasurableSet.inter
    · exact (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const)
    · exact ((measurable_dropCount hZ hmeas T hb).comp measurable_fst)
        MeasurableSet.of_discrete
  · have hempty : {p : Ω × ℝ | 0 < p.2 ∧ p.2 < (b : ℝ)} ∩
        {p : Ω × ℝ | (j : ℕ∞) < dropCount (Z p.1) (b : ℝ) T} = ∅ := by
      ext p
      simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h => hb (h.1.1.trans h.1.2)
    exact MeasurableSet.empty.congr hempty.symm

end PlanarMapsGrowthFragmentations.CellLaw.Counts
