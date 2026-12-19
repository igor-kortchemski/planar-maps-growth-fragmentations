/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.CellMeasurable
public import BGW.Skorokhod.JumpDetection
public import Mathlib.Data.NNRat.Encodable
public import Mathlib.Data.Rat.Encodable

/-!
# Measurability of thresholded drop times

A signed version of the BGW first-jump detection argument gives measurable first-passage times
for the downward jumps of a càdlàg path.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.CellLaw.Jumps

open BGW.Probability

/-- First time strictly after `q` at which the downward jump is larger than `a`. -/
noncomputable def firstDropAbove (q : ℝ≥0) (a : ℝ) (f : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  ⨅ t ∈ {t : ℝ≥0 | q < t ∧ a < drop f t}, (t : ℝ≥0∞)

theorem firstDropAbove_le_of_mem {f : ℝ≥0 → ℝ} {q t : ℝ≥0} {a : ℝ}
    (ht : q < t ∧ a < drop f t) : firstDropAbove q a f ≤ (t : ℝ≥0∞) :=
  iInf_le_of_le t (iInf_le_of_le ht le_rfl)

private theorem exists_min_drop {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {q : ℝ≥0} {a : ℝ}
    (ha : 0 < a) (hne : {t : ℝ≥0 | q < t ∧ a < drop f t}.Nonempty) :
    ∃ r, q < r ∧ a < drop f r ∧ ∀ t, q < t → a < drop f t → r ≤ t := by
  obtain ⟨t₀, ht₀⟩ := hne
  let A := {t : ℝ≥0 | q < t ∧ a < drop f t} ∩ Iic t₀
  have hAfin : A.Finite :=
    (BGW.Skorokhod.finite_setOf_jump_gt_cadlag hf ha t₀).subset (by
      intro t ht
      have htT := ht.2
      have hdrop := ht.1.2
      refine ⟨htT, ?_⟩
      change a < leftLim f t - f t at hdrop
      change a < |f t - leftLim f t|
      have hsign : f t < leftLim f t := by linarith [ha.trans hdrop]
      rw [abs_of_neg (sub_neg.mpr hsign)]
      simpa only [neg_sub] using hdrop)
  obtain ⟨r, hrA, hrmin⟩ := Set.exists_min_image A id hAfin ⟨t₀, ht₀, le_rfl⟩
  have hr_lower (t : ℝ≥0) (ht : q < t ∧ a < drop f t) : r ≤ t := by
    by_cases htt : t ≤ t₀
    · exact hrmin t ⟨ht, htt⟩
    · exact hrA.2.trans (not_le.1 htt).le
  exact ⟨r, hrA.1.1, hrA.1.2, fun t hqt hj => hr_lower t ⟨hqt, hj⟩⟩

private theorem firstDropAbove_eq_min {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {q : ℝ≥0} {a : ℝ}
    (ha : 0 < a) (hne : {t : ℝ≥0 | q < t ∧ a < drop f t}.Nonempty) :
    ∃ r : ℝ≥0, firstDropAbove q a f = (r : ℝ≥0∞) ∧ q < r ∧ a < drop f r ∧
      ∀ t, q < t → a < drop f t → r ≤ t := by
  obtain ⟨r, hqr, hrj, hrmin⟩ := exists_min_drop hf ha hne
  refine ⟨r, ?_, hqr, hrj, hrmin⟩
  apply le_antisymm
  · exact firstDropAbove_le_of_mem ⟨hqr, hrj⟩
  · apply le_iInf
    intro t
    apply le_iInf
    intro ht
    exact_mod_cast hrmin t ht.1 ht.2

/-- A finite first-drop time is attained and minimal. -/
theorem firstDropAbove_attained {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (q : ℝ≥0) {a : ℝ}
    (ha : 0 < a) {s : ℝ≥0} (hs : firstDropAbove q a f = s) :
    q < s ∧ a < drop f s ∧ ∀ t, q < t → a < drop f t → s ≤ t := by
  have hne : {t : ℝ≥0 | q < t ∧ a < drop f t}.Nonempty := by
    by_contra h
    have hS : {t : ℝ≥0 | q < t ∧ a < drop f t} = ∅ := not_nonempty_iff_eq_empty.1 h
    have htop : firstDropAbove q a f = ⊤ := by simp [firstDropAbove, hS]
    rw [hs] at htop
    exact ENNReal.coe_ne_top htop
  obtain ⟨r, hr, hqr, hrj, hrmin⟩ := firstDropAbove_eq_min hf ha hne
  have hsr : s = r := ENNReal.coe_injective (hs.symm.trans hr)
  subst r
  exact ⟨hqr, hrj, hrmin⟩

private lemma not_tendsto_zero_of_le_neg {u : ℕ → ℝ} {a : ℝ}
    (hu : Tendsto u atTop (𝓝 0)) (ha : 0 < a) (hl : ∀ n, u n ≤ -a) : False := by
  have hev : ∀ᶠ n in atTop, -a < u n := (tendsto_order.1 hu).1 (-a) (neg_lt_zero.mpr ha)
  obtain ⟨n, hn⟩ := hev.exists
  exact (not_lt_of_ge (hl n)) hn

/-- Rational characterization of the strict sublevel sets of a first-drop time. -/
theorem firstDropAbove_lt_iff {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (q : ℚ≥0) {a : ℚ}
    (ha : 0 < a) (t : ℝ≥0) :
    firstDropAbove (q : ℝ≥0) (a : ℝ) f < (t : ℝ≥0∞) ↔
      ∃ a' : ℚ, a < a' ∧ ∀ n : ℕ, ∃ r s : ℚ≥0,
        q < r ∧ r < s ∧ (s : ℝ≥0) < t ∧ ((s : ℝ) - r < 1 / (n + 1)) ∧
          (a' : ℝ) ≤ f (r : ℝ≥0) - f (s : ℝ≥0) := by
  classical
  constructor
  · intro h
    rw [firstDropAbove, iInf_lt_iff] at h
    obtain ⟨s, h⟩ := h
    rw [iInf_lt_iff] at h
    obtain ⟨hs, hst⟩ := h
    have hst' : s < t := by exact_mod_cast hst
    obtain ⟨a', haa', ha'J⟩ := exists_rat_btwn hs.2
    refine ⟨a', by exact_mod_cast haa', fun n => ?_⟩
    let η := (drop f s - (a' : ℝ)) / 3
    let δ := (1 : ℝ) / (n + 1) / 2
    have hη : 0 < η := by dsimp [η]; positivity
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hevL : ∀ᶠ r in 𝓝[<] s,
        dist (f r) (leftLim f s) < η ∧ dist r s < δ :=
      (Metric.tendsto_nhds.1 (hf.tendsto_nhdsLT_leftLim s) η hη).and
        (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s hδ))
    have hevR : ∀ᶠ r in 𝓝[>] s, dist (f r) (f s) < η ∧ dist r s < δ :=
      (Metric.tendsto_nhds.1 (hf.isRightContinuous s).tendsto η hη).and
        (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s hδ))
    obtain ⟨u, hus, hu⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hs.1).1 hevL
    obtain ⟨v, hsv, hv⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hevR
    obtain ⟨r, hmaxr, hrs⟩ := exists_nnrat_btwn (max_lt hs.1 hus)
    obtain ⟨s', hss', hs'min⟩ := exists_nnrat_btwn (lt_min hsv hst')
    have hqr : (q : ℝ≥0) < (r : ℝ≥0) := (le_max_left _ _).trans_lt hmaxr
    have hur : u < (r : ℝ≥0) := (le_max_right _ _).trans_lt hmaxr
    have hrs' : (r : ℝ≥0) < (s' : ℝ≥0) := hrs.trans hss'
    have hs't : (s' : ℝ≥0) < t := hs'min.trans_le (min_le_right _ _)
    have hrL := (hu ⟨hur, hrs⟩).1
    have hs'R := (hv ⟨hss', hs'min.trans_le (min_le_left _ _)⟩).1
    have hrT := (hu ⟨hur, hrs⟩).2
    have hs'T := (hv ⟨hss', hs'min.trans_le (min_le_left _ _)⟩).2
    rw [NNReal.dist_eq, abs_of_neg (sub_neg.2
      (show ((r : ℝ≥0) : ℝ) < (s : ℝ) by exact_mod_cast hrs))] at hrT
    rw [NNReal.dist_eq, abs_of_pos (sub_pos.2
      (show (s : ℝ) < ((s' : ℝ≥0) : ℝ) by exact_mod_cast hss'))] at hs'T
    have hwidth : ((s' : ℝ≥0) : ℝ) - ((r : ℝ≥0) : ℝ) < 1 / (n + 1) := by
      dsimp [δ] at hrT hs'T
      linarith
    have hjump : (a' : ℝ) ≤ f (r : ℝ≥0) - f (s' : ℝ≥0) := by
      rw [Real.dist_eq] at hrL hs'R
      rw [abs_sub_comm (f (s' : ℝ≥0)) (f s)] at hs'R
      dsimp [η, drop] at hrL hs'R
      dsimp [drop] at ha'J
      have hrL' := (abs_lt.mp hrL).1
      have hs'R' := (abs_lt.mp hs'R).1
      linarith
    exact ⟨r, s', by exact_mod_cast hqr, by exact_mod_cast hrs', hs't, hwidth, hjump⟩
  · rintro ⟨a', haa', h⟩
    choose r s hqr hrs hst hwidth hdiff using h
    let A : ℕ → ℝ≥0 := fun n => r n
    let B : ℕ → ℝ≥0 := fun n => s n
    have hQA (n : ℕ) : (q : ℝ≥0) < A n := by
      change (q : ℝ≥0) < (r n : ℝ≥0)
      exact_mod_cast hqr n
    have hAB (n : ℕ) : A n < B n := by
      change (r n : ℝ≥0) < (s n : ℝ≥0)
      exact_mod_cast hrs n
    have hBT (n : ℕ) : B n < t := hst n
    have hwidth' (n : ℕ) : ((B n : ℝ) - (A n : ℝ)) < 1 / (n + 1) := by
      exact_mod_cast hwidth n
    have hdiff' (n : ℕ) : (a' : ℝ) ≤ f (A n) - f (B n) := hdiff n
    have ha'0 : (0 : ℝ) < (a' : ℝ) := by
      have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
      exact ha0.trans (by exact_mod_cast haa')
    have hgap : Tendsto (fun n => (B n : ℝ) - (A n : ℝ)) atTop (𝓝 0) := by
      apply squeeze_zero (fun n => sub_nonneg.2 (by exact_mod_cast (hAB n).le))
        (fun n => (hwidth' n).le)
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨⟨c, d⟩, -, φ, hφ, hlim⟩ :=
      (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
        (x := fun n => (A n, B n)) (fun n =>
          ⟨⟨bot_le, (hAB n).trans (hBT n) |>.le⟩, ⟨bot_le, (hBT n).le⟩⟩)
    rw [nhds_prod_eq] at hlim
    have hA : Tendsto (A ∘ φ) atTop (𝓝 c) := hlim.fst
    have hB : Tendsto (B ∘ φ) atTop (𝓝 d) := hlim.snd
    have hAR : Tendsto (fun n => ((A (φ n) : ℝ≥0) : ℝ)) atTop (𝓝 (c : ℝ)) := by
      simpa [Function.comp_def] using NNReal.tendsto_coe.2 hA
    have hBR : Tendsto (fun n => ((B (φ n) : ℝ≥0) : ℝ)) atTop (𝓝 (d : ℝ)) := by
      simpa [Function.comp_def] using NNReal.tendsto_coe.2 hB
    have hgapφ := hgap.comp hφ.tendsto_atTop
    have hcd : d = c := by
      have hz : (d : ℝ) - (c : ℝ) = 0 := tendsto_nhds_unique (hBR.sub hAR) hgapφ
      exact_mod_cast sub_eq_zero.1 hz
    subst d
    have hqc : (q : ℝ≥0) ≤ c := ge_of_tendsto' hA (fun n => (hQA (φ n)).le)
    have hct : c ≤ t := le_of_tendsto' hB (fun n => (hBT (φ n)).le)
    have hcontra {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
        (hl : ∀ n, u n ≤ -(a' : ℝ)) : False :=
      not_tendsto_zero_of_le_neg hu ha'0 hl
    have hqclt : (q : ℝ≥0) < c := by
      apply lt_of_le_of_ne hqc
      intro hEq
      have hcq : c = (q : ℝ≥0) := hEq.symm
      have hA' : Tendsto (A ∘ φ) atTop (𝓝[>] c) :=
        tendsto_nhdsWithin_iff.2 ⟨hA, Eventually.of_forall (fun n => hcq ▸ hQA (φ n))⟩
      have hB' : Tendsto (B ∘ φ) atTop (𝓝[>] c) :=
        tendsto_nhdsWithin_iff.2 ⟨hB, Eventually.of_forall (fun n =>
          hcq ▸ ((hQA (φ n)).trans (hAB (φ n))))⟩
      have hz := ((hf.isRightContinuous c).tendsto.comp hB').sub
        ((hf.isRightContinuous c).tendsto.comp hA')
      exact hcontra (by simpa using hz) (fun n => by linarith [hdiff' (φ n)])
    have hcltt : c < t := by
      apply lt_of_le_of_ne hct
      intro hEq
      have hct' : c = t := hEq
      have hBc (n : ℕ) : B (φ n) < c := hct'.symm ▸ hBT (φ n)
      have hA' : Tendsto (A ∘ φ) atTop (𝓝[<] c) :=
        tendsto_nhdsWithin_iff.2 ⟨hA, Eventually.of_forall (fun n =>
          (hAB (φ n)).trans (hBc n))⟩
      have hB' : Tendsto (B ∘ φ) atTop (𝓝[<] c) :=
        tendsto_nhdsWithin_iff.2 ⟨hB, Eventually.of_forall hBc⟩
      have hz := ((hf.tendsto_nhdsLT_leftLim c).comp hB').sub
        ((hf.tendsto_nhdsLT_leftLim c).comp hA')
      exact hcontra (by simpa using hz) (fun n => by linarith [hdiff' (φ n)])
    have hcjump : (a' : ℝ) ≤ drop f c := by
      by_cases hleft : ∀ᶠ n in atTop, B (φ n) ≤ c
      · by_cases hleft' : ∀ᶠ n in atTop, B (φ n) < c
        · have hA' : Tendsto (A ∘ φ) atTop (𝓝[<] c) :=
            tendsto_nhdsWithin_iff.2 ⟨hA, hleft'.mono (fun n hn =>
              (hAB (φ n)).trans hn)⟩
          have hB' : Tendsto (B ∘ φ) atTop (𝓝[<] c) :=
            tendsto_nhdsWithin_iff.2 ⟨hB, hleft'⟩
          have hz := ((hf.tendsto_nhdsLT_leftLim c).comp hB').sub
            ((hf.tendsto_nhdsLT_leftLim c).comp hA')
          exact (hcontra (by simpa using hz) (fun n => by linarith [hdiff' (φ n)])).elim
        · have hfreq : ∃ᶠ n in atTop, B (φ n) = c := by
            by_contra hn
            apply hleft'
            filter_upwards [hleft, not_frequently.1 hn] with n hle hne
            exact lt_of_le_of_ne hle hne
          obtain ⟨ψ, hψ, hψc⟩ := extraction_of_frequently_atTop hfreq
          have hA' : Tendsto (A ∘ φ ∘ ψ) atTop (𝓝[<] c) :=
            tendsto_nhdsWithin_iff.2 ⟨hA.comp hψ.tendsto_atTop,
              Eventually.of_forall (fun n => (hAB (φ (ψ n))).trans_eq (hψc n))⟩
          have hlim := ((hf.tendsto_nhdsLT_leftLim c).comp hA').sub
            (tendsto_const_nhds (x := f c))
          have hlim' : Tendsto (fun n => f (A (φ (ψ n))) - f (B (φ (ψ n)))) atTop
              (𝓝 (drop f c)) := by
            simpa [drop, Function.comp_def, hψc] using hlim
          exact ge_of_tendsto' hlim' (fun n => hdiff' (φ (ψ n)))
      · rw [not_eventually] at hleft
        have hfreqB : ∃ᶠ n in atTop, c < B (φ n) := by simpa only [not_le] using hleft
        have hAc : ∀ᶠ n in atTop, A (φ n) < c := by
          by_contra hn
          rw [not_eventually] at hn
          have hfreq : ∃ᶠ n in atTop, c ≤ A (φ n) := by simpa only [not_lt] using hn
          obtain ⟨ψ, hψ, hψc⟩ := extraction_of_frequently_atTop hfreq
          have hcont : ContinuousWithinAt f (Ici c) c :=
            continuousWithinAt_Ioi_iff_Ici.1 (hf.isRightContinuous c)
          have hA' : Tendsto (A ∘ φ ∘ ψ) atTop (𝓝[≥] c) :=
            tendsto_nhdsWithin_iff.2 ⟨hA.comp hψ.tendsto_atTop, Eventually.of_forall hψc⟩
          have hB' : Tendsto (B ∘ φ ∘ ψ) atTop (𝓝[≥] c) :=
            tendsto_nhdsWithin_iff.2 ⟨hB.comp hψ.tendsto_atTop,
              Eventually.of_forall (fun n => (hψc n).trans (hAB (φ (ψ n))).le)⟩
          have hz := (hcont.tendsto.comp hB').sub (hcont.tendsto.comp hA')
          exact hcontra (by simpa using hz)
            (fun n => by linarith [hdiff' (φ (ψ n))])
        obtain ⟨ψ, hψ, hψAB⟩ := extraction_of_frequently_atTop (hfreqB.and_eventually hAc)
        have hψA (n : ℕ) : A (φ (ψ n)) < c := (hψAB n).2
        have hψB (n : ℕ) : c < B (φ (ψ n)) := (hψAB n).1
        have hA' : Tendsto (A ∘ φ ∘ ψ) atTop (𝓝[<] c) :=
          tendsto_nhdsWithin_iff.2 ⟨hA.comp hψ.tendsto_atTop, Eventually.of_forall hψA⟩
        have hB' : Tendsto (B ∘ φ ∘ ψ) atTop (𝓝[>] c) :=
          tendsto_nhdsWithin_iff.2 ⟨hB.comp hψ.tendsto_atTop, Eventually.of_forall hψB⟩
        have hlim := ((hf.tendsto_nhdsLT_leftLim c).comp hA').sub
          ((hf.isRightContinuous c).tendsto.comp hB')
        have hlim' : Tendsto (fun n => f (A (φ (ψ n))) - f (B (φ (ψ n)))) atTop
            (𝓝 (drop f c)) := by
          simpa [drop, Function.comp_def] using hlim
        exact ge_of_tendsto' hlim' (fun n => hdiff' (φ (ψ n)))
    apply lt_of_le_of_lt (firstDropAbove_le_of_mem (f := f) (q := (q : ℝ≥0))
      ⟨hqclt, lt_of_lt_of_le (by exact_mod_cast haa') hcjump⟩)
    exact_mod_cast hcltt

private theorem measurable_of_measurableSet_lt_coe {Ω : Type*} [MeasurableSpace Ω]
    {τ : Ω → ℝ≥0∞} (hτ : ∀ t : ℝ≥0, MeasurableSet {ω | τ ω < (t : ℝ≥0∞)}) :
    Measurable τ := by
  apply measurable_of_Iio
  intro z
  induction z using ENNReal.recTopCoe with
  | top =>
      change MeasurableSet {ω | τ ω < ⊤}
      have heq : {ω | τ ω < ⊤} = ⋃ n : ℕ, {ω | τ ω < (n : ℝ≥0∞)} := by
        ext ω
        simp only [mem_ofPred_eq, mem_iUnion]
        constructor
        · intro h
          exact ENNReal.exists_nat_gt h.ne
        · rintro ⟨n, hn⟩
          exact hn.trans_le le_top
      rw [heq]
      exact MeasurableSet.iUnion fun n => hτ n
  | coe t => exact hτ t

/-- For rational parameters, a first-drop time is measurable in the sample. -/
theorem measurable_firstDropAbove_rat {Ω : Type*} [MeasurableSpace Ω]
    {Z : Ω → ℝ≥0 → ℝ} (hZ : ∀ ω, IsCadlag (Z ω))
    (hmeas : ∀ t, Measurable fun ω => Z ω t) (q : ℚ≥0) {a : ℚ} (ha : 0 < a) :
    Measurable fun ω => firstDropAbove (q : ℝ≥0) (a : ℝ) (Z ω) := by
  classical
  apply measurable_of_measurableSet_lt_coe
  intro t
  have hset : {ω | firstDropAbove (q : ℝ≥0) (a : ℝ) (Z ω) < (t : ℝ≥0∞)} =
      ⋃ a' : {a' : ℚ // a < a'}, ⋂ n : ℕ, ⋃ r : ℚ≥0, ⋃ s : ℚ≥0,
        {ω | q < r ∧ r < s ∧ (s : ℝ≥0) < t ∧ ((s : ℝ) - r < 1 / (n + 1)) ∧
          (a'.1 : ℝ) ≤ Z ω (r : ℝ≥0) - Z ω (s : ℝ≥0)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    rw [firstDropAbove_lt_iff (hZ ω) q ha t]
    constructor
    · rintro ⟨a', haa', h⟩
      refine ⟨⟨a', haa'⟩, fun n => ?_⟩
      obtain ⟨r, s, hqr, hrs, hst, hn, hjump⟩ := h n
      exact ⟨r, s, hqr, hrs, hst, hn, hjump⟩
    · rintro ⟨⟨a', haa'⟩, h⟩
      refine ⟨a', haa', fun n => ?_⟩
      obtain ⟨r, s, hqr, hrs, hst, hn, hjump⟩ := h n
      exact ⟨r, s, hqr, hrs, hst, hn, hjump⟩
  rw [hset]
  apply MeasurableSet.iUnion
  intro a'
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iUnion
  intro r
  apply MeasurableSet.iUnion
  intro s
  by_cases hcond : q < r ∧ r < s ∧ (s : ℝ≥0) < t ∧
      ((s : ℝ) - r < 1 / (n + 1))
  · have hmeas' : MeasurableSet
        {ω | (a'.1 : ℝ) ≤ Z ω (r : ℝ≥0) - Z ω (s : ℝ≥0)} :=
      measurableSet_le measurable_const ((hmeas _).sub (hmeas _))
    convert hmeas' using 1
    ext ω
    simp only [mem_ofPred_eq]
    constructor
    · exact fun h => h.2.2.2.2
    · exact fun h => ⟨hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, h⟩
  · have hempty : {ω | q < r ∧ r < s ∧ (s : ℝ≥0) < t ∧
        ((s : ℝ) - r < 1 / (n + 1)) ∧
          (a'.1 : ℝ) ≤ Z ω (r : ℝ≥0) - Z ω (s : ℝ≥0)} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h
      exact hcond ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    exact MeasurableSet.empty.congr hempty.symm

private theorem firstDropAbove_lt_iff_general (f : ℝ≥0 → ℝ)
    (q : ℝ≥0) (a : ℝ) (t : ℝ≥0) :
    firstDropAbove q a f < (t : ℝ≥0∞) ↔ ∃ q' : ℚ≥0, q < q' ∧ ∃ a' : {a' : ℚ // a < a'},
      firstDropAbove (q' : ℝ≥0) (a'.1 : ℝ) f < (t : ℝ≥0∞) := by
  constructor
  · intro h
    rw [firstDropAbove, iInf_lt_iff] at h
    obtain ⟨s, h⟩ := h
    rw [iInf_lt_iff] at h
    obtain ⟨hs, hst⟩ := h
    obtain ⟨q', hqq', hq's⟩ := exists_nnrat_btwn hs.1
    obtain ⟨a', haa', hs'a'⟩ := exists_rat_btwn hs.2
    refine ⟨q', hqq', ⟨a', haa'⟩, ?_⟩
    apply lt_of_le_of_lt (firstDropAbove_le_of_mem (f := f) (q := (q' : ℝ≥0))
      ⟨hq's, hs'a'⟩)
    exact hst
  · rintro ⟨q', hqq', a', h⟩
    rw [firstDropAbove, iInf_lt_iff] at h
    obtain ⟨s, h⟩ := h
    rw [iInf_lt_iff] at h
    obtain ⟨hs, hst⟩ := h
    apply lt_of_le_of_lt (firstDropAbove_le_of_mem (f := f) (q := q)
      ⟨hqq'.trans hs.1, a'.2.trans hs.2⟩)
    exact hst

/-- Joint measurability of first-drop times in the sample and the initial time. -/
theorem measurable_firstDropAbove {Ω : Type*} [MeasurableSpace Ω]
    {Z : Ω → ℝ≥0 → ℝ} (hZ : ∀ ω, IsCadlag (Z ω))
    (hmeas : ∀ t, Measurable fun ω => Z ω t) {a : ℝ} (ha : 0 < a) :
    Measurable fun p : Ω × ℝ≥0 => firstDropAbove p.2 a (Z p.1) := by
  apply measurable_of_measurableSet_lt_coe
  intro t
  have hset : {p : Ω × ℝ≥0 | firstDropAbove p.2 a (Z p.1) < (t : ℝ≥0∞)} =
      ⋃ q' : ℚ≥0, {p : Ω × ℝ≥0 | p.2 < (q' : ℝ≥0)} ∩ ⋃ a' : {a' : ℚ // a < a'},
        {p | firstDropAbove (q' : ℝ≥0) (a'.1 : ℝ) (Z p.1) < (t : ℝ≥0∞)} := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    rw [firstDropAbove_lt_iff_general (Z p.1) p.2 a t]
  rw [hset]
  apply MeasurableSet.iUnion
  intro q'
  apply MeasurableSet.inter
  · exact measurableSet_lt measurable_snd measurable_const
  · apply MeasurableSet.iUnion
    intro a'
    have ha'R : (0 : ℝ) < (a'.1 : ℝ) := ha.trans a'.2
    have ha' : 0 < a'.1 := by exact_mod_cast ha'R
    exact measurableSet_lt
      ((measurable_firstDropAbove_rat hZ hmeas q' ha').comp measurable_fst) measurable_const

/-- Every positive drop time is the first drop after a rational time and above a rational
threshold. -/
theorem exists_rat_firstDropAbove_eq {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {s : ℝ≥0}
    (hs : 0 < drop f s) :
    ∃ (q : ℚ≥0) (a : ℚ), 0 < a ∧ firstDropAbove (q : ℝ≥0) (a : ℝ) f = (s : ℝ≥0∞) := by
  classical
  have hs0 : 0 < s := by
    apply pos_iff_ne_zero.mpr
    intro h
    subst s
    simp [drop, leftLim_eq_of_isBot (a := (0 : ℝ≥0)) isBot_zero] at hs
  obtain ⟨a, ha0, haJ⟩ := exists_rat_btwn hs
  have ha0' : 0 < a := by exact_mod_cast ha0
  let A := {r : ℝ≥0 | r < s ∧ (a : ℝ) < drop f r}
  have hAfin : A.Finite := (BGW.Skorokhod.finite_setOf_jump_gt_cadlag hf ha0 s).subset (by
    intro r hr
    refine ⟨hr.1.le, ?_⟩
    have hdrop : (a : ℝ) < leftLim f r - f r := hr.2
    change (a : ℝ) < |f r - leftLim f r|
    have hsign : f r < leftLim f r := by linarith [ha0.trans hdrop]
    rw [abs_of_neg (sub_neg.mpr hsign)]
    simpa only [neg_sub] using hdrop)
  have hub : ∃ u : ℝ≥0, u < s ∧ ∀ r ∈ A, r ≤ u := by
    by_cases hA : A.Nonempty
    · obtain ⟨u, huA, hu⟩ := Set.exists_max_image A id hAfin hA
      exact ⟨u, huA.1, hu⟩
    · exact ⟨0, hs0, fun r hr => (hA ⟨r, hr⟩).elim⟩
  obtain ⟨u, hus, hu⟩ := hub
  obtain ⟨q, huq, hqs⟩ := exists_nnrat_btwn hus
  have hmin (r : ℝ≥0) (hqr : (q : ℝ≥0) < r) (hrj : (a : ℝ) < drop f r) : s ≤ r := by
    by_contra! hrs
    exact (not_lt_of_ge ((hu r ⟨hrs, hrj⟩).trans huq.le)) hqr
  refine ⟨q, a, ha0', le_antisymm (firstDropAbove_le_of_mem ⟨hqs, haJ⟩) ?_⟩
  apply le_iInf
  intro r
  apply le_iInf
  intro hr
  exact_mod_cast hmin r hr.1 hr.2

end PlanarMapsGrowthFragmentations.CellLaw.Jumps
