/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.ClockBasic
public import PlanarMapsGrowthFragmentations.Statements.Scaling

/-!
# Continuity of first lower entrance times

This file proves the deterministic half of Lemma A5.1.  The two strict infimum conditions at
the limiting entrance time give a positive gap before it and a strict crossing just after it.
-/

@[expose] public section

open Filter Set Topology Bornology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations
namespace K11Entrance

variable {yn : ℕ → ℝ≥0 → ℝ} {y : ℝ≥0 → ℝ} {ε : ℝ}

/-- The strict infimum conditions at the finite lower entrance time `s`. -/
structure EntranceRegular (y : ℝ≥0 → ℝ) (ε : ℝ) (s : ℝ≥0) : Prop where
  before : ∀ δ : ℝ≥0, 0 < δ → δ < s →
    ε < sInf (y '' Icc 0 (s - δ))
  after : ∀ δ : ℝ≥0, 0 < δ →
    sInf (y '' Icc 0 (s + δ)) < ε

private lemma bddBelow_image_Icc (hy : IsCadlag y) (a b : ℝ≥0) :
    BddBelow (y '' Icc a b) :=
  (isBounded_image_of_isCadlag_of_isCompact hy isCompact_Icc).bddBelow

private lemma exists_before_gap (hy : IsCadlag y) {s δ : ℝ≥0}
    (hδ : 0 < δ) (hδs : δ < s) (h : EntranceRegular y ε s) :
    ∃ η > 0, ∀ t ∈ Icc 0 (s - δ), ε + η < y t := by
  let m := sInf (y '' Icc 0 (s - δ))
  have hm : ε < m := h.before δ hδ hδs
  refine ⟨(m - ε) / 2, by positivity, fun t ht => ?_⟩
  have hmt : m ≤ y t := csInf_le (bddBelow_image_Icc hy _ _) ⟨t, ht, rfl⟩
  dsimp [m] at hm hmt ⊢
  linarith

private lemma exists_after {s : ℝ≥0} (h : EntranceRegular y ε s) {δ : ℝ≥0}
    (hδ : 0 < δ) : ∃ t ∈ Icc 0 (s + δ), y t < ε := by
  have hn : (y '' Icc 0 (s + δ)).Nonempty := ⟨y 0, ⟨0, by simp, rfl⟩⟩
  obtain ⟨x, ⟨t, ht, rfl⟩, hxt⟩ := exists_lt_of_csInf_lt hn (h.after δ hδ)
  exact ⟨t, ht, hxt⟩

private lemma eventually_coe_le_entrance (hy : IsCadlag y)
    (hj : J1Tendsto yn y) {s : ℝ≥0} (_hs : entrance ε y (fun t => t) = (s : ℝ≥0∞))
    (hreg : EntranceRegular y ε s) {r : ℝ≥0} (hrs : r < s) :
    ∀ᶠ n in atTop, (r : ℝ≥0∞) ≤ entrance ε (yn n) (fun t => t) := by
  obtain ⟨c, hc, hcomp⟩ := hj
  let δ := (s - r) / 2
  have hs0 : 0 < s := bot_le.trans_lt hrs
  have hδ : 0 < δ := div_pos (tsub_pos_of_lt hrs) (by norm_num)
  have hδs : δ < s := by
    calc
      δ ≤ s / 2 := div_le_div_of_nonneg_right tsub_le_self (by norm_num)
      _ < s := half_lt_self hs0
  have hrq : r < s - δ := (lt_tsub_iff_right).mpr (by
    calc
      r + δ < r + (s - r) := by
        simpa only [add_comm, δ] using add_lt_add_left (half_lt_self (tsub_pos_of_lt hrs)) r
      _ = s := add_tsub_cancel_of_le hrs.le)
  obtain ⟨η, hη, hgap⟩ := exists_before_gap hy hδ hδs hreg
  let ρ := s - δ - r
  have hρ : 0 < ρ := tsub_pos_of_lt hrq
  have hclock := (Metric.tendstoUniformly_iff.mp hc) (ρ : ℝ) (by exact_mod_cast hρ)
  have hpath := (Metric.tendstoUniformlyOn_iff.mp (hcomp s)) η hη
  filter_upwards [hclock, hpath] with n hcn hyn
  unfold entrance
  refine le_iInf fun u => le_iInf fun hu => ?_
  by_contra hru
  have hurENN : (u : ℝ≥0∞) < (r : ℝ≥0∞) := by simpa using lt_of_not_ge hru
  have hur : u < r := by exact_mod_cast hurENN
  let t := (c n).symm u
  have hct : c n t = u := (c n).apply_symm_apply u
  have hdist : dist t u < (ρ : ℝ) := by simpa only [id_eq, hct] using hcn t
  have hts : t ∈ Icc 0 (s - δ) := by
    refine ⟨bot_le, ?_⟩
    by_contra ht
    have hst : s - δ < t := lt_of_not_ge ht
    have hut : u < t := hur.trans (hrq.trans hst)
    have hreal : (ρ : ℝ) < dist t u := by
      rw [NNReal.dist_eq, abs_of_pos (sub_pos.mpr (by exact_mod_cast hut : (u : ℝ) < t))]
      have hurR : (u : ℝ) < r := by exact_mod_cast hur
      have hstR : ((s - δ : ℝ≥0) : ℝ) < t := by exact_mod_cast hst
      change (ρ : ℝ) < (t : ℝ) - u
      change ((s - δ - r : ℝ≥0) : ℝ) < (t : ℝ) - u
      rw [NNReal.coe_sub hrq.le]
      linarith
    exact (not_lt_of_ge hdist.le) hreal
  have hd := hyn t (show t ∈ Iic s from hts.2.trans tsub_le_self)
  rw [dist_eq_norm, Real.norm_eq_abs, abs_lt] at hd
  have hu' : yn n (c n t) ≤ ε := by rwa [hct]
  have : y t < ε + η := by linarith [hd.2]
  exact (not_lt_of_ge (hgap t hts).le) this

private lemma eventually_entrance_lt (_hy : IsCadlag y)
    (hj : J1Tendsto yn y) {s : ℝ≥0} (_hs : entrance ε y (fun t => t) = (s : ℝ≥0∞))
    (hreg : EntranceRegular y ε s) {b : ℝ≥0} (hsb : s < b) :
    ∀ᶠ n in atTop, entrance ε (yn n) (fun t => t) < (b : ℝ≥0∞) := by
  obtain ⟨c, hc, hcomp⟩ := hj
  let δ := (b - s) / 2
  have hδ : 0 < δ := div_pos (tsub_pos_of_lt hsb) (by norm_num)
  obtain ⟨t, ht, hyt⟩ := exists_after hreg hδ
  have htb : t < b := by
    apply lt_of_le_of_lt ht.2
    dsimp [δ]
    calc
      s + (b - s) / 2 < s + (b - s) := by
        simpa only [add_comm] using add_lt_add_left (half_lt_self (tsub_pos_of_lt hsb)) s
      _ = b := add_tsub_cancel_of_le hsb.le
  have hdist := (Metric.tendstoUniformly_iff.mp hc) ((b - t : ℝ≥0) : ℝ)
    (by exact_mod_cast tsub_pos_of_lt htb)
  have hpath := (Metric.tendstoUniformlyOn_iff.mp (hcomp b)) (ε - y t) (sub_pos.mpr hyt)
  filter_upwards [hdist, hpath] with n hcn hyn
  have hct : (c n t : ℝ≥0∞) < (b : ℝ≥0∞) := by
    have hd : dist t (c n t) < ((b - t : ℝ≥0) : ℝ) := by simpa only [id_eq] using hcn t
    rw [NNReal.dist_eq, abs_lt, NNReal.coe_sub htb.le] at hd
    have hcb : (c n t : ℝ) < b := by linarith [hd.1]
    exact_mod_cast hcb
  apply lt_of_le_of_lt _ hct
  unfold entrance
  refine iInf_le_of_le (c n t) (iInf_le_of_le ?_ le_rfl)
  have hd := hyn t (show t ∈ Iic b from htb.le)
  rw [dist_eq_norm, Real.norm_eq_abs, abs_lt] at hd
  linarith [hd.2]

/-- **Lemma A5.1, deterministic part.** Under the two strict compact-infimum conditions, `J₁`
convergence of real càdlàg paths implies convergence of their first lower entrance times. -/
theorem tendsto_entrance (hy : IsCadlag y) (hj : J1Tendsto yn y) {s : ℝ≥0}
    (hs : entrance ε y (fun t => t) = (s : ℝ≥0∞)) (hreg : EntranceRegular y ε s) :
    Tendsto (fun n => entrance ε (yn n) (fun t => t)) atTop (𝓝 (s : ℝ≥0∞)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨r, har, hrs⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp ha
    filter_upwards [eventually_coe_le_entrance hy hj hs hreg
      (by exact_mod_cast hrs : r < s)] with n hn
    exact har.trans_le hn
  · intro b hb
    obtain ⟨r, hsr, hrb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
    filter_upwards [eventually_entrance_lt hy hj hs hreg
      (by exact_mod_cast hsr : s < r)] with n hn
    exact hn.trans hrb


/-- Entrance through a floor interpolation, with discrete time divided by `a`. -/
theorem entrance_div_ofReal {a : ℝ} (ha : 0 < a) (u : ℕ → ℝ) (ε : ℝ) :
    entrance ε u (fun k => k) / ENNReal.ofReal a =
      entrance ε (fun t : ℝ≥0 => u ⌊a * t⌋₊) (fun t => t) := by
  have ha0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have hatop : ENNReal.ofReal a ≠ ∞ := ENNReal.ofReal_ne_top
  apply le_antisymm
  · unfold entrance
    refine le_iInf fun t => le_iInf fun ht => ?_
    rw [ENNReal.div_le_iff ha0 hatop]
    calc
      (⨅ (k : ℕ) (_ : u k ≤ ε), (k : ℝ≥0∞)) ≤
          (⌊a * (t : ℝ)⌋₊ : ℝ≥0∞) := iInf_le_of_le _ (iInf_le_of_le ht le_rfl)
      _ ≤ (t : ℝ≥0∞) * ENNReal.ofReal a := by
        have hk : (⌊a * (t : ℝ)⌋₊ : ℝ) ≤ a * t :=
          Nat.floor_le (mul_nonneg ha.le (by positivity))
        rw [← ENNReal.ofReal_natCast, mul_comm (t : ℝ≥0∞) (ENNReal.ofReal a),
          ← ENNReal.ofReal_coe_nnreal (p := t), ← ENNReal.ofReal_mul ha.le]
        exact ENNReal.ofReal_le_ofReal (by simpa [mul_comm] using hk)
  · refine (ENNReal.le_div_iff_mul_le
      (a := entrance ε (fun t : ℝ≥0 => u ⌊a * t⌋₊) (fun t => t))
      (b := ENNReal.ofReal a) (c := entrance ε u (fun k => k))
      (Or.inl ha0) (Or.inl hatop)).2 ?_
    unfold entrance
    refine le_iInf fun k => le_iInf fun hk => ?_
    let t : ℝ≥0 := ⟨(k : ℝ) / a, div_nonneg (by positivity) ha.le⟩
    have hat : a * (t : ℝ) = k := by
      change a * ((k : ℝ) / a) = k
      field_simp [ha.ne']
    have hfloor : ⌊a * (t : ℝ)⌋₊ = k := by simp [hat]
    have hRt : (⨅ (t : ℝ≥0) (_ : u ⌊a * t⌋₊ ≤ ε), (t : ℝ≥0∞)) ≤ (t : ℝ≥0∞) :=
      iInf_le_of_le t (iInf_le_of_le (by simpa [hfloor] using hk) le_rfl)
    calc
      (⨅ (t : ℝ≥0) (_ : u ⌊a * t⌋₊ ≤ ε), (t : ℝ≥0∞)) * ENNReal.ofReal a ≤
          (t : ℝ≥0∞) * ENNReal.ofReal a := mul_le_mul_left hRt _
      _ = (k : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal (p := t)]
        change ENNReal.ofReal ((k : ℝ) / a) * ENNReal.ofReal a = (k : ℝ≥0∞)
        rw [← ENNReal.ofReal_mul (div_nonneg (by positivity) ha.le), div_mul_cancel₀ _ ha.ne',
          ENNReal.ofReal_natCast]

/-- The sequence form used for Lemma 13. -/
theorem entrance_rescaled_floor (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (u : ℕ → ℕ → ℝ)
    (ε : ℝ) (n : ℕ) :
    entrance ε (u n) (fun k => k) / ENNReal.ofReal (a n) =
      entrance ε (fun t : ℝ≥0 => u n ⌊a n * t⌋₊) (fun t => t) :=
  entrance_div_ofReal (ha n) (u n) ε

end K11Entrance
end PlanarMapsGrowthFragmentations
