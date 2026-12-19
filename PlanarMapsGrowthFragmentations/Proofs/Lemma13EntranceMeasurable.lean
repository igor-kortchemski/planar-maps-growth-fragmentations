/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma13Inputs
public import PlanarMapsGrowthFragmentations.Paths.LawApprox

/-!
# A measurable representative of the entrance mark

Rational evaluations at open thresholds give a measurable mark. It agrees with weak
entrance on floor paths and at the strictly crossing limits of Lemma 13.
-/

@[expose] public section

open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace Lemma13Geometry

/-- Rational lower entrance through open thresholds decreasing to `ε`. -/
noncomputable def rationalEntrance (ε : ℝ) (f : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  ⨆ j : ℕ, ⨅ q : ℚ, if f (Real.toNNReal q) < ε + 1 / ((j : ℝ) + 1) then
    (Real.toNNReal q : ℝ≥0∞) else ⊤

/-- The rational entrance mark is Borel measurable on the càdlàg path space. -/
theorem measurable_rationalEntrance (ε : ℝ) :
    Measurable fun f : CadlagPath ℝ => rationalEntrance ε f := by
  apply Measurable.iSup
  intro j
  apply Measurable.iInf
  intro q
  exact Measurable.ite
    (measurableSet_lt (CadlagPath.measurable_eval (Real.toNNReal q)) measurable_const)
    measurable_const measurable_const

/-- At every time strictly before a hit, a uniform threshold gap forces the rational mark to
remain at least that large. -/
theorem le_rationalEntrance_of_gap {ε η : ℝ} {f : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hη : 0 < η) (hgap : ∀ s ≤ t, ε + η ≤ f s) :
    (t : ℝ≥0∞) ≤ rationalEntrance ε f := by
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hη
  refine le_iSup_of_le j (le_iInf fun q => ?_)
  split
  · rename_i hq
    rw [ENNReal.coe_le_coe]
    by_contra! h
    linarith [hgap (Real.toNNReal q) h.le]
  · exact le_top

/-- Right continuity lets a strict inequality at a real time be witnessed at a nearby rational
time to its right. -/
private theorem exists_rat_right_lt {f : ℝ≥0 → ℝ} (hf : IsRightContinuous f)
    {t v : ℝ≥0} (htv : t < v) {a : ℝ} (ha : f t < a) :
    ∃ q : ℚ, Real.toNNReal q < v ∧ f (Real.toNNReal q) < a := by
  have h : {s | f s < a} ∈ 𝓝[>] t := (hf t).eventually (gt_mem_nhds ha)
  obtain ⟨b, ⟨htb, hbv⟩, hb⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset htv).mp h
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show (t : ℝ) < b by exact_mod_cast htb)
  have h₀ : (0 : ℝ) ≤ q := (NNReal.coe_nonneg t).trans hq₁.le
  have hq : Real.toNNReal q ∈ Ioo t b := by
    constructor
    · exact_mod_cast (show (t : ℝ) < Real.toNNReal q by rwa [Real.coe_toNNReal _ h₀])
    · exact_mod_cast (show (Real.toNNReal q : ℝ) < b by rwa [Real.coe_toNNReal _ h₀])
  exact ⟨q, hq.2.trans_le hbv, hb hq⟩

/-- The rational mark is bounded above by weak entrance on right-continuous paths. -/
theorem rationalEntrance_le_lowerEntrance {ε : ℝ} {f : ℝ≥0 → ℝ} (hf : IsRightContinuous f) :
    rationalEntrance ε f ≤ lowerEntrance ε f := by
  apply le_iInf₂
  intro t ht
  apply iSup_le
  intro j
  apply le_of_not_gt
  intro hab
  obtain ⟨v, htv, hv⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hab
  obtain ⟨q, hq, hq'⟩ := exists_rat_right_lt hf (ENNReal.coe_lt_coe.mp htv)
    (ht.trans_lt (lt_add_of_pos_right _ (by positivity : 0 < 1 / ((j : ℝ) + 1))))
  have hle := iInf_le (fun q : ℚ =>
    if f (Real.toNNReal q) < ε + 1 / ((j : ℝ) + 1) then
      (Real.toNNReal q : ℝ≥0∞) else ⊤) q
  rw [ite_eq_left hq'] at hle
  exact hv.not_ge (hle.trans (ENNReal.coe_le_coe.mpr hq.le))

/-- If every compact interval before weak entrance has a threshold gap, the Borel mark is
the weak entrance time. -/
theorem rationalEntrance_eq_lowerEntrance {ε : ℝ} {f : ℝ≥0 → ℝ}
    (hf : IsRightContinuous f)
    (hgap : ∀ t : ℝ≥0, (t : ℝ≥0∞) < lowerEntrance ε f →
      ∃ η : ℝ, 0 < η ∧ ∀ s ≤ t, ε + η ≤ f s) :
    rationalEntrance ε f = lowerEntrance ε f := by
  apply le_antisymm (rationalEntrance_le_lowerEntrance hf)
  apply le_of_not_gt
  intro h
  obtain ⟨r, hr, hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  obtain ⟨η, hη, h⟩ := hgap r hr'
  exact hr.not_ge (le_rationalEntrance_of_gap hη h)

/-- The Borel mark agrees with weak entrance at the strictly crossing limiting paths. -/
theorem rationalEntrance_eq_of_strictPassage {ε : ℝ} {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    (hp : StrictPassage ε f) :
    rationalEntrance ε f = lowerEntrance ε f :=
  rationalEntrance_eq_lowerEntrance hf.isRightContinuous hp.2.1

/-- The Borel mark agrees with weak entrance for every floor path. -/
theorem rationalEntrance_floor {ε a : ℝ} (ha : 0 ≤ a) (F : ℕ → ℝ) :
    rationalEntrance ε (fun t => F ⌊a * t⌋₊) =
      lowerEntrance ε (fun t => F ⌊a * t⌋₊) := by
  apply rationalEntrance_eq_lowerEntrance
    (SelfSimilarMarkovChains.isCadlag_floor_mul a F).isRightContinuous
  intro t ht
  have H (s : ℝ≥0) (hs : s ≤ t) : ε < F ⌊a * s⌋₊ := by
    by_contra! h
    exact (ht.trans_le (iInf_le_of_le s (iInf_le _ h))).not_ge (ENNReal.coe_le_coe.mpr hs)
  let N := ⌊a * t⌋₊
  have key (k : ℕ) (hk : k ≤ N) : ε < F k := by
    by_cases hz : a = 0
    · have hN : N = 0 := by simp [N, hz]
      have hk0 : k = 0 := by omega
      simpa [hz, hk0] using H t le_rfl
    · have ha' := lt_of_le_of_ne ha (Ne.symm hz)
      let s : ℝ≥0 := ⟨(k : ℝ) / a, div_nonneg (Nat.cast_nonneg _) ha⟩
      have hscale : a * (s : ℝ) = k := by
        change a * ((k : ℝ) / a) = k
        field_simp
      have hst : s ≤ t := by
        rw [← NNReal.coe_le_coe]
        change (k : ℝ) / a ≤ t
        apply (div_le_iff₀ ha').mpr
        rw [mul_comm]
        exact ((Nat.le_floor_iff (by positivity : 0 ≤ a * (t : ℝ))).mp hk)
      simpa [hscale] using H s hst
  have finite_gap (K : ℕ) (hK : ∀ k ≤ K, ε < F k) :
      ∃ η : ℝ, 0 < η ∧ ∀ k ≤ K, ε + η ≤ F k := by
    induction K with
    | zero =>
      have h0 := hK 0 le_rfl
      refine ⟨F 0 - ε, by linarith, fun k hk => ?_⟩
      rw [show k = 0 by omega]
      linarith
    | succ K ih =>
      obtain ⟨η, hη, he⟩ := ih (fun k hk => hK k (by omega))
      have hl := hK (K + 1) le_rfl
      refine ⟨min η (F (K + 1) - ε), lt_min hη (sub_pos.mpr hl), fun k hk => ?_⟩
      by_cases h : k ≤ K
      · exact (add_le_add_right (min_le_left _ _) _).trans (he k h)
      · rw [show k = K + 1 by omega]
        linarith [min_le_right η (F (K + 1) - ε)]
  obtain ⟨η, hη, hbound⟩ := finite_gap N key
  refine ⟨η, hη, fun s hs => hbound _ ?_⟩
  apply Nat.floor_mono
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs) ha

/-- The rational representative is continuous for J₁ convergence at a strictly crossing
limit. -/
theorem tendsto_rationalEntrance {ε : ℝ} {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ}
    (hf : ∀ n, IsCadlag (f n)) (hg : IsCadlag g) (hp : StrictPassage ε g)
    (hJ : J1Tendsto f g) :
    Tendsto (fun n => rationalEntrance ε (f n)) atTop (𝓝 (lowerEntrance ε g)) := by
  have hw := tendsto_lowerEntrance hg hp hJ
  obtain ⟨clock, hc, hcomp⟩ := hJ
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨r, hr, hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp ha
    obtain ⟨η, hη, hgap⟩ := hp.2.1 r hr'
    have htime := hc.tendsto_at r
    have htime' : Tendsto (fun n => (clock n r : ℝ≥0∞)) atTop (𝓝 (r : ℝ≥0∞)) :=
      (ENNReal.continuous_coe.tendsto r).comp htime
    have hcl := htime'.eventually (lt_mem_nhds hr)
    have hcomp' := Metric.tendstoUniformlyOn_iff.mp (hcomp r) (η / 2) (half_pos hη)
    filter_upwards [hcl, hcomp'] with n hn hn'
    apply hn.trans_le
    apply le_rationalEntrance_of_gap (half_pos hη)
    intro t ht
    let s := (clock n).symm t
    have hs : s ≤ r := by
      exact (clock n).le_iff_le.mp (by simpa [s] using ht)
    have hh := hn' s hs
    rw [Real.dist_eq, abs_lt, show clock n s = t by simp [s]] at hh
    linarith [hgap s hs, hh.2]
  · intro a ha
    filter_upwards [hw.eventually (gt_mem_nhds ha)] with n hn
    exact (rationalEntrance_le_lowerEntrance (hf n).isRightContinuous).trans_lt hn

end Lemma13Geometry
end PlanarMapsGrowthFragmentations
