/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma17Inputs
public import PlanarMapsGrowthFragmentations.Limit.TwigLimitSingle
public import PlanarMapsGrowthFragmentations.Limit.LampertiPathCells
public import PlanarMapsGrowthFragmentations.Twigs.CellSystemTransitions

/-!
# Ranked births and drops of a sampled marked career
-/

@[expose] public section

open Filter Set Function Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

/-- The counting definition and chronological tie-breaking give the same birth perimeter
at every positive rank. -/
theorem rankedDaughter_eq_of_isRankedMark {w : ℕ → ℕ × ℕ} {j k : ℕ}
    (h : IsRankedMark w j k) : rankedDaughter w j = (w k).2 := by
  let d := (w k).2
  let B : Set ℕ := {l | d < (w l).2 ∨ ((w l).2 = d ∧ l < k)}
  have hB : B.encard = j := h.2
  have hk : k ∉ B := by simp [B, d]
  have hi : insert k B ⊆ {l | d ≤ (w l).2} := by
    intro l hl
    change d ≤ (w l).2
    rcases mem_insert_iff.mp hl with rfl | hl
    · exact (le_rfl : d ≤ d)
    · change d < (w l).2 ∨ ((w l).2 = d ∧ l < k) at hl
      rcases hl with hlt | ⟨he, -⟩
      · exact hlt.le
      · exact he.ge
  let A : Set ℕ := {m | 0 < m ∧ (j : ℕ∞) < {l | m ≤ (w l).2}.encard}
  have hd : d ∈ A := by
    refine ⟨h.1, ?_⟩
    have hc := encard_le_encard hi
    rw [encard_insert_of_notMem hk, hB] at hc
    have hj : (j : ℕ∞) < (↑(j + 1) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self j
    exact hj.trans_le (by simpa only [ENat.natCast_add, ENat.natCast_one] using hc)
  have hle : ∀ m ∈ A, m ≤ d := by
    intro m hm
    by_contra! hdm
    have hsub : {l | m ≤ (w l).2} ⊆ B := fun _ hl => Or.inl (hdm.trans_le hl)
    exact (not_lt_of_ge ((encard_le_encard hsub).trans_eq hB)) hm.2
  exact le_antisymm (csSup_le ⟨d, hd⟩ hle) (le_csSup ⟨d, hle⟩ hd)

/-- Convergence of matched marks also gives convergence of discrete birth perimeters. -/
theorem tendsto_rankedDaughter_of_matched {p k : ℕ → ℕ} {w : ℕ → ℕ → ℕ × ℕ}
    {j : ℕ} {x : ℝ} (h : ∀ᶠ n in atTop, IsRankedMark (w n) j (k n))
    (ht : Tendsto (fun n => ((w n (k n)).2 : ℝ) / p n) atTop (𝓝 x)) :
    Tendsto (fun n => (rankedDaughter (w n) j : ℝ) / p n) atTop (𝓝 x) := by
  apply ht.congr'
  filter_upwards [h] with n hn
  rw [rankedDaughter_eq_of_isRankedMark hn]

/-- The arrival times after scaling the clock by the positive rate. -/
noncomputable def scaledArrival (e : ℕ → ℝ) (v : ℝ≥0) (k : ℕ) : ℝ≥0 :=
  (twigArrival e k / v).toNNReal

private theorem scaledArrival_coe {e : ℕ → ℝ} (he : ∀ k, 0 < e k) (v : ℝ≥0) (k : ℕ) :
    (scaledArrival e v k : ℝ) = twigArrival e k / v :=
  Real.coe_toNNReal _ (div_nonneg (Finset.sum_nonneg fun i _ => (he i).le) v.2)

private theorem scaledArrival_mono {e : ℕ → ℝ} (he : ∀ k, 0 < e k)
    {v : ℝ≥0} (hv : 0 < v) : StrictMono (scaledArrival e v) := by
  apply strictMono_nat_of_lt_succ
  intro k
  change (scaledArrival e v k : ℝ) < (scaledArrival e v (k + 1) : ℝ)
  rw [scaledArrival_coe he, scaledArrival_coe he,
    div_lt_div_iff_of_pos_right (show 0 < (v : ℝ) from hv)]
  simp only [twigArrival, Finset.sum_range_succ]
  exact lt_add_of_pos_right _ (he k)

private theorem scaledArrival_zero (e : ℕ → ℝ) (v : ℝ≥0) : scaledArrival e v 0 = 0 := by
  simp [scaledArrival, twigArrival]

/-- The path has its discrete value throughout the corresponding holding interval. -/
theorem holdingPath_eq_of_scaledArrival {e : ℕ → ℝ} (he : ∀ k, 0 < e k) {v : ℝ≥0}
    (hv : 0 < v) (w : ℕ → ℝ) {k : ℕ} {t : ℝ≥0}
    (h₁ : scaledArrival e v k ≤ t) (h₂ : t < scaledArrival e v (k + 1)) :
    holdingPath v e w t = w k := by
  have h₁' : (scaledArrival e v k : ℝ) ≤ t := h₁
  have h₂' : (t : ℝ) < scaledArrival e v (k + 1) := h₂
  rw [scaledArrival_coe he] at h₁' h₂'
  unfold holdingPath
  rw [holdingIndex_eq he (by
    rw [mul_comm]
    exact (div_le_iff₀ (show 0 < (v : ℝ) from hv)).mp h₁') (by
    rw [mul_comm]
    exact (lt_div_iff₀ (show 0 < (v : ℝ) from hv)).mp h₂')]

private theorem leftLim_holdingPath_of_interval {e : ℕ → ℝ} (he : ∀ k, 0 < e k)
    {v : ℝ≥0} (hv : 0 < v) (w : ℕ → ℝ) {k : ℕ} {t : ℝ≥0}
    (h₁ : scaledArrival e v k < t) (h₂ : t ≤ scaledArrival e v (k + 1)) :
    leftLim (holdingPath v e w) t = w k := by
  have ht : 0 < t := bot_le.trans_lt h₁
  let _ : (𝓝[<] t).NeBot := nhdsWithin_Iio_neBot' ⟨0, ht⟩ le_rfl
  apply leftLim_eq_of_tendsto
  refine tendsto_const_nhds.congr' ?_
  have hnear : ∀ᶠ s in 𝓝[<] t, scaledArrival e v k ≤ s :=
    nhdsWithin_le_nhds (Ici_mem_nhds h₁)
  filter_upwards [hnear, self_mem_nhdsWithin] with s hlow hhigh
  exact (holdingPath_eq_of_scaledArrival he hv w hlow (hhigh.trans_le h₂)).symm

/-- Each arrival has the drop from the preceding cycle to the following one. -/
theorem drop_holdingPath_at_arrival {e : ℕ → ℝ} (he : ∀ k, 0 < e k) {v : ℝ≥0}
    (hv : 0 < v) (w : ℕ → ℝ) (k : ℕ) :
    drop (holdingPath v e w) (scaledArrival e v (k + 1)) = w k - w (k + 1) := by
  rw [drop, leftLim_holdingPath_of_interval he hv w
    (scaledArrival_mono he hv (Nat.lt_succ_self k)) le_rfl,
    holdingPath_eq_of_scaledArrival he hv w le_rfl
      (scaledArrival_mono he hv (Nat.lt_succ_self (k + 1)))]

/-- Every positive drop of the age path occurs at an arrival strictly after age zero. -/
theorem exists_drop_arrival {e : ℕ → ℝ} (he : ∀ k, 0 < e k)
    (hdiv : Tendsto (twigArrival e) atTop atTop) {v : ℝ≥0} (hv : 0 < v)
    (w : ℕ → ℝ) {t : ℝ≥0} (h : 0 < drop (holdingPath v e w) t) :
    ∃ k, scaledArrival e v (k + 1) = t := by
  obtain ⟨k, ⟨hk₁, hk₂⟩, -⟩ := existsUnique_twigArrivalIndex he hdiv
    (show 0 ≤ (v : ℝ) * t by positivity)
  have hv' : 0 < (v : ℝ) := hv
  have hs : scaledArrival e v k ≤ t := by
    change (scaledArrival e v k : ℝ) ≤ t
    rw [scaledArrival_coe he, div_le_iff₀ hv', mul_comm]
    exact hk₁
  have ht : t < scaledArrival e v (k + 1) := by
    change (t : ℝ) < scaledArrival e v (k + 1)
    rw [scaledArrival_coe he, lt_div_iff₀ hv', mul_comm]
    exact hk₂
  rcases hs.eq_or_lt with heq | hlt
  · cases k with
    | zero =>
      rw [scaledArrival_zero] at heq
      subst t
      simp [drop, leftLim_eq_of_isBot (a := (0 : ℝ≥0)) isBot_bot] at h
    | succ k => exact ⟨k, heq⟩
  · rw [drop, leftLim_holdingPath_of_interval he hv w hlt ht.le,
      holdingPath_eq_of_scaledArrival he hv w hs ht, sub_self] at h
    exact (lt_irrefl _ h).elim

/-- The scaled positive drop at a mark time differs from the scaled mark by at most
the cemetery correction. -/
theorem mark_approx_poissonCareer {p : ℕ} (hp : 0 < p)
    {w : ℕ → ℕ × ℕ} (hw : ∀ k, LegalMark (w k).1 (w (k + 1)).1 (w k).2)
    {e : ℕ → ℝ} (he : ∀ k, 0 < e k) (k : ℕ) :
    |((w k).2 : ℝ) / p -
      max (drop (poissonCareer p (w, e)) (scaledArrival e (twigRate p) (k + 1))) 0| ≤ 2 / p := by
  have hp' : 0 < (p : ℝ) := by positivity
  have hd := (hw k).abs_mark_sub_drop_le
  change |((w k).2 : ℝ) / p -
      max (drop (holdingPath (twigRate p) e (fun i => ((w i).1 : ℝ) / p))
        (scaledArrival e (twigRate p) (k + 1))) 0| ≤ 2 / p
  rw [drop_holdingPath_at_arrival he (twigRate_pos p), ← sub_div,
    show (0 : ℝ) = 0 / p by simp, max_div_div_right hp'.le, ← sub_div, abs_div,
    abs_of_pos hp']
  exact div_le_div_of_nonneg_right hd hp'.le

/-- The matching input identifies scaled birth perimeters and ages along a Poissonized
career once its path convergence and tail control have been established. -/
theorem ranked_birth_size_and_age_of_poissonCareer (hmatch : MarkedRankMatching)
    {p : ℕ → ℕ} (hp : ∀ n, 0 < p n) (hptop : Tendsto p atTop atTop)
    {w : ℕ → ℕ → ℕ × ℕ} (hw : ∀ n k,
      LegalMark (w n k).1 (w n (k + 1)).1 (w n k).2)
    {e : ℕ → ℕ → ℝ} (he : ∀ n k, 0 < e n k)
    (hdiv : ∀ n, Tendsto (twigArrival (e n)) atTop atTop)
    {g : ℝ≥0 → ℝ} (hg : LampertiPath.CellPathRegularity g)
    (hcad : ∀ n, IsCadlag (poissonCareer (p n) (w n, e n)))
    (hlim : J1Tendsto (fun n => poissonCareer (p n) (w n, e n)) g)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ≥0, ∀ᶠ n in atTop,
      ∀ t ≥ T, |poissonCareer (p n) (w n, e n) t| ≤ ε) (j : ℕ) :
    ∃ k : ℕ → ℕ, (∀ᶠ n in atTop, IsRankedMark (w n) j (k n)) ∧
      Tendsto (fun n => (rankedDaughter (w n) j : ℝ) / p n) atTop (𝓝 (jumpSize g j)) ∧
      Tendsto (fun n => scaledArrival (e n) (twigRate (p n)) (k n + 1)) atTop
        (𝓝 (jumpTime g j).toNNReal) := by
  obtain ⟨_, hgc, _, ⟨T, _, _, hzero, _⟩, hinj, hinf⟩ := hg
  obtain ⟨t, ht⟩ := LampertiPath.exists_isRankedJump hgc hzero hinf j
  have hsize := LampertiPath.jumpSize_of_isRankedJump hgc hzero ht
  let τ (n k : ℕ) := scaledArrival (e n) (twigRate (p n)) (k + 1)
  obtain ⟨k, hk, hs, htime⟩ := hmatch p w τ (fun n => poissonCareer (p n) (w n, e n)) g hptop
    (fun n => (scaledArrival_mono (he n) (twigRate_pos (p n))).comp
      (fun _ _ h => Nat.succ_lt_succ h))
    hcad hgc
    (fun n t h => exists_drop_arrival (he n) (hdiv n) (twigRate_pos (p n)) _ h)
    (fun n k => mark_approx_poissonCareer (hp n) (hw n) (he n) k)
    (fun s t hs hst => hinj hs (show 0 < drop g t by rw [← hst]; exact hs) hst) hlim htail
    (fun ε hε => ⟨T, fun t ht => by rw [hzero t ht, abs_zero]; exact hε.le⟩) j t ht
  refine ⟨k, hk, ?_, ?_⟩
  · rw [hsize]
    exact tendsto_rankedDaughter_of_matched hk hs
  · simpa only [LampertiPath.jumpTime_of_isRankedJump hgc hzero ht, ENNReal.toNNReal_coe]
      using htime

/-- The normalized starting perimeter of each ranked daughter converges. -/
theorem ranked_birth_of_poissonCareer (hmatch : MarkedRankMatching)
    {p : ℕ → ℕ} (hp : ∀ n, 0 < p n) (hptop : Tendsto p atTop atTop)
    {w : ℕ → ℕ → ℕ × ℕ} (hw : ∀ n k,
      LegalMark (w n k).1 (w n (k + 1)).1 (w n k).2)
    {e : ℕ → ℕ → ℝ} (he : ∀ n k, 0 < e n k)
    (hdiv : ∀ n, Tendsto (twigArrival (e n)) atTop atTop)
    {g : ℝ≥0 → ℝ} (hg : LampertiPath.CellPathRegularity g)
    (hcad : ∀ n, IsCadlag (poissonCareer (p n) (w n, e n)))
    (hlim : J1Tendsto (fun n => poissonCareer (p n) (w n, e n)) g)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ≥0, ∀ᶠ n in atTop,
      ∀ t ≥ T, |poissonCareer (p n) (w n, e n) t| ≤ ε) (j : ℕ) :
    Tendsto (fun n => (rankedDaughter (w n) j : ℝ) / p n) atTop (𝓝 (jumpSize g j)) := by
  obtain ⟨_, _, hs, _⟩ :=
    ranked_birth_size_and_age_of_poissonCareer hmatch hp hptop hw he hdiv hg hcad hlim htail j
  exact hs

end Lemma17Node
end PlanarMapsGrowthFragmentations
