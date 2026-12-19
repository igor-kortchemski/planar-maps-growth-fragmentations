/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.RankedJumps
public import PlanarMapsGrowthFragmentations.Proofs.Lemma17Inputs

/-!
# Ranked marks under local Skorokhod convergence

Tail bounds extend the clock-aligned error to the whole time axis. Distinct limiting drops
then separate each positive rank from all of its competitors.
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

private lemma uniform_aligned_values {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ}
    {c : ℕ → ℝ≥0 ≃o ℝ≥0} (hc : TendstoUniformly (fun n t => c n t) id atTop)
    (hcomp : ∀ T : ℝ≥0, TendstoUniformlyOn (fun n t => f n (c n t)) g atTop (Iic T))
    (hf : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ≥0, ∀ᶠ n in atTop, ∀ t ≥ T, |f n t| ≤ ε)
    (hg : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ≥0, ∀ t ≥ T, |g t| ≤ ε) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ t, dist (f n (c n t)) (g t) ≤ ε := by
  intro ε hε
  obtain ⟨Tf, hTf⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨Tg, hTg⟩ := hg (ε / 2) (half_pos hε)
  let R := max (Tf + 1) Tg
  have hclock := Metric.tendstoUniformly_iff.mp hc 1 zero_lt_one
  have hpath := Metric.tendstoUniformlyOn_iff.mp (hcomp R) ε hε
  filter_upwards [hclock, hpath, hTf] with n hn hp ht t
  rcases le_or_gt t R with h | h
  · exact (dist_comm _ _).trans_le (hp t h).le
  · have hft : Tf ≤ c n t := by
      have hR : Tf + 1 < t := (le_max_left _ _).trans_lt h
      have hd := hn t
      simp only [id_eq, NNReal.dist_eq] at hd
      have hh := (abs_lt.mp hd).2
      have hR' : (Tf : ℝ) + 1 < (t : ℝ) := by exact_mod_cast hR
      change (Tf : ℝ) ≤ (c n t : ℝ)
      linarith
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (by
      have h₁ := ht (c n t) hft
      have h₂ := hTg t ((le_max_right _ _).trans h.le)
      linarith)

private lemma finite_large_drops {g : ℝ≥0 → ℝ} (hg : IsCadlag g)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ≥0, ∀ t ≥ T, |g t| ≤ ε)
    {a : ℝ} (ha : 0 < a) : {s | a < drop g s}.Finite := by
  obtain ⟨T, hT⟩ := htail (a / 2) (half_pos ha)
  apply (BGW.Skorokhod.finite_setOf_jump_gt_cadlag hg ha T).subset
  intro s hs
  change a < drop g s at hs
  refine ⟨?_, ?_⟩
  · by_contra! h
    let _ : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨T, h⟩
    have hl : |Function.leftLim g s| ≤ a / 2 := by
      apply le_of_tendsto (hg.tendsto_nhdsLT_leftLim s).abs
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with u hu
      exact hT u hu.le
    have hv := hT s h.le
    have hd := abs_sub (Function.leftLim g s) (g s)
    have hpos := ha.trans hs
    rw [← drop, abs_of_pos hpos] at hd
    linarith
  · rw [BGW.Skorokhod.jumpSize, abs_sub_comm, ← drop, abs_of_pos (ha.trans hs)]
    exact hs

private lemma exists_drop_gap {g : ℝ≥0 → ℝ} (hg : IsCadlag g)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ≥0, ∀ t ≥ T, |g t| ≤ ε)
    (hdistinct : ∀ s t, 0 < drop g s → drop g s = drop g t → s = t)
    {t : ℝ≥0} (ht : 0 < drop g t) :
    ∃ η > 0, η ≤ drop g t / 4 ∧
      ∀ s ≠ t, η ≤ |max (drop g s) 0 - drop g t| := by
  let S := drop g '' {s | drop g t / 2 < drop g s ∧ s ≠ t}
  have hS : S.Finite := ((finite_large_drops hg htail (half_pos ht)).subset
    (fun _ hs => hs.1)).image _
  have hn : drop g t ∈ Sᶜ := by
    rintro ⟨s, ⟨hs, hne⟩, heq⟩
    exact hne (hdistinct s t ((half_pos ht).trans hs) heq)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hS.isClosed.isOpen_compl _ hn
  refine ⟨min r (drop g t / 4), lt_min hr (by positivity), min_le_right _ _, ?_⟩
  intro s hne
  by_cases hs : drop g t / 2 < drop g s
  · rw [max_eq_left ((half_pos ht).trans hs).le]
    apply (min_le_left _ _).trans
    by_contra! h
    exact (hball (show drop g s ∈ Metric.ball (drop g t) r by
      simpa only [Metric.mem_ball, Real.dist_eq] using h)) ⟨s, ⟨hs, hne⟩, rfl⟩
  · have hmax : max (drop g s) 0 ≤ drop g t / 2 :=
      max_le (le_of_not_gt hs) (half_pos ht).le
    rw [abs_of_nonpos (by linarith)]
    exact (min_le_right _ _).trans (by linarith)

/-- Ranked marks converge in size and time at every positive rank of the limiting path,
as required for Lemma 17. -/
theorem markedRankMatching : MarkedRankMatching := by
  classical
  intro p w τ f g hptop hτ hf hg hcover happrox hdistinct hj hftail hgtail j t hjt
  obtain ⟨c, hc, hcomp⟩ := hj
  let d := drop g t
  have hd : 0 < d := hjt.1
  have hdmax : max (drop g t) 0 = d := max_eq_left hjt.1.le
  let m (n k : ℕ) : ℝ := ((w n k).2 : ℝ) / p n
  let q (n k : ℕ) : ℝ≥0 := (c n).symm (τ n k)
  have hqinj (n : ℕ) : Function.Injective (q n) :=
    (c n).symm.injective.comp (hτ n).injective
  have hpt : ∀ᶠ n in atTop, 0 < (p n : ℝ) := by
    filter_upwards [hptop.eventually_ge_atTop 1] with n hn
    exact_mod_cast (show 0 < p n from hn)
  have hrecip : Tendsto (fun n => (2 : ℝ) / p n) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp hptop
  have herr : ∀ ε > 0, ∀ᶠ n in atTop, ∀ s,
      |drop (f n) (c n s) - drop g s| ≤ ε := by
    intro ε hε
    filter_upwards [uniform_aligned_values hc hcomp hftail hgtail
      (ε / 2) (half_pos hε)] with n hn s
    have hb := K11RankedJumps.aligned_drop_dist_le (hf n) hg (c n) (le_refl s)
      (fun u _ => hn u)
    linarith
  have hmerr : ∀ ε > 0, ∀ᶠ n in atTop, ∀ k,
      |m n k - max (drop g (q n k)) 0| < ε := by
    intro ε hε
    filter_upwards [herr (ε / 2) (half_pos hε),
      hrecip.eventually (Iio_mem_nhds (half_pos hε))] with n hn hr k
    have h := hn (q n k)
    rw [show c n (q n k) = τ n k from (c n).apply_symm_apply _] at h
    have hm := happrox n k
    have hs := abs_max_sub_max_le_abs (drop (f n) (τ n k)) (drop g (q n k)) 0
    have hb := abs_sub_le (m n k) (max (drop (f n) (τ n k)) 0) (max (drop g (q n k)) 0)
    change (2 : ℝ) / p n < ε / 2 at hr
    linarith
  let k (n : ℕ) : ℕ :=
    if h : ∃ l, τ n l = c n t then Classical.choose h else 0
  have htime : ∀ᶠ n in atTop, τ n (k n) = c n t := by
    filter_upwards [herr (d / 2) (half_pos hd)] with n hn
    have hb := (abs_le.mp (hn t)).1
    have hpos : 0 < drop (f n) (c n t) := by linarith
    have he := hcover n (c n t) hpos
    simpa only [k, dite_eq_left he] using Classical.choose_spec he
  have hq : ∀ᶠ n in atTop, q n (k n) = t := by
    filter_upwards [htime] with n hn
    simp only [q, hn, (c n).symm_apply_apply]
  refine ⟨k, ?_, ?_, ?_⟩
  · obtain ⟨η, hη, hηd, hgap⟩ := exists_drop_gap hg hgtail hdistinct hd
    filter_upwards [hq, hpt, hmerr (η / 3) (by positivity),
      herr (d / 2) (half_pos hd)] with n hqn hpn hmn hdn
    have hmk : |m n (k n) - d| < η / 3 := by
      simpa only [hqn, hdmax] using hmn (k n)
    have hmkpos : 0 < m n (k n) := by
      have := (abs_lt.mp hmk).1
      linarith
    have hlt (l i : ℕ) : (w n l).2 < (w n i).2 ↔ m n l < m n i := by
      exact Nat.cast_lt.symm.trans (div_lt_div_iff_of_pos_right hpn).symm
    let S : Set ℕ :=
      {l | (w n (k n)).2 < (w n l).2 ∨ ((w n l).2 = (w n (k n)).2 ∧ l < k n)}
    let A : Set ℝ≥0 := {s | d < drop g s}
    have hmem (l : ℕ) : l ∈ S ↔ q n l ∈ A := by
      change (_ ∨ _) ↔ d < drop g (q n l)
      by_cases hl : l = k n
      · subst l
        simp [hqn, d]
      have hne : q n l ≠ t := fun he => hl (hqinj n (he.trans hqn.symm))
      have hgap' := hgap (q n l) hne
      have hm := abs_lt.mp (hmn l)
      have hk := abs_lt.mp hmk
      rw [le_abs] at hgap'
      by_cases hh : d < drop g (q n l)
      · rw [max_eq_left (hd.trans hh).le] at hgap' hm
        have hmark : m n (k n) < m n l := by rcases hgap' with h | h <;> linarith
        exact iff_of_true (Or.inl ((hlt _ _).mpr hmark)) hh
      · have hb : max (drop g (q n l)) 0 ≤ d := max_le (le_of_not_gt hh) hd.le
        have hmark : m n l < m n (k n) := by rcases hgap' with h | h <;> linarith
        have hnat := (hlt _ _).mpr hmark
        exact iff_of_false (fun h => h.elim hnat.not_gt fun he => hnat.ne he.1) hh
    have himage : q n '' S = A := by
      ext s
      constructor
      · rintro ⟨l, hl, rfl⟩
        exact (hmem l).mp hl
      · intro hs
        have hs' : d < drop g s := hs
        have hb := (abs_le.mp (hdn s)).1
        have hpos : 0 < drop (f n) (c n s) := by linarith
        obtain ⟨l, hl⟩ := hcover n (c n s) hpos
        have hls : q n l = s := by simp only [q, hl, (c n).symm_apply_apply]
        exact ⟨l, (hmem l).mpr (hls.symm ▸ hs), hls⟩
    have hrank : A.encard = j := by
      have he : A = {s | drop g t < drop g s ∨ (drop g s = drop g t ∧ s < t)} := by
        ext s
        change d < drop g s ↔ _ ∨ _
        refine ⟨Or.inl, ?_⟩
        rintro (hs | ⟨heq, hst⟩)
        · exact hs
        · exact (hst.ne (hdistinct t s hd heq.symm).symm).elim
      exact he ▸ hjt.2
    refine ⟨?_, ?_⟩
    · exact Nat.cast_pos.mp ((div_pos_iff_of_pos_right hpn).mp hmkpos)
    · exact ((hqinj n).encard_image S).symm.trans (himage ▸ hrank)
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hq, hmerr ε hε] with n hn hm
    simpa only [Real.dist_eq, hn, hdmax] using hm (k n)
  · have hct := hc.tendsto_at t
    exact (by simpa only [id_eq] using hct : Tendsto (fun n => c n t) atTop (𝓝 t))
      |>.congr' (Filter.EventuallyEq.symm htime)

end Lemma17Node
end PlanarMapsGrowthFragmentations
