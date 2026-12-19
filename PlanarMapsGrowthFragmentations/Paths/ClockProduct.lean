/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.ClockCommon
public import PlanarMapsGrowthFragmentations.Paths.ClockSubseq

/-!
# Joint `J₁` convergence with one common clock

The exact finite-clock criterion is assembled by diagonal selection of the interpolants from
`ClockCommon`. A compact common clock is extended to the whole nonnegative half-line. The
coordinate fixed-jump estimate then gives vector convergence for the finite supremum metric.
-/

@[expose] public section


open Filter Set Topology
open scoped NNReal BigOperators

namespace PlanarMapsGrowthFragmentations.K4Clocks

lemma strictMonoOn_commonEval {R H : ℝ≥0} (hRH : R ≤ H)
    (σ : BGW.Skorokhod.TimeChange (H : ℝ)) {s t : ℝ≥0}
    (hs : s ≤ R) (ht : t ≤ R) (hst : s < t) :
    commonEval σ s (hs.trans hRH) < commonEval σ t (ht.trans hRH) := by
  rw [← NNReal.coe_lt_coe]
  exact σ.strictMono hst

lemma commonEval_le {H : ℝ≥0} (σ : BGW.Skorokhod.TimeChange (H : ℝ))
    {t : ℝ≥0} (ht : t ≤ H) : commonEval σ t ht ≤ H := by
  exact (σ ⟨t, t.2, ht⟩).2.2

lemma commonEval_zero {H : ℝ≥0} (hH : 0 ≤ H)
    (σ : BGW.Skorokhod.TimeChange (H : ℝ)) : commonEval σ 0 hH = 0 := by
  apply NNReal.eq
  change (σ ⟨0, le_rfl, hH⟩ : ℝ) = 0
  have hz := BGW.Skorokhod.TimeChange.apply_zero σ hH
  exact congrArg Subtype.val hz

noncomputable def extendCommonFun {R H : ℝ≥0} (hRH : R ≤ H)
    (σ : BGW.Skorokhod.TimeChange (H : ℝ)) (t : ℝ≥0) : ℝ≥0 :=
  if ht : t ≤ R then commonEval σ t (ht.trans hRH)
  else commonEval σ R hRH + (t - R)

lemma extendCommonFun_of_le {R H : ℝ≥0} (hRH : R ≤ H)
    (σ : BGW.Skorokhod.TimeChange (H : ℝ)) {t : ℝ≥0} (ht : t ≤ R) :
    extendCommonFun hRH σ t = commonEval σ t (ht.trans hRH) := by
  simp [extendCommonFun, ht]

lemma extendCommonFun_of_gt {R H : ℝ≥0} (hRH : R ≤ H)
    (σ : BGW.Skorokhod.TimeChange (H : ℝ)) {t : ℝ≥0} (ht : R ≤ t) :
    extendCommonFun hRH σ t = commonEval σ R hRH + (t - R) := by
  by_cases h : t ≤ R
  · have heq : t = R := le_antisymm h ht
    subst t
    simp [extendCommonFun_of_le hRH σ h]
  · simp [extendCommonFun, h]

lemma strictMono_extendCommonFun {R H : ℝ≥0} (hRH : R ≤ H)
    (σ : BGW.Skorokhod.TimeChange (H : ℝ)) : StrictMono (extendCommonFun hRH σ) := by
  intro a b hab
  by_cases hb : b ≤ R
  · have ha : a ≤ R := hab.le.trans hb
    rw [extendCommonFun_of_le hRH σ ha, extendCommonFun_of_le hRH σ hb]
    exact strictMonoOn_commonEval hRH σ ha hb hab
  · have hRb : R < b := lt_of_not_ge hb
    rw [extendCommonFun_of_gt hRH σ hRb.le]
    by_cases ha : a ≤ R
    · rw [extendCommonFun_of_le hRH σ ha]
      have hle : commonEval σ a (ha.trans hRH) ≤ commonEval σ R hRH := by
        by_cases h : a = R
        · subst a; exact le_rfl
        · exact (strictMonoOn_commonEval hRH σ ha le_rfl
            (lt_of_le_of_ne ha h)).le
      have hpos : 0 < b - R := tsub_pos_of_lt hRb
      exact lt_of_le_of_lt hle (lt_add_of_pos_right _ hpos)
    · have hRa : R ≤ a := (lt_of_not_ge ha).le
      rw [extendCommonFun_of_gt hRH σ hRa]
      simpa only [add_comm] using add_lt_add_left (tsub_lt_tsub_right_of_le hRa hab)
        (commonEval σ R hRH)

lemma surjective_extendCommonFun {R H : ℝ≥0} (hRH : R ≤ H)
    (σ : BGW.Skorokhod.TimeChange (H : ℝ)) : Function.Surjective (extendCommonFun hRH σ) := by
  have hH : 0 ≤ H := (zero_le : (0 : ℝ≥0) ≤ R).trans hRH
  intro y
  by_cases hy : y ≤ commonEval σ R hRH
  · let yr : Set.Icc (0 : ℝ) (H : ℝ) := ⟨y, y.2, hy.trans (by
      exact_mod_cast commonEval_le σ hRH)⟩
    obtain ⟨p, hp⟩ := σ.surjective yr
    let pt : ℝ≥0 := ⟨p, p.2.1⟩
    have hpR : (p : ℝ) ≤ (R : ℝ) := by
      by_contra! hR
      have hlt : commonEval σ R hRH < commonEval σ pt p.2.2 := by
        rw [← NNReal.coe_lt_coe]
        exact σ.strictMono hR
      have hval : commonEval σ pt p.2.2 = y := by
        apply NNReal.eq
        change (σ p : ℝ) = (y : ℝ)
        exact congrArg Subtype.val hp
      exact (not_le_of_gt hlt) (hval ▸ hy)
    have hptR : pt ≤ R := by exact_mod_cast hpR
    refine ⟨pt, ?_⟩
    rw [extendCommonFun_of_le hRH σ hptR]
    apply NNReal.eq
    change (σ p : ℝ) = (y : ℝ)
    exact congrArg Subtype.val hp
  · have hcy : commonEval σ R hRH ≤ y := (lt_of_not_ge hy).le
    refine ⟨R + (y - commonEval σ R hRH), ?_⟩
    have hRt : R ≤ R + (y - commonEval σ R hRH) := le_add_of_nonneg_right zero_le
    rw [extendCommonFun_of_gt hRH σ hRt]
    simp only [add_tsub_cancel_left]
    exact add_tsub_cancel_of_le hcy

/-- Extend a finite common clock to an order isomorphism of the nonnegative half-line. -/
noncomputable def extendCommonClock {R H : ℝ≥0} (hRH : R ≤ H)
    (σ : BGW.Skorokhod.TimeChange (H : ℝ)) : ℝ≥0 ≃o ℝ≥0 :=
  (strictMono_extendCommonFun hRH σ).orderIsoOfSurjective _ (surjective_extendCommonFun hRH σ)

@[simp] theorem extendCommonClock_apply {R H : ℝ≥0} (hRH : R ≤ H)
    (σ : BGW.Skorokhod.TimeChange (H : ℝ)) (t : ℝ≥0) :
    extendCommonClock hRH σ t = extendCommonFun hRH σ t := rfl


lemma dist_extendCommonClock {R H : ℝ≥0} (hRH : R ≤ H)
    (σ : BGW.Skorokhod.TimeChange (H : ℝ)) {ε : ℝ}
    (h : ∀ (t : ℝ≥0) (ht : t ≤ R), dist (commonEval σ t (ht.trans hRH)) t < ε)
    (t : ℝ≥0) : dist t (extendCommonClock hRH σ t) < ε := by
  by_cases ht : t ≤ R
  · simpa only [extendCommonClock_apply, extendCommonFun_of_le hRH σ ht] using (by simpa only [dist_comm] using h t ht)
  · have hRt : R ≤ t := (lt_of_not_ge ht).le
    have heq : dist t (extendCommonClock hRH σ t) = dist R (commonEval σ R hRH) := by
      rw [extendCommonClock_apply, extendCommonFun_of_gt hRH σ hRt,
        NNReal.dist_eq, NNReal.dist_eq]
      simp only [NNReal.coe_add, NNReal.coe_sub hRt]
      congr 1
      ring
    rw [heq]
    exact (by simpa only [dist_comm] using h R le_rfl)


noncomputable def selectedAlignedPath {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℕ → ℝ≥0 → ℝ) (C : ι → ℕ → ℝ≥0 ≃o ℝ≥0) : ι → ℕ → ℝ≥0 → ℝ :=
  fun i n t => f i n (C i n t)

/-- General exact common-clock criterion for a finite family of real paths. -/
theorem j1Tendsto_pi_of_common_clock_matching
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℕ → ℝ≥0 → ℝ} {G : ι → ℝ≥0 → ℝ}
    (hf : ∀ i, J1Tendsto (f i) (G i)) (hG : ∀ i, IsCadlag (G i))
    (hmatch : ∀ (i j : ι) (t : ℝ≥0), G i t - Function.leftLim (G i) t ≠ 0 →
      G j t - Function.leftLim (G j) t ≠ 0 → ∀ᶠ n in atTop,
        (Classical.choose (hf i)) n t = (Classical.choose (hf j)) n t) :
    J1Tendsto (fun n t i => f i n t) (fun t i => G i t) := by
  classical
  let C : ι → ℕ → ℝ≥0 ≃o ℝ≥0 := fun i => Classical.choose (hf i)
  have hCs (i : ι) := Classical.choose_spec (hf i)
  have hC (i : ι) : TendstoUniformly (fun n t => C i n t) id atTop := (hCs i).1
  have hpath (i : ι) := (hCs i).2
  have hm : ∀ (i j : ι) (t : ℝ≥0), G i t - Function.leftLim (G i) t ≠ 0 →
      G j t - Function.leftLim (G j) t ≠ 0 → ∀ᶠ n in atTop, C i n t = C j n t := hmatch
  apply j1Tendsto_of_eventually_exists_clock
  intro ε hε R
  let H : ℝ≥0 := R + 2
  have hRH : R ≤ H := by dsimp [H]; exact le_add_of_nonneg_right zero_le_two
  let P : ℕ → ℝ → Prop := fun n η => ∃ σ : BGW.Skorokhod.TimeChange (H : ℝ),
      (∀ (t : ℝ≥0) (ht : t ∈ Iic R),
        dist (commonEval σ t ((Set.mem_Iic.mp ht).trans hRH)) t < η) ∧
      ∀ i, ∀ (t : ℝ≥0) (ht : t ∈ Iic R), η < |G i t - Function.leftLim (G i) t| →
        (C i n).symm (commonEval σ t ((Set.mem_Iic.mp ht).trans hRH)) = t
  let Q : ℕ → ℕ → Prop := fun n k => k = 0 ∨ P n (1 / (k + 1 : ℝ))
  let K : ℕ → ℕ := fun n => Nat.findGreatest (Q n) n
  let D : ℕ → BGW.Skorokhod.TimeChange (H : ℝ) := fun n =>
    if hn : P n (1 / (K n + 1 : ℝ)) then Classical.choose hn else OrderIso.refl _
  have hQzero (n : ℕ) : Q n 0 := Or.inl rfl
  have hP (k : ℕ) : ∀ᶠ n in atTop, Q n (k + 1) := by
    apply (eventually_exists_common_clock_matching hG hC hm
      (show 0 < 1 / (k + 1 + 1 : ℝ) by positivity)).mono
    intro n hn
    exact Or.inr (by simpa only [Nat.cast_add, Nat.cast_one] using hn)
  have hKspec (n : ℕ) : Q n (K n) :=
    Nat.findGreatest_spec (Nat.zero_le n) (hQzero n)
  have hKtop : Tendsto K atTop atTop := by
    apply tendsto_atTop.2
    intro k
    by_cases hk : k = 0
    · exact Eventually.of_forall fun n => by simp [hk]
    · filter_upwards [hP (k - 1), eventually_ge_atTop k] with n hn hkn
      have hn' : Q n k := by simpa only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk)] using hn
      exact Nat.le_findGreatest hkn hn'
  have hDspec (n : ℕ) (hK : 0 < K n) :
      (∀ (t : ℝ≥0) (ht : t ∈ Iic R),
        dist (commonEval (D n) t ((Set.mem_Iic.mp ht).trans hRH)) t < 1 / (K n + 1 : ℝ)) ∧
      ∀ i, ∀ (t : ℝ≥0) (ht : t ∈ Iic R),
        1 / (K n + 1 : ℝ) < |G i t - Function.leftLim (G i) t| →
          (C i n).symm (commonEval (D n) t ((Set.mem_Iic.mp ht).trans hRH)) = t := by
    have hn : P n (1 / (K n + 1 : ℝ)) := (hKspec n).resolve_left (Nat.pos_iff_ne_zero.mp hK)
    simp only [D, dite_eq_left hn]
    exact Classical.choose_spec hn
  have hD (η : ℝ) (hη : 0 < η) : ∀ᶠ n in atTop,
      (∀ (t : ℝ≥0) (ht : t ∈ Iic R),
        dist (commonEval (D n) t ((Set.mem_Iic.mp ht).trans hRH)) t < η) ∧
      ∀ i, ∀ (t : ℝ≥0) (ht : t ∈ Iic R), η < |G i t - Function.leftLim (G i) t| →
        (C i n).symm (commonEval (D n) t ((Set.mem_Iic.mp ht).trans hRH)) = t := by
    have hrecip : Tendsto (fun k : ℕ => 1 / (k + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hKreal : Tendsto (fun k => (K k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hKtop
    have hrecipK := hrecip.comp hKtop
    filter_upwards [hrecipK.eventually (Iio_mem_nhds hη),
      hKtop.eventually_ge_atTop 1, hKreal.eventually_ge_atTop ((R : ℝ) + 1)] with
      n hr hkn hnR
    have hKpos : 0 < K n := by
      have hreal : (1 : ℝ) ≤ (K n : ℝ) := by
        have hrr : (1 : ℝ) ≤ (R : ℝ) + 1 := le_add_of_nonneg_left R.2
        exact hrr.trans hnR
      have hn1 : 1 ≤ K n := by exact_mod_cast hreal
      omega
    have hd := hDspec n hKpos
    have hδ : 1 / (K n + 1 : ℝ) < η := by simpa only [Function.comp_def] using hr
    exact ⟨fun t ht => (hd.1 t ht).trans hδ,
      fun i t ht hjt => hd.2 i t ht (hδ.trans hjt)⟩
  let ρ : ι → ℕ → ℝ≥0 → ℝ≥0 := fun i n t =>
    if ht : t ≤ R then (C i n).symm (commonEval (D n) t (ht.trans hRH)) else (C i n).symm t
  have hρ_of_le (i : ι) (n : ℕ) {t : ℝ≥0} (ht : t ≤ R) :
      ρ i n t = (C i n).symm (commonEval (D n) t (ht.trans hRH)) := by
    simp [ρ, ht]
  have hρstrict (i : ι) (n : ℕ) : StrictMonoOn (ρ i n) (Iic R) := by
    intro s hs t ht hst
    rw [hρ_of_le i n (Set.mem_Iic.mp hs), hρ_of_le i n (Set.mem_Iic.mp ht)]
    apply (C i n).symm.strictMono
    rw [← NNReal.coe_lt_coe]
    exact (D n).strictMono hst
  have hρbound (i : ι) : ∀ᶠ n in atTop, ∀ t ∈ Iic R, ρ i n t ∈ Iic H := by
    have hic := tendstoUniformly_orderIso_symm (hC i)
    rw [Metric.tendstoUniformly_iff] at hic
    filter_upwards [hD 1 zero_lt_one, hic 1 zero_lt_one] with n hd hn t ht
    have hc := hd.1 t ht
    rw [hρ_of_le i n (Set.mem_Iic.mp ht)]
    have hinv := hn (commonEval (D n) t ((Set.mem_Iic.mp ht).trans hRH))
    have hc : |(commonEval (D n) t ((Set.mem_Iic.mp ht).trans hRH) : ℝ) - (t : ℝ)| < 1 := by
      simpa only [NNReal.dist_eq] using hc
    have hinv : |(commonEval (D n) t ((Set.mem_Iic.mp ht).trans hRH) : ℝ) -
      ((C i n).symm (commonEval (D n) t ((Set.mem_Iic.mp ht).trans hRH)) : ℝ)| < 1 := by
      simpa only [NNReal.dist_eq, id_eq] using hinv
    have htR : (t : ℝ) ≤ (R : ℝ) := by exact_mod_cast Set.mem_Iic.mp ht
    change (C i n).symm (commonEval (D n) t ((Set.mem_Iic.mp ht).trans hRH)) ≤ H
    rw [← NNReal.coe_le_coe]
    dsimp only [H]
    push_cast
    linarith [(abs_lt.mp hc).2, (abs_lt.mp hinv).1]
  have hρclock (i : ι) : ∀ η > 0, ∀ᶠ n in atTop, ∀ t ∈ Iic R,
      dist (ρ i n t) t < η := by
    intro η hη
    have hic := tendstoUniformly_orderIso_symm (hC i)
    rw [Metric.tendstoUniformly_iff] at hic
    filter_upwards [hD (η / 2) (half_pos hη), hic (η / 2) (half_pos hη)] with n hd hn t ht
    have hc := hd.1 t ht
    have hinv := hn (commonEval (D n) t ((Set.mem_Iic.mp ht).trans hRH))
    rw [hρ_of_le i n (Set.mem_Iic.mp ht)]
    have hinv' : dist ((C i n).symm (commonEval (D n) t ((Set.mem_Iic.mp ht).trans hRH)))
        (commonEval (D n) t ((Set.mem_Iic.mp ht).trans hRH)) < η / 2 := by
      rw [dist_comm]
      simpa only [id_eq] using hinv
    calc
      dist ((C i n).symm (commonEval (D n) t ((Set.mem_Iic.mp ht).trans hRH))) t ≤
          dist ((C i n).symm (commonEval (D n) t ((Set.mem_Iic.mp ht).trans hRH)))
            (commonEval (D n) t ((Set.mem_Iic.mp ht).trans hRH)) +
          dist (commonEval (D n) t ((Set.mem_Iic.mp ht).trans hRH)) t := dist_triangle _ _ _
      _ < η / 2 + η / 2 := add_lt_add hinv' hc
      _ = η := add_halves η
  have hY (i : ι) (θ : ℝ) (hθ : 0 < θ) : ∀ᶠ n in atTop,
      ∀ t ∈ Iic H, dist (G i t) (f i n (C i n t)) < θ := by
    have hp := hpath i H
    rw [Metric.tendstoUniformlyOn_iff] at hp
    exact hp θ hθ
  have hmove (i : ι) : ∀ᶠ n in atTop, ∀ t ∈ Iic R,
      dist (G i (ρ i n t)) (G i t) < ε / 2 := by
    have hm := eventually_dist_comp_lt_of_fixed_large_jumps_on hRH (hG i)
      (show 0 < ε / 4 by positivity) (hρclock i) (hρstrict i) (hρbound i)
      (fun t ht hjt => (hD (ε / 4) (by positivity)).mono fun n hn => by
        rw [hρ_of_le i n (Set.mem_Iic.mp ht)]
        exact hn.2 i t ht hjt)
      (show ε / 4 < ε / 2 by linarith)
    exact hm.mono fun n hn t ht => by simpa only [Real.dist_eq] using hn t ht
  filter_upwards [hD ε hε, Filter.eventually_all.mpr hρbound,
    Filter.eventually_all.mpr (fun i => hY i (ε / 4) (by positivity)),
    Filter.eventually_all.mpr hmove] with n hd hb hy hm
  let c := extendCommonClock hRH (D n)
  refine ⟨c, ?_, ?_⟩
  · intro t
    exact dist_extendCommonClock hRH (D n) (fun s hs => by
      simpa only [dist_comm] using hd.1 s (Set.mem_Iic.mpr hs)) t
  · intro t ht
    apply (dist_pi_lt_iff hε).mpr
    intro i
    have hib : ρ i n t ∈ Iic H := hb i t ht
    have hρt : ρ i n t = (C i n).symm (commonEval (D n) t ((Set.mem_Iic.mp ht).trans hRH)) :=
      hρ_of_le i n (Set.mem_Iic.mp ht)
    have hm := hm i t ht
    have hy := hy i (ρ i n t) hib
    have hraw : f i n (c t) = f i n (commonEval (D n) t ((Set.mem_Iic.mp ht).trans hRH)) := by
      change f i n (extendCommonClock hRH (D n) t) = _
      rw [extendCommonClock_apply, extendCommonFun_of_le hRH _ (Set.mem_Iic.mp ht)]
    have hfirst : dist (G i t) (G i (ρ i n t)) < ε / 2 := by
      rw [dist_comm, Real.dist_eq]
      exact hm
    have hsecond : dist (G i (ρ i n t)) (f i n (c t)) < ε / 4 := by
      rw [hraw]
      have harg : C i n (ρ i n t) = commonEval (D n) t ((Set.mem_Iic.mp ht).trans hRH) := by
        rw [hρt, OrderIso.apply_symm_apply]
      rw [← harg]
      exact hy
    linarith [dist_triangle (G i t) (G i (ρ i n t)) (f i n (c t))]

end PlanarMapsGrowthFragmentations.K4Clocks

