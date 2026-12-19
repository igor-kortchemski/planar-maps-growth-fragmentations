/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.MainStatements
public import BGW.Probability.TimeChange.AbsorptionTail
public import Mathlib.Probability.ConditionalExpectation
public import PlanarMapsGrowthFragmentations.Proofs.XiCharacteristicFunction

/-!
# Drift of the driving paths
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.Xi

/-- The project jump measure satisfies the hypotheses of the stopped-chain library. -/
theorem isLevyMeasure : SelfSimilarMarkovChains.IsLevyMeasure levyMeasure :=
  ⟨valid_triple.1, valid_triple.2.1, valid_triple.2.2.1,
    valid_triple.2.2.2.lintegral_lt_top⟩

private theorem package_charExponent (l : ℝ) :
    SelfSimilarMarkovChains.charExponent 0 drift levyMeasure l = exponent (Complex.I * l) := by
  unfold SelfSimilarMarkovChains.charExponent exponent
  simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, zero_div, neg_zero, Complex.ofReal_zero,
    zero_add]
  rw [show Complex.I * (drift : ℂ) * l = Complex.I * l * drift by ring]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_mem_levyMeasure] with y hy
  rw [indicator_of_mem
    (show y ∈ Icc (-1 : ℝ) 1 from ⟨hy.1.le, hy.2.le.trans zero_le_one⟩)]
  simp [kernel]

/-- A driver admits an indistinguishable modification satisfying the library's Lévy predicate. -/
theorem exists_isLevy_modification {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ) :
    ∃ Z : ℝ≥0 → Ω → ℝ, (∀ᵐ ω ∂μ, ∀ t, Z t ω = ξ ω t) ∧
      SelfSimilarMarkovChains.IsLevy 0 drift levyMeasure Z μ := by
  classical
  have hn : μ {ω | ¬ (IsCadlag (ξ ω) ∧ ξ ω 0 = 0)} = 0 := ae_iff.mp (hξ.cadlag.and hξ.zero)
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null hn
  let Z (t : ℝ≥0) (ω : Ω) := if ω ∈ N then 0 else ξ ω t
  have hv : ∀ᵐ ω ∂μ, ∀ t, Z t ω = ξ ω t := by
    have hne : ∀ᵐ ω ∂μ, ω ∉ N := ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hN0)
    exact hne.mono fun ω hω t => ite_eq_right hω
  have hgood (ω : Ω) (hω : ω ∉ N) : IsCadlag (ξ ω) ∧ ξ ω 0 = 0 :=
    not_not.mp fun hb => hω (hN hb)
  refine ⟨Z, hv, ⟨fun t => measurable_const.ite hNm (hξ.measurable t), ?_, ?_, ?_, ?_⟩⟩
  · intro ω
    by_cases hω : ω ∈ N
    · simpa only [Z, ite_eq_left hω] using (IsCadlag.const (X := ℝ≥0) (c := (0 : ℝ)))
    · simpa only [Z, ite_eq_right hω] using (hgood ω hω).1
  · intro ω
    by_cases hω : ω ∈ N
    · exact ite_eq_left hω
    · exact (ite_eq_right hω).trans (hgood ω hω).2
  · intro n t ht
    exact (hξ.indep n t ht).congr (fun i => hv.mono fun ω hω => by simp only [hω])
  · intro s t hst l
    have ha : (fun ω => Z t ω - Z s ω) =ᵐ[μ] (fun ω => ξ ω t - ξ ω s) :=
      hv.mono fun ω hω => by simp only [hω]
    have hm : Measurable (fun ω => ξ ω t - ξ ω s) :=
      (hξ.measurable t).sub (hξ.measurable s)
    rw [Measure.map_congr ha, ← complexMGF_mul_I hm.aemeasurable, package_charExponent,
      mul_comm Complex.I]
    exact complexMGF_increment hξ hst (show (l * Complex.I).re ≥ 0 by simp [Complex.mul_re])

section

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {ξ : ℝ≥0 → Ω → ℝ}

private theorem indep_increment_past [IsProbabilityMeasure ν]
    (hξ : SelfSimilarMarkovChains.IsLevy 0 drift levyMeasure ξ ν) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => ξ t ω - ξ s ω) inferInstance)
      (SelfSimilarMarkovChains.pathFiltration ξ hξ.measurable s) ν := by
  classical
  let m (r : ℝ≥0) : MeasurableSpace Ω := MeasurableSpace.comap (ξ r) inferInstance
  let mΔ (_ : Unit) : MeasurableSpace Ω :=
    MeasurableSpace.comap (fun ω => ξ t ω - ξ s ω) (inferInstance : MeasurableSpace ℝ)
  let M (S : Finset (Iic s)) := ⨆ r ∈ S, m r
  have hmΔ : mΔ () ≤ ‹MeasurableSpace Ω› := ((hξ.measurable t).sub (hξ.measurable s)).comap_le
  have hM : Monotone M := fun _ _ h => biSup_mono fun _ hr => h hr
  have hMle (S : Finset (Iic s)) : M S ≤ ‹MeasurableSpace Ω› :=
    iSup₂_le fun r _ => (hξ.measurable r).comap_le
  have hsup : (⨆ S, M S) = SelfSimilarMarkovChains.pathFiltration ξ hξ.measurable s := by
    change (⨆ S, M S) = ⨆ r ≤ s, m r
    apply le_antisymm
    · exact iSup_le fun S => iSup₂_le fun r _ => le_iSup_of_le r.1
        (le_iSup (fun _ : r.1 ≤ s => m r.1) r.2)
    · refine iSup₂_le fun r hr => ?_
      let p : Iic s := ⟨r, hr⟩
      have hsingle : m r ≤ M {p} :=
        le_iSup_of_le p (le_iSup (fun _ : p ∈ ({p} : Finset (Iic s)) => m r)
          (Finset.mem_singleton_self p))
      exact hsingle.trans (le_iSup M ({p} : Finset (Iic s)))
  change Indep (mΔ ()) (SelfSimilarMarkovChains.pathFiltration ξ hξ.measurable s) ν
  rw [← hsup]
  apply Indep.symm
  apply indep_iSup_of_monotone _ hMle hmΔ hM
  intro S
  let N := S.card
  let e (i : Fin N) : ℝ≥0 := (S.orderEmbOfFin rfl i).1
  have he : Monotone e := fun _ _ hij => (S.orderEmbOfFin rfl).monotone hij
  have hes (i : Fin N) : e i ≤ s := (S.orderEmbOfFin rfl i).2
  -- Include the sample times in order between time zero and the two increment endpoints.
  let τ : ℕ → ℝ≥0
    | 0 => 0
    | k + 1 => if h : k < N then e ⟨k, h⟩ else if k = N then s else t
  have hτ : Monotone τ := by
    apply monotone_nat_of_le_succ
    intro k
    cases k with
    | zero => exact bot_le
    | succ k =>
      change (if h : k < N then e ⟨k, h⟩ else if k = N then s else t) ≤
        (if h : k + 1 < N then e ⟨k + 1, h⟩ else if k + 1 = N then s else t)
      split_ifs <;> first | exact he (Nat.le_succ _) | exact hes _ |
        exact (hes _).trans hst | exact hst | exact le_rfl | omega
  let d (k : ℕ) (ω : Ω) := ξ (τ (k + 1)) ω - ξ (τ k) ω
  let md (k : ℕ) : MeasurableSpace Ω := MeasurableSpace.comap (d k) inferInstance
  let m₁ (_ : Unit) : MeasurableSpace Ω := ⨆ k ∈ Iio (N + 1), md k
  have hmd (k : ℕ) : md k ≤ ‹MeasurableSpace Ω› :=
    ((hξ.measurable _).sub (hξ.measurable _)).comap_le
  have hind := indep_iSup_of_disjoint hmd (hξ.indep.nat hτ).iIndep
    (S := Iio (N + 1)) (T := {N + 1}) (by simp [Set.disjoint_singleton_right])
  have hlast : md (N + 1) = mΔ () := by
    have hs : τ (N + 1) = s := by simp [τ]
    have ht : τ (N + 1 + 1) = t := by simp [τ]
    simp only [md, d, hs, ht, mΔ]
  have hright : mΔ () ≤ ⨆ k ∈ ({N + 1} : Set ℕ), md k :=
    hlast ▸ le_iSup_of_le (N + 1)
      (le_iSup (fun _ : N + 1 ∈ ({N + 1} : Set ℕ) => md (N + 1)) (mem_singleton _))
  have htel (k : ℕ) (hk : k ≤ N + 1) : @Measurable Ω ℝ (m₁ ()) _ (ξ (τ k)) := by
    induction k with
    | zero =>
      have hz : ξ (τ 0) = fun _ => 0 := funext hξ.zero
      rw [hz]
      exact measurable_const
    | succ k ih =>
      have hdk : @Measurable Ω ℝ (m₁ ()) _ (d k) :=
        measurable_iff_comap_le.mpr (le_iSup_of_le k (le_iSup_of_le
          (show k ∈ Iio (N + 1) from Nat.lt_of_succ_le hk) le_rfl))
      have hsum : ξ (τ (k + 1)) = fun ω => d k ω + ξ (τ k) ω := by
        funext ω
        exact (sub_add_cancel _ _).symm
      rw [hsum]
      exact hdk.add (ih (Nat.le_of_succ_le hk))
  have hleft : M S ≤ m₁ () := by
    refine iSup₂_le fun r hr => ?_
    have hr' : r ∈ range (S.orderEmbOfFin (show S.card = N from rfl)) := by
      rwa [Finset.range_orderEmbOfFin]
    obtain ⟨i, hi⟩ := hr'
    have htime : τ ((i : ℕ) + 1) = r := by
      simp only [τ, dite_eq_left i.isLt, e]
      exact congrArg Subtype.val hi
    have hh := htel ((i : ℕ) + 1) (by omega)
    rw [htime] at hh
    exact hh.comap_le
  exact indep_of_indep_of_le hind hleft hright

private theorem current_measurable
    (hξ : SelfSimilarMarkovChains.IsLevy 0 drift levyMeasure ξ ν) (s : ℝ≥0) :
    @Measurable Ω ℝ (SelfSimilarMarkovChains.pathFiltration ξ hξ.measurable s) _ (ξ s) :=
  measurable_iff_comap_le.mpr (le_iSup_of_le s (le_iSup_of_le
    (le_rfl : s ≤ s) le_rfl))

end

private theorem psi_one : Psi 1 = -(8 / 3) := by
  unfold Psi
  have hzero : (∫ x, (x ^ (1 : ℝ) - 1 + 1 * (1 - x)) ∂nu) = 0 := by
    simp
  rw [hzero]
  ring

/-- Every driver tends to minus infinity almost surely. -/
theorem ae_tendsto_atBot {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ) :
    ∀ᵐ ω ∂μ, Tendsto (ξ ω) atTop atBot := by
  obtain ⟨Z, hv, hZ⟩ := exists_isLevy_modification hξ
  let c : ℝ := 8 / 3
  let Y (t : ℝ≥0) (ω : Ω) := Z t ω + c * t
  let F := SelfSimilarMarkovChains.pathFiltration Z hZ.measurable
  let W (t : ℝ≥0) (ω : Ω) := Real.exp (Y t ω)
  have he (s t : ℝ≥0) (hst : s ≤ t) :
      (∫ ω, Real.exp (Y t ω - Y s ω) ∂μ) = 1 := by
    have hmgf := hξ.laplace s t hst 1 zero_le_one
    rw [psi_one] at hmgf
    simp only [mgf, one_mul] at hmgf
    calc
      _ = ∫ ω, Real.exp (c * ((t : ℝ) - s)) * Real.exp (ξ ω t - ξ ω s) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hv] with ω hω
        rw [← Real.exp_add]
        congr 1
        dsimp only [Y]
        rw [hω, hω]
        ring
      _ = 1 := by rw [integral_const_mul, hmgf, ← Real.exp_add]; simp [c, mul_comm]
  have hi (s t : ℝ≥0) (hst : s ≤ t) :
      Integrable (fun ω => Real.exp (Y t ω - Y s ω)) μ := by
    by_contra hn
    exact zero_ne_one ((integral_undef hn).symm.trans (he s t hst))
  have h0 (ω : Ω) : Y 0 ω = 0 := by simp [Y, hZ.zero]
  have hiW (t : ℝ≥0) : Integrable (W t) μ := by
    simpa only [h0, sub_zero] using hi 0 t zero_le
  have had (t : ℝ≥0) : StronglyMeasurable[F t] (W t) :=
    ((current_measurable hZ t).add_const _).exp.stronglyMeasurable
  have hmart : Martingale W F μ := by
    refine ⟨had, fun s t hst => ?_⟩
    let Δ (ω : Ω) := Real.exp (Y t ω - Y s ω)
    let mΔ (_ : Unit) := MeasurableSpace.comap (fun ω => Z t ω - Z s ω) inferInstance
    have hm : StronglyMeasurable[mΔ ()] Δ := by
      have hh : @Measurable Ω ℝ (mΔ ()) _ (fun ω => Z t ω - Z s ω) := comap_measurable _
      convert (hh.add_const (c * ((t : ℝ) - s))).exp.stronglyMeasurable using 1
      funext ω
      change Real.exp (Y t ω - Y s ω) = _
      simp only [Y]
      congr 1
      ring
    have hp : W s * Δ = W t := by
      funext ω
      change Real.exp (Y s ω) * Real.exp (Y t ω - Y s ω) = Real.exp (Y t ω)
      rw [← Real.exp_add]
      congr 1
      ring
    have hcond := condExp_indep_eq (m₁ := mΔ ()) (m₂ := F s)
      ((hZ.measurable t).sub (hZ.measurable s)).comap_le (F.le s) hm
      (indep_increment_past hZ hst)
    rw [← hp]
    refine (condExp_mul_of_stronglyMeasurable_left (had s) (hp.symm ▸ hiW t) (hi s t hst)).trans ?_
    filter_upwards [hcond] with ω hω
    change W s ω * μ[Δ | F s] ω = W s ω
    rw [hω]
    change W s ω * (∫ w, Real.exp (Y t w - Y s w) ∂μ) = W s ω
    rw [he s t hst, mul_one]
  have hright : ∀ᵐ ω ∂μ, IsRightContinuous (fun t => Y t ω) := by
    exact ae_of_all _ fun ω => (hZ.cadlag ω).1.add
      (continuous_const.mul NNReal.continuous_coe).isRightContinuous
  let bad : Set Ω := {ω | ∀ n : ℕ, ∃ t, (n : ℝ) < Y t ω}
  have hbad : μ.real bad = 0 := by
    apply le_antisymm _ measureReal_nonneg
    apply ge_of_tendsto (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)))
    apply Eventually.of_forall
    intro n
    have hs : Supermartingale (fun t ω => Real.exp (1 * Y t ω)) F μ := by
      simpa only [one_mul] using hmart.supermartingale
    have hcross := BGW.Probability.TimeChange.measureReal_exists_lt_le_exp zero_le_one
      hs (ae_of_all _ h0) hright (n : ℝ)
    change μ.real bad ≤ Real.exp (-(n : ℝ))
    exact (measureReal_mono (show bad ⊆ {ω | ∃ t, (n : ℝ) < Y t ω} from
      fun ω hω => hω n)).trans (by simpa only [one_mul] using hcross)
  have hgood : ∀ᵐ ω ∂μ, ω ∉ bad := ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using
    (measureReal_eq_zero_iff (measure_ne_top μ bad)).mp hbad)
  filter_upwards [hgood, hv] with ω hω heq
  change ¬ (∀ n : ℕ, ∃ t, (n : ℝ) < Y t ω) at hω
  push Not at hω
  obtain ⟨N, hN⟩ := hω
  have hl : Tendsto (fun t : ℝ≥0 => (N : ℝ) - c * t) atTop atBot := by
    have hc : 0 < c := by norm_num [c]
    apply tendsto_atBot.mpr
    intro r
    have hlim := (NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop hc
    filter_upwards [tendsto_atTop.mp hlim ((N : ℝ) - r)] with t ht
    change (N : ℝ) - r ≤ c * t at ht
    linarith
  apply tendsto_atBot_mono _ hl
  intro t
  have hh := hN t
  dsimp only [Y] at hh
  rw [heq] at hh
  linarith

end PlanarMapsGrowthFragmentations.Xi
