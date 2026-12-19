/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.CellMoments
public import PlanarMapsGrowthFragmentations.Limit.ExponentsDrift
public import PlanarMapsGrowthFragmentations.Limit.CellScale

/-!
# Supremum estimates for one cell

The first results extend negativity of the Laplace exponent through exponent three, by a convexity
estimate on the dislocation integral.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open NNRat
open scoped ENNReal NNReal NNRat

namespace PlanarMapsGrowthFragmentations.CellSup

/-- Convexity in the exponent bounds the dislocation integrand by its value at exponent three. -/
private theorem rpow_sub_add_le_cubic {x q : ℝ} (hx : 0 < x) (_hx1 : x ≤ 1)
    (hq : 1 ≤ q) (hq3 : q ≤ 3) :
    x ^ q - 1 + q * (1 - x) ≤
      ((q - 1) / 2) * (x ^ (3 : ℕ) - 1 + 3 * (1 - x)) := by
  have hconv := (convexOn_rpow_left hx).2 (Set.mem_univ (1 : ℝ))
    (Set.mem_univ (3 : ℝ)) (show 0 ≤ (3 - q) / 2 by linarith)
    (show 0 ≤ (q - 1) / 2 by linarith) (show (3 - q) / 2 + (q - 1) / 2 = 1 by ring)
  simp only [smul_eq_mul, mul_one, Real.rpow_one] at hconv
  have heq : (3 - q) / 2 + (q - 1) / 2 * 3 = q := by ring
  rw [heq] at hconv
  norm_num [Real.rpow_natCast] at hconv
  calc
    _ ≤ ((3 - q) / 2 * x + (q - 1) / 2 * x ^ (3 : ℕ)) - 1 + q * (1 - x) :=
      add_le_add_left (sub_le_sub_right hconv 1) _
    _ = _ := by ring

private noncomputable def cubicAntiderivative (x : ℝ) : ℝ :=
  -(6 * K2.uCoord x + (4 / 3) * (K2.uCoord x) ^ 3)

private theorem hasDerivAt_cubicAntiderivative {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    HasDerivAt cubicAntiderivative
      ((x * (1 - x)) ^ (-5 / 2 : ℝ) * (x ^ (3 : ℕ) - 1 + 3 * (1 - x))) x := by
  set u : ℝ := K2.uCoord x with hudef
  have hu : 0 < u := hudef ▸ K2.uCoord_pos hx hx1
  have hderiv := ((K2.hasDerivAt_uCoord hx hx1).const_mul 6).add
    (((K2.hasDerivAt_uCoord hx hx1).pow 3).const_mul (4 / 3))
  simp only [← hudef] at hderiv
  convert hderiv.neg using 1
  · funext y
    rfl
  rw [K2.weight_uCoord hx hx1]
  simp only [← hudef]
  have hxcoord := K2.one_add_uCoord_sq hx hx1.le
  rw [← hudef] at hxcoord
  rw [show x = (1 + u ^ 2)⁻¹ by rw [hxcoord]; simp]
  field_simp [hu.ne']
  ring

private theorem intervalIntegrable_weighted_cubic :
    IntervalIntegrable (fun x => (x * (1 - x)) ^ (-5 / 2 : ℝ) *
      (x ^ (3 : ℕ) - 1 + 3 * (1 - x))) volume (1 / 2) 1 := by
  have hbase := (K2.integrable_nu_iff (fun x => (1 - x) ^ 2)).1 K2.integrable_sq_nu |>.const_mul 3
  apply hbase.mono_fun
  · fun_prop
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  rw [uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
  have hw : 0 ≤ (x * (1 - x)) ^ (-5 / 2 : ℝ) := by
    apply Real.rpow_nonneg
    nlinarith [hx.1, hx.2]
  have hcubic : x ^ (3 : ℕ) - 1 + 3 * (1 - x) = (1 - x) ^ 2 * (x + 2) := by ring
  rw [hcubic]
  simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg hw, abs_of_nonneg (sq_nonneg (1 - x)),
    abs_of_nonneg (show 0 ≤ x + 2 by linarith [hx.1]), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  rw [show 3 * ((x * (1 - x)) ^ (-5 / 2 : ℝ) * (1 - x) ^ 2) =
    (x * (1 - x)) ^ (-5 / 2 : ℝ) * (3 * (1 - x) ^ 2) by ring]
  exact mul_le_mul_of_nonneg_left (by nlinarith [hx.1, hx.2]) hw

/-- The integral of the exponent-three dislocation integrand is `22 / 3`. -/
private theorem integral_cubic_dislocation :
    (∫ x, (x ^ (3 : ℕ) - 1 + 3 * (1 - x)) ∂nu) = 22 / 3 := by
  rw [K2.nu_integral]
  have ha : Tendsto cubicAntiderivative (𝓝[>] (1 / 2 : ℝ))
      (𝓝 (cubicAntiderivative (1 / 2))) :=
    (hasDerivAt_cubicAntiderivative (x := 1 / 2) (by norm_num) (by norm_num)).continuousAt
      |>.mono_left inf_le_left
  have hb : Tendsto cubicAntiderivative (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hu0 := K2.tendsto_uCoord_left_one.mono_right inf_le_left
    have h := ((hu0.const_mul 6).add ((hu0.pow 3).const_mul (4 / 3))).neg
    unfold cubicAntiderivative
    convert h using 1; norm_num
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (a := (1 / 2 : ℝ)) (b := 1) (f := cubicAntiderivative)
    (fa := cubicAntiderivative (1 / 2)) (fb := 0) (by norm_num)
    (fun _x hx => hasDerivAt_cubicAntiderivative (by linarith [hx.1]) hx.2)
    intervalIntegrable_weighted_cubic ha hb
  have hu : K2.uCoord (1 / 2 : ℝ) = 1 := by
    unfold K2.uCoord
    norm_num
  simp only [cubicAntiderivative] at h
  rw [hu] at h
  norm_num at h ⊢
  linarith

/-- The Laplace exponent is negative for every exponent in `(0,3]`. -/
theorem psi_neg_of_pos_of_le_three {q : ℝ} (hq : 0 < q) (hq3 : q ≤ 3) : Psi q < 0 := by
  by_cases hq1 : q ≤ 1
  · exact CellMoments.psi_neg_of_pos_of_le_one hq hq1
  have hqge : 1 ≤ q := le_of_lt (lt_of_not_ge hq1)
  have hint : (∫ x, (x ^ q - 1 + q * (1 - x)) ∂nu) ≤ ((q - 1) / 2) * (22 / 3) := by
    calc
      _ ≤ ∫ x, ((q - 1) / 2) * (x ^ (3 : ℕ) - 1 + 3 * (1 - x)) ∂nu := by
        apply integral_mono_of_nonneg
        · filter_upwards [Xi.ae_mem_nu] with x hx
          have h := one_add_mul_self_le_rpow_one_add
            (show -1 ≤ x - 1 by linarith [hx.1]) hqge
          rw [show 1 + (x - 1) = x by ring] at h
          change 0 ≤ x ^ q - 1 + q * (1 - x)
          nlinarith
        · rw [K2.integrable_nu_iff]
          simpa only [mul_assoc, mul_comm, mul_left_comm] using
            intervalIntegrable_weighted_cubic.const_mul ((q - 1) / 2)
        filter_upwards [Xi.ae_mem_nu] with x hx
        have hx0 : 0 < x := by linarith [hx.1]
        exact rpow_sub_add_le_cubic hx0 hx.2.le hqge hq3
      _ = ((q - 1) / 2) * (∫ x, (x ^ (3 : ℕ) - 1 + 3 * (1 - x)) ∂nu) :=
        integral_const_mul _ _
      _ = _ := by rw [integral_cubic_dislocation]
  rw [Psi]
  norm_num at hint ⊢
  nlinarith

/-- The Laplace exponent at three is explicitly negative. -/
theorem psi_three_neg : Psi 3 < 0 := psi_neg_of_pos_of_le_three (by norm_num) (by norm_num)

/-- The Laplace exponent at five halves is explicitly negative. -/
theorem psi_five_halves_neg : Psi (5 / 2) < 0 :=
  psi_neg_of_pos_of_le_three (by norm_num) (by norm_num)

private theorem le_iSup_nnrat_of_rightContinuous {f : ℝ≥0 → ℝ}
    (hf : IsRightContinuous f) (hrat : BddAbove (Set.range fun q : ℚ≥0 => f (q : ℝ≥0)))
    (t : ℝ≥0) : f t ≤ ⨆ q : ℚ≥0, f (q : ℝ≥0) := by
  refine le_of_not_gt fun ht => ?_
  let R : ℝ := ⨆ q : ℚ≥0, f (q : ℝ≥0)
  change R < f t at ht
  rcases mem_nhdsWithin.mp (hf t (Ioi_mem_nhds ht)) with ⟨U, hUopen, htU, hU⟩
  rcases Metric.isOpen_iff.mp hUopen t htU with ⟨ε, hε, hball⟩
  obtain ⟨q, htq, hqε⟩ := exists_rat_btwn (show (t : ℝ) < t + ε / 2 by linarith)
  have hq0 : 0 ≤ q := by exact_mod_cast (t.2.trans htq.le)
  let q' : ℚ≥0 := ⟨q, hq0⟩
  have hqt : t < (q' : ℝ≥0) := by exact_mod_cast htq
  have hballq : (q' : ℝ≥0) ∈ Metric.ball t ε := by
    rw [Metric.mem_ball]
    change |(q : ℝ) - (t : ℝ)| < ε
    rw [abs_of_pos (sub_pos.mpr htq)]
    linarith
  have hmem := hU ⟨hball hballq, hqt⟩
  exact (not_le_of_gt hmem) (le_ciSup hrat q')

/-- A right-continuous path has the same supremum over all times and over nonnegative rational
 times, including when the range is unbounded and both suprema use the junk value zero. -/
theorem iSup_eq_iSup_nnrat_of_rightContinuous {f : ℝ≥0 → ℝ} (hf : IsRightContinuous f) :
    (⨆ t, f t) = ⨆ q : ℚ≥0, f (q : ℝ≥0) := by
  by_cases hfull : BddAbove (Set.range f)
  · have hrat : BddAbove (Set.range fun q : ℚ≥0 => f (q : ℝ≥0)) := by
      refine ⟨⨆ t, f t, ?_⟩
      rintro _ ⟨q, rfl⟩
      exact le_ciSup hfull (q : ℝ≥0)
    apply le_antisymm
    · exact ciSup_le (le_iSup_nnrat_of_rightContinuous hf hrat)
    · exact ciSup_le fun q => le_ciSup hfull (q : ℝ≥0)
  · have hrat : ¬ BddAbove (Set.range fun q : ℚ≥0 => f (q : ℝ≥0)) := by
      intro hr
      apply hfull
      refine ⟨⨆ q : ℚ≥0, f (q : ℝ≥0), ?_⟩
      rintro _ ⟨t, rfl⟩
      exact le_iSup_nnrat_of_rightContinuous hf hr t
    rw [ciSup_of_not_bddAbove hfull, ciSup_of_not_bddAbove hrat]

/-- The full-time supremum is almost-everywhere measurable for a jointly measurable path that is
almost-everywhere right continuous. -/
theorem aemeasurable_iSup_of_rightContinuous {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ≥0 → ℝ} (hmeas : ∀ q : ℚ≥0, AEMeasurable (fun ω => f ω (q : ℝ≥0)) μ)
    (hright : ∀ᵐ ω ∂μ, IsRightContinuous (f ω)) :
    AEMeasurable (fun ω => ⨆ t, f ω t) μ := by
  let _ : Countable ℚ≥0 := NNRat.coe_injective.countable
  have hrat : AEMeasurable (fun ω => ⨆ q : ℚ≥0, f ω (q : ℝ≥0)) μ :=
    AEMeasurable.iSup hmeas
  apply hrat.congr
  filter_upwards [hright] with ω hω
  exact (iSup_eq_iSup_nnrat_of_rightContinuous hω).symm

section XiMartingale

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {Z : ℝ≥0 → Ω → ℝ}

private theorem indep_increment_past [IsProbabilityMeasure ν]
    (hZ : SelfSimilarMarkovChains.IsLevy 0 Xi.drift levyMeasure Z ν) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => Z t ω - Z s ω) inferInstance)
      (SelfSimilarMarkovChains.pathFiltration Z hZ.measurable s) ν := by
  classical
  let m (r : ℝ≥0) : MeasurableSpace Ω := MeasurableSpace.comap (Z r) inferInstance
  let mΔ (_ : Unit) : MeasurableSpace Ω :=
    MeasurableSpace.comap (fun ω => Z t ω - Z s ω) (inferInstance : MeasurableSpace ℝ)
  let M (S : Finset (Iic s)) := ⨆ r ∈ S, m r
  have hmΔ : mΔ () ≤ ‹MeasurableSpace Ω› := ((hZ.measurable t).sub (hZ.measurable s)).comap_le
  have hM : Monotone M := fun _ _ h => biSup_mono fun _ hr => h hr
  have hMle (S : Finset (Iic s)) : M S ≤ ‹MeasurableSpace Ω› :=
    iSup₂_le fun r _ => (hZ.measurable r).comap_le
  have hsup : (⨆ S, M S) = SelfSimilarMarkovChains.pathFiltration Z hZ.measurable s := by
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
  change Indep (mΔ ()) (SelfSimilarMarkovChains.pathFiltration Z hZ.measurable s) ν
  rw [← hsup]
  apply Indep.symm
  apply indep_iSup_of_monotone _ hMle hmΔ hM
  intro S
  let N := S.card
  let e (i : Fin N) : ℝ≥0 := (S.orderEmbOfFin rfl i).1
  have he : Monotone e := fun _ _ hij => (S.orderEmbOfFin rfl).monotone hij
  have hes (i : Fin N) : e i ≤ s := (S.orderEmbOfFin rfl i).2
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
  let d (k : ℕ) (ω : Ω) := Z (τ (k + 1)) ω - Z (τ k) ω
  let md (k : ℕ) : MeasurableSpace Ω := MeasurableSpace.comap (d k) inferInstance
  let m₁ (_ : Unit) : MeasurableSpace Ω := ⨆ k ∈ Iio (N + 1), md k
  have hmd (k : ℕ) : md k ≤ ‹MeasurableSpace Ω› :=
    ((hZ.measurable _).sub (hZ.measurable _)).comap_le
  have hind := indep_iSup_of_disjoint hmd (hZ.indep.nat hτ).iIndep
    (S := Iio (N + 1)) (T := {N + 1}) (by simp [Set.disjoint_singleton_right])
  have hlast : md (N + 1) = mΔ () := by
    have hs : τ (N + 1) = s := by simp [τ]
    have ht : τ (N + 1 + 1) = t := by simp [τ]
    simp only [md, d, hs, ht, mΔ]
  have hright : mΔ () ≤ ⨆ k ∈ ({N + 1} : Set ℕ), md k :=
    hlast ▸ le_iSup_of_le (N + 1)
      (le_iSup (fun _ : N + 1 ∈ ({N + 1} : Set ℕ) => md (N + 1)) (mem_singleton _))
  have htel (k : ℕ) (hk : k ≤ N + 1) : @Measurable Ω ℝ (m₁ ()) _ (Z (τ k)) := by
    induction k with
    | zero =>
      have hz : Z (τ 0) = fun _ => 0 := funext hZ.zero
      rw [hz]
      exact measurable_const
    | succ k ih =>
      have hdk : @Measurable Ω ℝ (m₁ ()) _ (d k) :=
        measurable_iff_comap_le.mpr (le_iSup_of_le k (le_iSup_of_le
          (show k ∈ Iio (N + 1) from Nat.lt_of_succ_le hk) le_rfl))
      have hsum : Z (τ (k + 1)) = fun ω => d k ω + Z (τ k) ω := by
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
    (hZ : SelfSimilarMarkovChains.IsLevy 0 Xi.drift levyMeasure Z ν) (s : ℝ≥0) :
    @Measurable Ω ℝ (SelfSimilarMarkovChains.pathFiltration Z hZ.measurable s) _ (Z s) :=
  measurable_iff_comap_le.mpr (le_iSup_of_le s (le_iSup_of_le
    (le_rfl : s ≤ s) le_rfl))

variable {ξ : Ω → ℝ≥0 → ℝ}

private theorem exp_increment_congr (hZv : ∀ᵐ ω ∂ν, ∀ t, Z t ω = ξ ω t) (s t : ℝ≥0) :
    (fun ω => Z t ω - Z s ω) =ᵐ[ν] (fun ω => ξ ω t - ξ ω s) :=
  hZv.mono fun ω hω => by simp only [hω]

private theorem integrable_exp_increment [IsProbabilityMeasure ν] (hξ : IsXi ξ ν)
    (hZv : ∀ᵐ ω ∂ν, ∀ t, Z t ω = ξ ω t) {q : ℝ} (hq : 0 ≤ q)
    {s t : ℝ≥0} (hst : s ≤ t) : Integrable (fun ω => Real.exp (q * (Z t ω - Z s ω))) ν := by
  by_contra hn
  have hz : (∫ ω, Real.exp (q * (ξ ω t - ξ ω s)) ∂ν) = 0 := by
    have heq : (fun ω => Real.exp (q * (Z t ω - Z s ω))) =ᵐ[ν]
        (fun ω => Real.exp (q * (ξ ω t - ξ ω s))) := by
      filter_upwards [exp_increment_congr hZv s t] with ω hω
      exact congrArg (fun z => Real.exp (q * z)) hω
    rw [← integral_congr_ae heq, integral_undef hn]
  have hmgf := hξ.laplace s t hst q hq
  change (∫ ω, Real.exp (q * (ξ ω t - ξ ω s)) ∂ν) = _ at hmgf
  rw [hz] at hmgf
  exact Real.exp_ne_zero _ hmgf.symm

private theorem integral_exp_increment [IsProbabilityMeasure ν] (hξ : IsXi ξ ν)
    (hZv : ∀ᵐ ω ∂ν, ∀ t, Z t ω = ξ ω t) {q : ℝ} (hq : 0 ≤ q)
    {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ ω, Real.exp (q * (Z t ω - Z s ω)) ∂ν) =
      Real.exp (((t : ℝ) - s) * Psi q) := by
  calc
    _ = ∫ ω, Real.exp (q * (ξ ω t - ξ ω s)) ∂ν := by
      apply integral_congr_ae
      filter_upwards [exp_increment_congr hZv s t] with ω hω
      exact congrArg (fun z => Real.exp (q * z)) hω
    _ = _ := hξ.laplace s t hst q hq

private theorem condExp_exp [IsProbabilityMeasure ν] (hξ : IsXi ξ ν)
    (hZv : ∀ᵐ ω ∂ν, ∀ t, Z t ω = ξ ω t)
    (hZ : SelfSimilarMarkovChains.IsLevy 0 Xi.drift levyMeasure Z ν) {q : ℝ} (hq : 0 ≤ q)
    {s t : ℝ≥0} (hst : s ≤ t) :
    ν[fun ω => Real.exp (q * Z t ω) | SelfSimilarMarkovChains.pathFiltration Z hZ.measurable s]
      =ᵐ[ν] fun ω => Real.exp (q * Z s ω) * Real.exp (((t : ℝ) - s) * Psi q) := by
  let F := SelfSimilarMarkovChains.pathFiltration Z hZ.measurable
  let f (ω : Ω) := Real.exp (q * Z s ω)
  let g (ω : Ω) := Real.exp (q * (Z t ω - Z s ω))
  let mΔ (_ : Unit) : MeasurableSpace Ω :=
    MeasurableSpace.comap (fun ω => Z t ω - Z s ω) (inferInstance : MeasurableSpace ℝ)
  have hf : StronglyMeasurable[F s] f :=
    ((current_measurable hZ s).const_mul q).exp.stronglyMeasurable
  have hg : StronglyMeasurable[mΔ ()] g :=
    ((comap_measurable (fun ω => Z t ω - Z s ω)).const_mul q).exp.stronglyMeasurable
  have hprod : f * g = fun ω => Real.exp (q * Z t ω) := by
    funext ω
    change Real.exp (q * Z s ω) * Real.exp (q * (Z t ω - Z s ω)) = _
    rw [← Real.exp_add]
    congr 1
    ring
  have hI : Integrable g ν := integrable_exp_increment hξ hZv hq hst
  have hfull : Integrable (fun ω => Real.exp (q * (Z t ω - Z 0 ω))) ν :=
    integrable_exp_increment hξ hZv hq (s := 0) (t := t) bot_le
  have hfg : Integrable (f * g) ν := hprod ▸ by simpa only [hZ.zero, sub_zero] using hfull
  have hcond := condExp_indep_eq ((hZ.measurable t).sub (hZ.measurable s)).comap_le
    (F.le s) hg (indep_increment_past hZ hst)
  rw [← hprod]
  refine (condExp_mul_of_stronglyMeasurable_left hf hfg hI).trans ?_
  filter_upwards [hcond] with ω hω
  change f ω * ν[g | F s] ω = _
  rw [hω]
  exact congrArg (f ω * ·) (integral_exp_increment hξ hZv hq hst)

/-- The exponential of a nonpositively compensated driver is a supermartingale. -/
private theorem supermartingale_exp_modification [IsProbabilityMeasure ν] (hξ : IsXi ξ ν)
    (hZv : ∀ᵐ ω ∂ν, ∀ t, Z t ω = ξ ω t)
    (hZ : SelfSimilarMarkovChains.IsLevy 0 Xi.drift levyMeasure Z ν)
    {q : ℝ} (hq : 0 ≤ q) (hPsi : Psi q ≤ 0) :
    Supermartingale (fun t ω => Real.exp (q * Z t ω))
      (SelfSimilarMarkovChains.pathFiltration Z hZ.measurable) ν := by
  refine ⟨fun t => ((current_measurable hZ t).const_mul q).exp.stronglyMeasurable,
    ?_, fun t => by simpa only [hZ.zero, sub_zero] using
      integrable_exp_increment hξ hZv hq (s := 0) (t := t) bot_le⟩
  intro s t hst
  filter_upwards [condExp_exp hξ hZv hZ hq hst] with ω hω
  rw [hω]
  exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (show (s : ℝ) ≤ t by exact_mod_cast hst)) hPsi))

end XiMartingale

/-- The exponential cubic crossing inequality for a driver satisfying `IsXi`. -/
theorem measureReal_exists_lt_exp_le_inv_pow_three {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ)
    {v : ℝ} (hv : 0 < v) :
    μ.real {ω | ∃ t, v < Real.exp (ξ ω t)} ≤ v ^ (-3 : ℝ) := by
  obtain ⟨Z, hZv, hZ⟩ := Xi.exists_isLevy_modification hξ
  have hsuper := supermartingale_exp_modification hξ hZv hZ (q := 3) (by norm_num) psi_three_neg.le
  have hrightZ : ∀ᵐ ω ∂μ, IsRightContinuous (Z · ω) :=
    ae_of_all _ fun ω => hZ.cadlag ω |>.1
  have hcross := BGW.Probability.TimeChange.measureReal_exists_inv_lt_exp_le_rpow
    (η := v⁻¹) (β := 3) (by norm_num) (inv_pos.mpr hv) hsuper
    (ae_of_all _ fun ω => hZ.zero ω) hrightZ
  have hevents : {ω | ∃ t, v < Real.exp (ξ ω t)} =ᵐ[μ]
      {ω | ∃ t, v < Real.exp (Z t ω)} := by
    filter_upwards [hZv] with ω hω
    apply propext
    apply exists_congr
    intro t
    rw [hω t]
  rw [measureReal_congr hevents]
  have heq : v⁻¹⁻¹ = v := inv_inv v
  rw [heq] at hcross
  have hcalc : (v⁻¹ : ℝ) ^ (3 : ℝ) = v ^ (-3 : ℝ) := by
    rw [Real.inv_rpow hv.le, Real.rpow_neg hv.le]
  rwa [hcalc] at hcross

/-- The closed crossing event has the same cubic tail bound, by approaching the threshold from
below. -/
theorem measureReal_le_exp_iSup_le_inv_pow_three {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ)
    {v : ℝ} (hv : 0 < v) :
    μ.real {ω | v ≤ ⨆ t, Real.exp (ξ ω t)} ≤ v ^ (-3 : ℝ) := by
  let u (n : ℕ) : ℝ := v - v / (n + 2)
  have hupos (n : ℕ) : 0 < u n := by
    have hn : 2 ≤ (n : ℝ) + 2 := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hdiv : v / (n + 2) ≤ v / 2 := by gcongr
    dsimp only [u]
    linarith
  have hult (n : ℕ) : u n < v := by
    dsimp only [u]
    have hn : 0 < (n : ℝ) + 2 := by positivity
    exact sub_lt_self _ (div_pos hv hn)
  have hbound (n : ℕ) : μ.real {ω | v ≤ ⨆ t, Real.exp (ξ ω t)} ≤ (u n) ^ (-3 : ℝ) := by
    apply (measureReal_mono ?_).trans (measureReal_exists_lt_exp_le_inv_pow_three hξ (hupos n))
    intro ω hω
    change v ≤ ⨆ t, Real.exp (ξ ω t) at hω
    change ∃ t, u n < Real.exp (ξ ω t)
    by_contra hn
    push Not at hn
    have hle : (⨆ t, Real.exp (ξ ω t)) ≤ u n := ciSup_le hn
    exact (not_le_of_gt (hult n)) (hω.trans hle)
  have hzero : Tendsto (fun n : ℕ => v / (n + 2)) atTop (𝓝 0) := by
    have h := (tendsto_add_atTop_iff_nat 2).2 (tendsto_const_div_atTop_nhds_zero_nat v)
    simpa only [Nat.cast_add, Nat.cast_ofNat] using h
  have hlimu : Tendsto u atTop (𝓝 v) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := v) (f := atTop (α := ℕ))).sub hzero
  have hlim : Tendsto (fun n => (u n) ^ (-3 : ℝ)) atTop (𝓝 (v ^ (-3 : ℝ))) :=
    (continuousAt_id.rpow continuousAt_const (Or.inl hv.ne')).tendsto.comp hlimu
  exact ge_of_tendsto hlim (Eventually.of_forall hbound)

end PlanarMapsGrowthFragmentations.CellSup
