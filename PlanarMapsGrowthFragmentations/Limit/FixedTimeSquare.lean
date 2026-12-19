/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.JumpsCompensation
public import PlanarMapsGrowthFragmentations.Limit.CellLawDriving
public import PlanarMapsGrowthFragmentations.Limit.ExponentsGammaSign
public import PlanarMapsGrowthFragmentations.Limit.CellSup
public import PlanarMapsGrowthFragmentations.Proofs.FixedTimeSummabilityInputs

/-!
# Square moments at fixed time

Endpoint identities for the daughter moment and measurability of the fixed-time square series.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open PlanarMapsGrowthFragmentations.Xi BGW.Probability
open scoped ENNReal NNReal

universe u

namespace PlanarMapsGrowthFragmentations.FixedTime

/-- The gamma formula vanishes at the lower endpoint `q = 2`. -/
theorem kappa_two : kappa 2 = 0 := by
  rw [K2.kappa_eq_gamma (by norm_num)]
  have hzero : Real.Gamma ((2 : ℝ) - 3) = 0 := by
    convert Real.Gamma_neg_nat_eq_zero 1 using 1
    norm_num
  rw [hzero]
  norm_num

/-- Critically, the expected sum of squared daughter masses is one. -/
theorem daughterMoment_two : CellMoments.daughterMoment 2 = 1 := by
  rw [CellMoments.daughterMoment_eq_one_sub
    (CellSup.psi_neg_of_pos_of_le_three (by norm_num) (by norm_num))
    (by rw [kappa_two]; exact EReal.zero_ne_top), kappa_two]
  norm_num

/-- Every term of the fixed-time square series is a.e.-measurable. -/
theorem aemeasurable_cellAt_sq {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ξ : Ω → Ulam → ℝ≥0 → ℝ) (hξ : IsDriving ξ μ)
    (u : Ulam) (t : ℝ≥0) :
    AEMeasurable (fun ω => ENNReal.ofReal (cellAt (1 / 2) 1 (ξ ω) u t ^ (2 : ℝ))) μ := by
  exact ((CellLaw.Driving.aemeasurable_cellAt_apply hξ (by norm_num) zero_lt_one u t).pow_const
    2).ennreal_ofReal

/-- The measurability part of `FixedTimeSquareBound` follows from the driving-system API. -/
theorem aemeasurable_tsum_cellAt_sq {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ξ : Ω → Ulam → ℝ≥0 → ℝ) (hξ : IsDriving ξ μ) (t : ℝ≥0) :
    AEMeasurable (fun ω => ∑' u,
      ENNReal.ofReal (cellAt (1 / 2) 1 (ξ ω) u t ^ (2 : ℝ))) μ := by
  exact AEMeasurable.tsum fun u => aemeasurable_cellAt_sq μ ξ hξ u t

/-- The dislocation square integral is `-Ψ(2)` in `ENNReal` form. -/
theorem lintegral_nu_sq :
    (∫⁻ x, ENNReal.ofReal ((1 - x) ^ (2 : ℝ)) ∂nu) = ENNReal.ofReal (-Psi 2) := by
  have hψ : Psi 2 < 0 := CellSup.psi_neg_of_pos_of_le_three (by norm_num) (by norm_num)
  have htop : ∫⁻ x, ENNReal.ofReal ((1 - x) ^ (2 : ℝ)) ∂nu ≠ ⊤ :=
    CellMoments.kappa_ne_top_iff.mp (by rw [kappa_two]; exact EReal.zero_ne_top)
  have hm := daughterMoment_two
  unfold CellMoments.daughterMoment at hm
  rw [← ENNReal.ofReal_toReal htop]
  congr 1
  exact (div_eq_one_iff_eq (neg_ne_zero.mpr hψ.ne)).mp hm

/-- The exponential square moment at deterministic raw time. -/
theorem lintegral_exp_sq {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ) (T : ℝ≥0) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (2 * ξ ω T)) ∂μ) =
      ENNReal.ofReal (Real.exp ((T : ℝ) * Psi 2)) := by
  have hmgf : mgf (fun ω => ξ ω T) μ 2 = Real.exp ((T : ℝ) * Psi 2) := by
    have he := hξ.laplace 0 T zero_le 2 (by norm_num)
    rw [NNReal.coe_zero, sub_zero] at he
    change (∫ ω, Real.exp (2 * (ξ ω T - ξ ω 0)) ∂μ) = _ at he
    change (∫ ω, Real.exp (2 * ξ ω T) ∂μ) = _
    rw [← he]
    exact integral_congr_ae (hξ.zero.mono fun ω hω => by simp [hω])
  have hint : Integrable (fun ω => Real.exp (2 * ξ ω T)) μ := by
    by_contra hn
    exact (Real.exp_ne_zero _) ((hmgf).symm.trans (mgf_undef hn))
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun _ => Real.exp_nonneg _)]
  exact congrArg ENNReal.ofReal hmgf

/-- Compensation of squared daughter masses up to a deterministic raw time. -/
theorem lintegral_daughterMass_sq_upTo {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ) (T : ℝ≥0) :
    (∫⁻ ω, ∑' s : jumpTimes (ξ ω), if s.1 ≤ T then ENNReal.ofReal
      ((Real.exp (Function.leftLim (ξ ω) s.1) *
        (1 - Real.exp (signedJump (ξ ω) s.1))) ^ (2 : ℝ)) else 0 ∂μ) =
      1 - ENNReal.ofReal (Real.exp ((T : ℝ) * Psi 2)) := by
  have hψ : Psi 2 < 0 := CellSup.psi_neg_of_pos_of_le_three (by norm_num) (by norm_num)
  let d (z : ℝ) := ENNReal.ofReal ((1 - Real.exp z) ^ (2 : ℝ))
  let H (p : ℝ≥0 × ℝ × ℝ) := if p.1 ≤ T then
    ENNReal.ofReal (Real.exp (2 * p.2.1)) * d p.2.2 else 0
  have hd : Measurable d := by dsimp [d]; fun_prop
  have hH : Measurable H := by
    apply Measurable.ite (measurableSet_le measurable_fst measurable_const)
    · dsimp [d]
      fun_prop
    · exact measurable_const
  have hnorm' (s : ℝ≥0) (x z : ℝ) (hz : z ≤ 0) :
      ENNReal.ofReal (Real.exp (2 * x)) * d z =
        ENNReal.ofReal ((Real.exp x * (1 - Real.exp z)) ^ (2 : ℝ)) := by
    have hb : 0 ≤ 1 - Real.exp z := sub_nonneg.mpr (Real.exp_le_one_iff.mpr hz)
    rw [Real.mul_rpow (Real.exp_nonneg _) hb, ← Real.exp_mul, mul_comm x 2,
      ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hleft : (∫⁻ ω, ∑' s : jumpTimes (ξ ω), if s.1 ≤ T then ENNReal.ofReal
      ((Real.exp (Function.leftLim (ξ ω) s.1) *
        (1 - Real.exp (signedJump (ξ ω) s.1))) ^ (2 : ℝ)) else 0 ∂μ) =
      ∫⁻ ω, ∑' s : jumpTimes (ξ ω),
        H (s.1, Function.leftLim (ξ ω) s.1, signedJump (ξ ω) s.1) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [Xi.ae_signedJump_mem hξ] with ω hω
    apply tsum_congr
    intro s
    by_cases hs : s.1 ≤ T
    · simp only [hs, ite_true, H]
      exact (hnorm' s.1 _ _ (hω s.1).2).symm
    · simp [H, hs]
  rw [hleft, Xi.compensation hξ hH]
  have hmark : (∫⁻ z, d z ∂levyMeasure) =
      ∫⁻ x, ENNReal.ofReal ((1 - x) ^ (2 : ℝ)) ∂nu := by
    rw [levyMeasure, lintegral_map hd Real.measurable_log]
    apply lintegral_congr_ae
    filter_upwards [Xi.ae_mem_nu] with x hx
    have hx0 : 0 < x := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hx.1
    simp [d, Real.exp_log hx0]
  have heval (s : ℝ≥0) : Measurable (fun ω => ENNReal.ofReal (Real.exp (2 * ξ ω s))) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul (hξ.measurable s))).ennreal_ofReal
  have hinner (s : ℝ≥0) : (∫⁻ ω, ∫⁻ z, H (s, ξ ω s, z) ∂levyMeasure ∂μ) =
      if s ≤ T then ENNReal.ofReal (Real.exp ((s : ℝ) * Psi 2)) *
        (∫⁻ z, d z ∂levyMeasure) else 0 := by
    by_cases hs : s ≤ T
    · simp only [H, hs, ite_true]
      simp_rw [lintegral_const_mul _ hd, lintegral_mul_const _ (heval _),
        lintegral_exp_sq hξ]
    · simp [H, hs]
  simp_rw [hinner]
  have hf : Measurable fun s : ℝ≥0 => ENNReal.ofReal (Real.exp ((s : ℝ) * Psi 2)) := by
    fun_prop
  have hrestrict : (∫⁻ s in Ioi (0 : ℝ≥0), if s ≤ T then
      ENNReal.ofReal (Real.exp ((s : ℝ) * Psi 2)) * (∫⁻ z, d z ∂levyMeasure) else 0 ∂lebNN) =
      ∫⁻ s in Ioc (0 : ℝ≥0) T,
        ENNReal.ofReal (Real.exp ((s : ℝ) * Psi 2)) * (∫⁻ z, d z ∂levyMeasure) ∂lebNN := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
    apply lintegral_congr
    intro s
    by_cases h0 : 0 < s <;> by_cases hT : s ≤ T <;> simp [h0, hT]
  rw [hrestrict, lintegral_mul_const _ hf, hmark, lintegral_nu_sq]
  have htime : (∫⁻ s in Ioc (0 : ℝ≥0) T,
      ENNReal.ofReal (Real.exp ((s : ℝ) * Psi 2)) ∂lebNN) =
      ENNReal.ofReal ((1 - Real.exp ((T : ℝ) * Psi 2)) / (-Psi 2)) := by
    have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) (T : ℝ) = Ioc 0 T := by
      ext x
      simp
    let e : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Ici
    have hleb : lebNN.restrict (Ioc (0 : ℝ≥0) T) =
        (volume.restrict (Ioc (0 : ℝ) (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ) := by
      rw [lebNN, ← hpre, e.comap_restrict]
    rw [hleb]
    have hrange : Set.range ((↑) : ℝ≥0 → ℝ) = Ici (0 : ℝ) := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact y.2
      · intro hx
        exact ⟨⟨x, hx⟩, rfl⟩
    have hmap : Measure.map ((↑) : ℝ≥0 → ℝ)
        ((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)) =
        volume.restrict (Ioc (0 : ℝ) (T : ℝ)) := by
      rw [e.map_comap, hrange]
      apply Measure.restrict_eq_self_of_ae_mem
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hx.1.le
    have htransport : (∫⁻ s,
        ENNReal.ofReal (Real.exp ((s : ℝ) * Psi 2)) ∂
          (volume.restrict (Ioc (0 : ℝ) (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)) =
        ∫⁻ s in Ioc (0 : ℝ) (T : ℝ), ENNReal.ofReal (Real.exp (s * Psi 2)) := by
      calc
        _ = ∫⁻ x, ENNReal.ofReal (Real.exp (x * Psi 2)) ∂Measure.map ((↑) : ℝ≥0 → ℝ)
            ((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)) :=
          (e.lintegral_map _).symm
        _ = _ := by rw [hmap]
    rw [htransport]
    have hint : IntegrableOn (fun s : ℝ => Real.exp (s * Psi 2)) (Ioc 0 (T : ℝ)) :=
      (by fun_prop : Continuous fun s : ℝ => Real.exp (s * Psi 2)).integrableOn_Icc.mono_set
        (fun _ h => ⟨h.1.le, h.2⟩)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ => Real.exp_nonneg _)]
    congr 1
    calc
      (∫ s in Ioc (0 : ℝ) (T : ℝ), Real.exp (s * Psi 2)) =
          ∫ s in (0 : ℝ)..(T : ℝ), Real.exp (s * Psi 2) :=
        (intervalIntegral.integral_of_le T.2).symm
      _ = (Psi 2)⁻¹ * (Real.exp ((T : ℝ) * Psi 2) - 1) := by
        rw [intervalIntegral.integral_comp_mul_right Real.exp hψ.ne, integral_exp]
        simp [smul_eq_mul]
      _ = (1 - Real.exp ((T : ℝ) * Psi 2)) / (-Psi 2) := by
        field_simp [hψ.ne]
        ring
  rw [htime]
  have hnn : 0 ≤ (1 - Real.exp ((T : ℝ) * Psi 2)) / (-Psi 2) :=
    div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos T.2 hψ.le))) (neg_pos.mpr hψ).le
  have hcancel : (1 - Real.exp ((T : ℝ) * Psi 2)) / (-Psi 2) * (-Psi 2) =
      1 - Real.exp ((T : ℝ) * Psi 2) := div_mul_cancel₀ _ (neg_ne_zero.mpr hψ.ne)
  calc
    _ = ENNReal.ofReal ((1 - Real.exp ((T : ℝ) * Psi 2)) / (-Psi 2) * (-Psi 2)) :=
      (ENNReal.ofReal_mul hnn).symm
    _ = ENNReal.ofReal (1 - Real.exp ((T : ℝ) * Psi 2)) := congrArg _ hcancel
    _ = _ := by rw [ENNReal.ofReal_sub 1 (Real.exp_nonneg _), ENNReal.ofReal_one]

/-- The compensated square process has expectation one at every deterministic raw time. -/
theorem lintegral_compensated_sq {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ) (T : ℝ≥0) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (2 * ξ ω T)) +
      ∑' s : jumpTimes (ξ ω), if s.1 ≤ T then ENNReal.ofReal
        ((Real.exp (Function.leftLim (ξ ω) s.1) *
          (1 - Real.exp (signedJump (ξ ω) s.1))) ^ (2 : ℝ)) else 0 ∂μ) = 1 := by
  have hψ : Psi 2 < 0 := CellSup.psi_neg_of_pos_of_le_three (by norm_num) (by norm_num)
  have hm : Measurable (fun ω => ENNReal.ofReal (Real.exp (2 * ξ ω T))) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul (hξ.measurable T))).ennreal_ofReal
  rw [lintegral_add_left hm, lintegral_exp_sq hξ, lintegral_daughterMass_sq_upTo hξ,
    add_comm, tsub_add_cancel_of_le]
  exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos T.2 hψ.le))

end PlanarMapsGrowthFragmentations.FixedTime
