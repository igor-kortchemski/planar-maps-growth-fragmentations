/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.JumpsCompensation
public import PlanarMapsGrowthFragmentations.Limit.JumpsTies
public import PlanarMapsGrowthFragmentations.Limit.LampertiPathCells
public import PlanarMapsGrowthFragmentations.Limit.XiDrift

/-!
# Moments and regularity of a single cell
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.CellMoments

/-- The expected lifetime when the Laplace exponent is negative. -/
theorem lintegral_lifetime {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ)
    {γ : ℝ} (hγ : 0 ≤ γ) (hPsi : Psi γ < 0) :
    (∫⁻ ω, lifetime γ (ξ ω) ∂μ) = (ENNReal.ofReal (-Psi γ))⁻¹ := by
  obtain ⟨Z, hZ, hv⟩ := Xi.exists_measurable_cadlag_version hξ.measurable hξ.cadlag
  let f (ω : Ω) (s : ℝ) := ENNReal.ofReal (Real.exp (γ * (Z ω).1 s.toNNReal))
  have hf : Measurable (Function.uncurry f) := by
    apply Measurable.ennreal_ofReal
    apply Measurable.exp
    apply measurable_const.mul
    exact BGW.Skorokhod.DLoc.measurable_eval₂.comp
      ((hZ.comp measurable_fst).prodMk (measurable_real_toNNReal.comp measurable_snd))
  have hmgf (s : ℝ≥0) : (∫ ω, Real.exp (γ * ξ ω s) ∂μ) =
      Real.exp ((s : ℝ) * Psi γ) := by
    have h := hξ.laplace 0 s zero_le γ hγ
    have he : (fun ω => ξ ω s - ξ ω 0) =ᵐ[μ] (fun ω => ξ ω s) :=
      hξ.zero.mono fun ω hω => by simp [hω]
    change (∫ ω, Real.exp (γ * (ξ ω s - ξ ω 0)) ∂μ) =
      Real.exp (((s : ℝ) - 0) * Psi γ) at h
    calc
      _ = ∫ ω, Real.exp (γ * (ξ ω s - ξ ω 0)) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hξ.zero] with ω hω
        simp [hω]
      _ = _ := by simpa using h
  have hint (s : ℝ≥0) : Integrable (fun ω => Real.exp (γ * ξ ω s)) μ := by
    by_contra hn
    have hs := hmgf s
    rw [integral_undef hn] at hs
    exact (Real.exp_ne_zero _) hs.symm
  have hmean (s : ℝ≥0) : (∫⁻ ω, ENNReal.ofReal (Real.exp (γ * ξ ω s)) ∂μ) =
      ENNReal.ofReal (Real.exp ((s : ℝ) * Psi γ)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint s)
      (ae_of_all _ fun _ => Real.exp_nonneg _)]
    exact congrArg ENNReal.ofReal (hmgf s)
  have hl : (fun ω => lifetime γ (Z ω).1) =ᵐ[μ] fun ω => lifetime γ (ξ ω) :=
    hv.mono fun ω hω => congrArg (lifetime γ) hω
  rw [← lintegral_congr_ae hl]
  have hmeanZ (s : ℝ≥0) :
      (∫⁻ ω, ENNReal.ofReal (Real.exp (γ * (Z ω).1 s)) ∂μ) =
        ENNReal.ofReal (Real.exp ((s : ℝ) * Psi γ)) := by
    calc
      _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (γ * ξ ω s)) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hv] with ω hω
        rw [hω]
      _ = _ := hmean s
  change (∫⁻ ω, ∫⁻ s in Ioi (0 : ℝ), f ω s ∂volume ∂μ) = _
  rw [lintegral_lintegral_swap hf.aemeasurable]
  change (∫⁻ s in Ioi (0 : ℝ), ∫⁻ ω, ENNReal.ofReal
    (Real.exp (γ * (Z ω).1 s.toNNReal)) ∂μ ∂volume) = _
  have hnonneg (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      (∫⁻ ω, ENNReal.ofReal (Real.exp (γ * (Z ω).1 s.toNNReal)) ∂μ) =
        ENNReal.ofReal (Real.exp (s * Psi γ)) := by
    simpa [Real.coe_toNNReal s hs.le] using hmeanZ s.toNNReal
  rw [setLIntegral_congr_fun measurableSet_Ioi hnonneg]
  simp_rw [mul_comm _ (Psi γ)]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_exp_mul_Ioi hPsi 0) (ae_of_all _ fun _ => Real.exp_nonneg _)]
  rw [integral_exp_mul_Ioi hPsi 0]
  simp only [mul_zero, Real.exp_zero, neg_div, one_div]
  rw [← inv_neg, ENNReal.ofReal_inv_of_pos (neg_pos.mpr hPsi)]

/-- The Laplace exponent is negative for exponents in `(0,1]`. -/
theorem psi_neg_of_pos_of_le_one {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) : Psi q < 0 := by
  have hint : (∫ x, (x ^ q - 1 + q * (1 - x)) ∂nu) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [Xi.ae_mem_nu] with x hx
    have hx0 : 0 ≤ x := by linarith [hx.1]
    have hxq : 0 ≤ x ^ q := Real.rpow_nonneg hx0 q
    have hs : -1 ≤ x ^ q - 1 := by linarith
    have hp : 1 ≤ q⁻¹ := by simpa [one_le_inv₀ hq] using hq1
    have h := one_add_mul_self_le_rpow_one_add hs hp
    rw [show 1 + (x ^ q - 1) = x ^ q by ring,
      Real.rpow_rpow_inv hx0 hq.ne'] at h
    have hq0 : q ≠ 0 := hq.ne'
    have hmul := mul_le_mul_of_nonneg_left h hq.le
    have hqi : q * q⁻¹ = 1 := by field_simp
    change x ^ q - 1 + q * (1 - x) ≤ (0 : ℝ)
    rw [mul_add, mul_one, ← mul_assoc, hqi, one_mul] at hmul
    linarith
  rw [Psi]
  linarith

/-- Finite lifetime at exponent one propagates to every larger exponent. -/
theorem lifetime_lt_top_of_one_le {γ : ℝ} (hγ : 1 ≤ γ) {y : ℝ≥0 → ℝ}
    (hy : IsCadlag y) (hdecay : Tendsto y atTop atBot) (hbase : lifetime 1 y < ⊤) :
    lifetime γ y < ⊤ := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hdecay.eventually_le_atBot 0)
  have hbdd : BddAbove (y '' Icc 0 T) :=
    isBounded_iff_bddBelow_bddAbove.mp
      (isBounded_image_of_isCadlag_of_isCompact hy isCompact_Icc) |>.2
  obtain ⟨B, hB⟩ := hbdd
  have hhead : ∫⁻ s in Ioc (0 : ℝ) (T : ℝ),
      ENNReal.ofReal (Real.exp (γ * y s.toNNReal)) < ⊤ := by
    apply setLIntegral_lt_top_of_le_nnreal (by simp)
    refine ⟨Real.toNNReal (Real.exp (γ * B)), ?_⟩
    intro s hs
    rw [ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ (Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_le_exp]
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hγ)
    apply hB
    refine ⟨s.toNNReal, ?_, rfl⟩
    exact ⟨bot_le, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
  have htail : ∫⁻ s in Ioi (T : ℝ),
      ENNReal.ofReal (Real.exp (γ * y s.toNNReal)) < ⊤ := by
    apply lt_of_le_of_lt _ hbase
    calc
      _ ≤ ∫⁻ s in Ioi (T : ℝ), ENNReal.ofReal (Real.exp (y s.toNNReal)) := by
        apply setLIntegral_mono_ae' measurableSet_Ioi
        filter_upwards with s hs
        apply ENNReal.ofReal_le_ofReal
        rw [Real.exp_le_exp]
        have hys : y s.toNNReal ≤ 0 := hT s.toNNReal
          (Real.le_toNNReal_iff_coe_le (T.2.trans hs.le) |>.mpr hs.le)
        nlinarith
      _ ≤ ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (y s.toNNReal)) :=
        lintegral_mono_set (Ioi_subset_Ioi T.2)
      _ = lifetime 1 y := by simp only [lifetime, one_mul]
  have hset : Ioi (0 : ℝ) = Ioc 0 (T : ℝ) ∪ Ioi (T : ℝ) := by
    ext x
    simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro hx
      by_cases h : x ≤ (T : ℝ)
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr (lt_of_not_ge h)
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · exact T.2.trans_lt hx
  rw [lifetime, hset, lintegral_union measurableSet_Ioi (by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact not_lt_of_ge hx.2 hx')]
  exact ENNReal.add_lt_top.mpr ⟨hhead, htail⟩

/-- Almost surely the lifetime is finite for every positive exponent. -/
theorem ae_lifetime_lt_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ)
    {γ : ℝ} (hγ : 0 < γ) : ∀ᵐ ω ∂μ, lifetime γ (ξ ω) < ⊤ := by
  by_cases hs : γ ≤ 1
  · have hmean := lintegral_lifetime hξ hγ.le (psi_neg_of_pos_of_le_one hγ hs)
    obtain ⟨Z, hZ, hv⟩ := Xi.exists_measurable_cadlag_version hξ.measurable hξ.cadlag
    let f (ω : Ω) (s : ℝ) := ENNReal.ofReal (Real.exp (γ * (Z ω).1 s.toNNReal))
    have hf : Measurable (Function.uncurry f) := by
      apply Measurable.ennreal_ofReal
      apply Measurable.exp
      apply measurable_const.mul
      exact BGW.Skorokhod.DLoc.measurable_eval₂.comp
        ((hZ.comp measurable_fst).prodMk (measurable_real_toNNReal.comp measurable_snd))
    have hl : (fun ω => lifetime γ (Z ω).1) =ᵐ[μ] fun ω => lifetime γ (ξ ω) :=
      hv.mono fun ω hω => congrArg (lifetime γ) hω
    have hZm : Measurable (fun ω => lifetime γ (Z ω).1) := by
      change Measurable (fun ω => ∫⁻ s in Ioi (0 : ℝ), f ω s ∂volume)
      exact hf.lintegral_prod_right
    have hm : AEMeasurable (fun ω => lifetime γ (ξ ω)) μ := hZm.aemeasurable.congr hl
    have hPsi := psi_neg_of_pos_of_le_one hγ hs
    exact ae_lt_top' hm (by
      rw [hmean]
      exact ENNReal.inv_ne_top.mpr fun hz => by
        have := ENNReal.ofReal_eq_zero.mp hz
        linarith)
  · have hlarge : 1 ≤ γ := (lt_of_not_ge hs).le
    have hone : Psi (1 : ℝ) < 0 := psi_neg_of_pos_of_le_one zero_lt_one le_rfl
    have hmean := lintegral_lifetime hξ zero_le_one hone
    have hae1 : ∀ᵐ ω ∂μ, lifetime 1 (ξ ω) < ⊤ := by
      obtain ⟨Z, hZ, hv⟩ := Xi.exists_measurable_cadlag_version hξ.measurable hξ.cadlag
      let f (ω : Ω) (s : ℝ) := ENNReal.ofReal (Real.exp ((Z ω).1 s.toNNReal))
      have hf : Measurable (Function.uncurry f) := by
        apply Measurable.ennreal_ofReal
        apply Measurable.exp
        exact BGW.Skorokhod.DLoc.measurable_eval₂.comp
          ((hZ.comp measurable_fst).prodMk (measurable_real_toNNReal.comp measurable_snd))
      have hl : (fun ω => lifetime 1 (Z ω).1) =ᵐ[μ] fun ω => lifetime 1 (ξ ω) :=
        hv.mono fun ω hω => congrArg (lifetime 1) hω
      have hZm : Measurable (fun ω => lifetime 1 (Z ω).1) := by
        simp only [lifetime, one_mul]
        change Measurable (fun ω => ∫⁻ s in Ioi (0 : ℝ), f ω s ∂volume)
        exact hf.lintegral_prod_right
      have hm : AEMeasurable (fun ω => lifetime 1 (ξ ω)) μ := hZm.aemeasurable.congr hl
      exact ae_lt_top' hm (by
        rw [hmean]
        exact ENNReal.inv_ne_top.mpr fun hz => by
          have := ENNReal.ofReal_eq_zero.mp hz
          linarith)
    filter_upwards [hξ.cadlag, Xi.ae_tendsto_atBot hξ, hae1] with ω hcad hdecay hbase
    exact lifetime_lt_top_of_one_le hlarge hcad hdecay hbase

/-- Almost surely every driver determines a regular cell, simultaneously over all labels. -/
theorem ae_cellPathRegularity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    {γ : ℝ} {c : ℝ≥0} (hγ : 0 < γ) (hc : 0 < c) :
    ∀ᵐ ω ∂μ, ∀ u, LampertiPath.CellPathRegularity (cell γ c (ξ ω) u) := by
  have hone (u : Ulam) : ∀ᵐ ω ∂μ,
      IsCadlag (ξ ω u) ∧ ξ ω u 0 = 0 ∧ Tendsto (ξ ω u) atTop atBot ∧
      lifetime γ (ξ ω u) < ⊤ ∧ (∀ t, 0 ≤ drop (ξ ω u) t) ∧
      {t | 0 < drop (ξ ω u) t}.Infinite ∧
      InjOn (fun s => Real.exp (Function.leftLim (ξ ω u) s) - Real.exp (ξ ω u s))
        {t | 0 < drop (ξ ω u) t} := by
    let hX := hξ.isXi u
    filter_upwards [hX.cadlag, hX.zero, Xi.ae_tendsto_atBot hX,
      ae_lifetime_lt_top hX hγ, Xi.ae_drop_nonneg_and_lt_one hX,
      Xi.ae_jumps_dense hX, Xi.ae_daughterMass_injective hX] with ω
      hcad hz hdecay hlife hj hdense hinj
    refine ⟨hcad, hz, hdecay, hlife, fun t => (hj t).1, ?_, ?_⟩
    · apply infinite_of_forall_exists_gt
      intro a
      obtain ⟨s, hs, hne⟩ := hdense a (a + 1) (lt_add_one a)
      refine ⟨s, ?_, hs.1⟩
      have hs0 : 0 < s := bot_le.trans_lt hs.1
      exact lt_of_le_of_ne (hj s).1 (by
        intro heq
        apply hne
        rw [Xi.signedJump]
        have hd : drop (ξ ω u) s = 0 := heq.symm
        rw [drop] at hd
        exact sub_eq_zero.mpr (sub_eq_zero.mp hd).symm)
    · intro s hs t ht hst
      have hmem (r : ℝ≥0) (hr : 0 < drop (ξ ω u) r) : r ∈ Xi.jumpTimes (ξ ω u) := by
        refine ⟨pos_of_ne_zero (by rintro rfl; simp [drop, leftLim_eq_of_isBot isBot_zero] at hr),
          ?_⟩
        rw [Xi.signedJump, sub_ne_zero]
        intro heq
        rw [drop, heq, sub_self] at hr
        exact lt_irrefl 0 hr
      have heq : Xi.daughterMass (ξ ω u) s = Xi.daughterMass (ξ ω u) t := by
        simp only [Xi.daughterMass, Xi.signedJump]
        rw [show Real.exp (Function.leftLim (ξ ω u) s) *
          (1 - Real.exp ((ξ ω u) s - Function.leftLim (ξ ω u) s)) =
            Real.exp (Function.leftLim (ξ ω u) s) - Real.exp ((ξ ω u) s) by
          rw [Real.exp_sub, mul_sub, mul_one, mul_div_cancel₀ _ (Real.exp_ne_zero _)]]
        rw [show Real.exp (Function.leftLim (ξ ω u) t) *
          (1 - Real.exp ((ξ ω u) t - Function.leftLim (ξ ω u) t)) =
            Real.exp (Function.leftLim (ξ ω u) t) - Real.exp ((ξ ω u) t) by
          rw [Real.exp_sub, mul_sub, mul_one, mul_div_cancel₀ _ (Real.exp_ne_zero _)]]
        exact hst
      exact congrArg Subtype.val (hinj (a₁ := (⟨s, hmem s hs⟩ : Xi.jumpTimes (ξ ω u)))
        (a₂ := (⟨t, hmem t ht⟩ : Xi.jumpTimes (ξ ω u))) heq)
  filter_upwards [ae_all_iff.mpr hone] with ω hω
  exact LampertiPath.cell_regularity_of_regular_drivers hc
    (fun u => (hω u).1) (fun u => (hω u).2.1) (fun u => (hω u).2.2.1)
    (fun u => (hω u).2.2.2.1.ne) (fun u => (hω u).2.2.2.2.1)
    (fun u => (hω u).2.2.2.2.2.1) (fun u => (hω u).2.2.2.2.2.2)

/-- Positive Lamperti drops are parametrized by the driving jump times. -/
theorem tsum_drop_lamperti {γ : ℝ} {y : ℝ≥0 → ℝ} (hy : IsCadlag y)
    (hdecay : Tendsto y atTop atBot) (hlife : lifetime γ y < ⊤)
    (hnonneg : ∀ t, 0 ≤ drop y t) {q : ℝ} (hq : 0 < q) :
    (∑' t, ENNReal.ofReal (drop (lamperti γ y) t ^ q)) =
      ∑' s : Xi.jumpTimes y, ENNReal.ofReal
        ((Real.exp (Function.leftLim y s.1) *
          (1 - Real.exp (Xi.signedJump y s.1))) ^ q) := by
  let S : Set ℝ≥0 := {t | 0 < drop (lamperti γ y) t}
  have hpos (s : ℝ≥0) (hs : s ∈ Xi.jumpTimes y) : 0 < drop y s := by
    apply lt_of_le_of_ne (hnonneg s)
    intro hz
    apply hs.2
    rw [Xi.signedJump]
    have hd : drop y s = 0 := hz.symm
    rw [drop] at hd
    exact sub_eq_zero.mpr (sub_eq_zero.mp hd).symm
  let F (s : Xi.jumpTimes y) : S :=
    ⟨(clock γ y s.1).toNNReal,
      (LampertiPath.drop_lamperti_clock_pos_iff hy s.1).mpr (hpos s.1 s.2)⟩
  have hF : Function.Bijective F := by
    constructor
    · intro s t hst
      apply Subtype.ext
      apply (LampertiPath.strictMono_clock hy).injective
      have hh := congrArg (fun r : S => (r.1 : ℝ≥0∞)) hst
      simpa only [F, ENNReal.coe_toNNReal (LampertiPath.clock_ne_top hy _)] using hh
    · intro t
      obtain ⟨s, hs, hsp⟩ :=
        (LampertiPath.drop_lamperti_pos_iff_exists hy hdecay hlife.ne t.1).mp t.2
      have hs0 : s ≠ 0 := by
        rintro rfl
        simp [drop, leftLim_eq_of_isBot isBot_zero] at hsp
      have hsj : Xi.signedJump y s ≠ 0 := by
        rw [Xi.signedJump, sub_ne_zero]
        intro heq
        rw [drop, heq, sub_self] at hsp
        exact lt_irrefl 0 hsp
      refine ⟨⟨s, ⟨pos_iff_ne_zero.mpr hs0, hsj⟩⟩, ?_⟩
      apply Subtype.ext
      exact hs.symm
  let e : Xi.jumpTimes y ≃ S := Equiv.ofBijective F hF
  calc
    (∑' t, ENNReal.ofReal (drop (lamperti γ y) t ^ q)) =
        ∑' t, S.indicator (fun r => ENNReal.ofReal (drop (lamperti γ y) r ^ q)) t := by
      apply tsum_congr
      intro t
      by_cases ht : t ∈ S
      · simp [ht]
      · have hz : drop (lamperti γ y) t = 0 := by
          have hn : ¬0 < drop (lamperti γ y) t := ht
          have hnn := LampertiPath.drop_lamperti_nonneg hy hdecay hlife.ne hnonneg t
          exact le_antisymm (le_of_not_gt hn) hnn
        simp [indicator_of_notMem ht, hz, Real.zero_rpow hq.ne']
    _ = ∑' t : S, ENNReal.ofReal (drop (lamperti γ y) t.1 ^ q) :=
      (tsum_subtype S _).symm
    _ = ∑' s : Xi.jumpTimes y,
        ENNReal.ofReal (drop (lamperti γ y) (e s).1 ^ q) := (e.tsum_eq _).symm
    _ = _ := by
      apply tsum_congr
      intro s
      apply congrArg ENNReal.ofReal
      apply congrArg (fun z => z ^ q)
      rw [show (e s).1 = (clock γ y s.1).toNNReal from rfl,
        LampertiPath.drop_lamperti_clock hy, Xi.signedJump, Real.exp_sub,
        mul_sub, mul_one, mul_div_cancel₀ _ (Real.exp_ne_zero _)]

/-- Positive linear time change does not alter the sum of powers of drops. -/
theorem tsum_drop_scaled_one {γ : ℝ} {y : ℝ≥0 → ℝ} (hy : IsCadlag y)
    (hdecay : Tendsto y atTop atBot) (hlife : lifetime γ y < ⊤) {c : ℝ≥0} (hc : 0 < c)
    (hnonneg : ∀ t, 0 ≤ drop y t) {q : ℝ} (hq : 0 < q) :
    (∑' t, ENNReal.ofReal (drop (LampertiPath.scaled γ y 1 c) t ^ q)) =
      ∑' t, ENNReal.ofReal (drop (lamperti γ y) t ^ q) := by
  let Sl : Set ℝ≥0 := {t | 0 < drop (lamperti γ y) t}
  let Ss : Set ℝ≥0 := {t | 0 < drop (LampertiPath.scaled γ y 1 c) t}
  let F (t : Ss) : Sl := ⟨c * t.1, by
    change 0 < drop (lamperti γ y) (c * t.1)
    have hd := LampertiPath.drop_scaled (γ := γ) hy hdecay zero_lt_one hc t.1
    have ht : 0 < drop (LampertiPath.scaled γ y 1 c) t.1 := t.2
    rw [hd] at ht
    simpa using ht⟩
  have hF : Function.Bijective F := by
    constructor
    · intro s t hst
      apply Subtype.ext
      have hh := congrArg (fun z : Sl => z.1) hst
      exact mul_left_cancel₀ hc.ne' hh
    · intro t
      refine ⟨⟨c⁻¹ * t.1, ?_⟩, ?_⟩
      · change 0 < drop (LampertiPath.scaled γ y 1 c) (c⁻¹ * t.1)
        have hd := LampertiPath.drop_scaled (γ := γ) hy hdecay zero_lt_one hc (c⁻¹ * t.1)
        rw [hd]
        have ht : 0 < drop (lamperti γ y) t.1 := t.2
        simpa [mul_assoc, hc.ne'] using ht
      · apply Subtype.ext
        simp [F, hc.ne']
  let e : Ss ≃ Sl := Equiv.ofBijective F hF
  calc
    (∑' t, ENNReal.ofReal (drop (LampertiPath.scaled γ y 1 c) t ^ q)) =
        ∑' t, Ss.indicator (fun r => ENNReal.ofReal
          (drop (LampertiPath.scaled γ y 1 c) r ^ q)) t := by
      apply tsum_congr
      intro t
      by_cases ht : t ∈ Ss
      · simp [ht]
      · have hz : drop (LampertiPath.scaled γ y 1 c) t = 0 := by
          have hn : ¬0 < drop (LampertiPath.scaled γ y 1 c) t := ht
          have hnn := LampertiPath.drop_scaled_nonneg hy hdecay zero_lt_one hc
            (LampertiPath.drop_lamperti_nonneg hy hdecay hlife.ne hnonneg) t
          exact le_antisymm (le_of_not_gt hn) hnn
        simp [indicator_of_notMem ht, hz, Real.zero_rpow hq.ne']
    _ = ∑' t : Ss, ENNReal.ofReal (drop (LampertiPath.scaled γ y 1 c) t.1 ^ q) :=
      (tsum_subtype Ss (fun r => ENNReal.ofReal
        (drop (LampertiPath.scaled γ y 1 c) r ^ q))).symm
    _ = ∑' t : Ss, ENNReal.ofReal (drop (lamperti γ y) (e t).1 ^ q) := by
      apply tsum_congr
      intro t
      apply congrArg ENNReal.ofReal
      apply congrArg (fun z => z ^ q)
      have hd := LampertiPath.drop_scaled (γ := γ) hy hdecay zero_lt_one hc t.1
      simpa [e, F] using hd
    _ = ∑' t : Sl, ENNReal.ofReal (drop (lamperti γ y) t.1 ^ q) :=
      e.tsum_eq (fun t : Sl => ENNReal.ofReal (drop (lamperti γ y) t.1 ^ q))
    _ = ∑' t, Sl.indicator (fun r => ENNReal.ofReal (drop (lamperti γ y) r ^ q)) t :=
      tsum_subtype Sl (fun r => ENNReal.ofReal (drop (lamperti γ y) r ^ q))
    _ = ∑' t, ENNReal.ofReal (drop (lamperti γ y) t ^ q) := by
      apply tsum_congr
      intro t
      by_cases ht : t ∈ Sl
      · simp [ht]
      · have hz : drop (lamperti γ y) t = 0 := by
          have hn : ¬0 < drop (lamperti γ y) t := ht
          have hnn := LampertiPath.drop_lamperti_nonneg hy hdecay hlife.ne hnonneg t
          exact le_antisymm (le_of_not_gt hn) hnn
        simp [indicator_of_notMem ht, hz, Real.zero_rpow hq.ne']

/-- The real mean `q`-th moment of the daughter masses of the ancestor. -/
noncomputable def daughterMoment (q : ℝ) : ℝ :=
  (∫⁻ x, ENNReal.ofReal ((1 - x) ^ q) ∂nu).toReal / (-Psi q)

lemma kappa_ne_bot (q : ℝ) : kappa q ≠ ⊥ := by
  simp [kappa]

lemma kappa_ne_top_iff {q : ℝ} :
    kappa q ≠ ⊤ ↔ (∫⁻ x, ENNReal.ofReal ((1 - x) ^ q) ∂nu) ≠ ⊤ := by
  constructor
  · intro hk ht
    apply hk
    rw [kappa, ht]
    simp
  · intro ht
    exact EReal.add_ne_top (EReal.coe_ne_top _) (by simpa using ht)

/-- The daughter-mass expectation in `ENNReal` is the coercion of its real value. -/
theorem lintegral_daughterMass_rpow_eq_ofReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ)
    {q : ℝ} (hq : 3 / 2 < q) (hPsi : Psi q < 0) (hk : kappa q ≠ ⊤) :
    (∫⁻ ω, ∑' s : Xi.jumpTimes (ξ ω), ENNReal.ofReal
      ((Real.exp (Function.leftLim (ξ ω) s.1) *
        (1 - Real.exp (Xi.signedJump (ξ ω) s.1))) ^ q) ∂μ) =
      ENNReal.ofReal (daughterMoment q) := by
  rw [Xi.lintegral_daughterMass_rpow hξ hq hPsi]
  have hA : (∫⁻ x, ENNReal.ofReal ((1 - x) ^ q) ∂nu) ≠ ⊤ :=
    kappa_ne_top_iff.mp hk
  rw [daughterMoment, div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (neg_pos.mpr hPsi),
    div_eq_mul_inv, ENNReal.ofReal_mul (ENNReal.toReal_nonneg),
    ENNReal.ofReal_toReal hA, ENNReal.ofReal_inv_of_pos (neg_pos.mpr hPsi)]

/-- The real daughter moment simplifies in terms of `kappa`. -/
theorem daughterMoment_eq_one_sub {q : ℝ} (hPsi : Psi q < 0) (hk : kappa q ≠ ⊤) :
    daughterMoment q = 1 - (kappa q).toReal / Psi q := by
  have hA : (∫⁻ x, ENNReal.ofReal ((1 - x) ^ q) ∂nu) ≠ ⊤ := kappa_ne_top_iff.mp hk
  have hκ : (kappa q).toReal = Psi q + (∫⁻ x, ENNReal.ofReal ((1 - x) ^ q) ∂nu).toReal := by
    have he : kappa q =
        ((Psi q + (∫⁻ x, ENNReal.ofReal ((1 - x) ^ q) ∂nu).toReal : ℝ) : EReal) := by
      rw [kappa, EReal.coe_add]
      congr 1
      exact (EReal.coe_ennreal_toReal hA).symm
    rw [he, EReal.toReal_coe]
  rw [daughterMoment, hκ]
  field_simp [hPsi.ne]
  ring

/-- A negative `kappa` makes the real daughter moment smaller than one. -/
theorem daughterMoment_lt_one {q : ℝ} (hPsi : Psi q < 0) (hk : kappa q < 0) :
    daughterMoment q < 1 := by
  rw [daughterMoment_eq_one_sub hPsi (ne_top_of_lt hk)]
  have hkreal : (kappa q).toReal < 0 := by
    have hkbot : kappa q ≠ ⊥ := kappa_ne_bot q
    rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal (ne_top_of_lt hk) hkbot]
    exact hk
  have hdiv : 0 < (kappa q).toReal / Psi q := div_pos_of_neg_of_neg hkreal hPsi
  linarith

/-- The geometric series of daughter moments equals `Psi / kappa`. -/
theorem tsum_daughterMoment {q : ℝ} (hPsi : Psi q < 0) (hk : kappa q < 0) :
    (∑' n : ℕ, daughterMoment q ^ n) = Psi q / (kappa q).toReal := by
  have htop : kappa q ≠ ⊤ := ne_top_of_lt hk
  have hlt := daughterMoment_lt_one hPsi hk
  have hnonneg : 0 ≤ daughterMoment q := by
    exact div_nonneg ENNReal.toReal_nonneg (neg_pos.mpr hPsi).le
  rw [tsum_geometric_of_lt_one hnonneg hlt, daughterMoment_eq_one_sub hPsi htop]
  have hkreal : (kappa q).toReal ≠ 0 := by
    intro hz
    have hkbot : kappa q ≠ ⊥ := kappa_ne_bot q
    have := EReal.coe_toReal htop hkbot
    rw [hz] at this
    simp only [EReal.coe_zero] at this
    rw [← this] at hk
    exact lt_irrefl 0 hk
  field_simp [hPsi.ne, hkreal]
  ring

/-- Expected sum of `q`-th powers of the ranked daughter masses of the ancestor. -/
theorem lintegral_tsum_ancestor_jumpSize {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    {γ : ℝ} {c : ℝ≥0} (hγ : 0 < γ) (hc : 0 < c)
    {q : ℝ} (hq : 3 / 2 < q) (hPsi : Psi q < 0) (hk : kappa q ≠ ⊤) :
    (∫⁻ ω, ∑' j, ENNReal.ofReal (jumpSize (cell γ c (ξ ω) []) j ^ q) ∂μ) =
      ENNReal.ofReal (daughterMoment q) := by
  let hX := hξ.isXi []
  rw [← lintegral_daughterMass_rpow_eq_ofReal hX hq hPsi hk]
  apply lintegral_congr_ae
  filter_upwards [ae_cellPathRegularity μ hξ hγ hc, hX.cadlag,
    Xi.ae_tendsto_atBot hX, ae_lifetime_lt_top hX hγ,
    Xi.ae_drop_nonneg_and_lt_one hX] with ω hreg hcad hdecay hlife hdrop
  let hcell := hreg []
  have heq : cell γ c (ξ ω) [] = LampertiPath.scaled γ (ξ ω []) 1 c := by
    funext t
    simp [cell, LampertiPath.scaled]
  calc
    (∑' j, ENNReal.ofReal (jumpSize (cell γ c (ξ ω) []) j ^ q)) =
        ∑' t, ENNReal.ofReal (drop (cell γ c (ξ ω) []) t ^ q) :=
      LampertiPath.tsum_jumpSize hcell.2.1 hcell.2.2.2.1.choose_spec.2.2.1
        hcell.2.2.2.2.2 hcell.2.2.1 (fun x => ENNReal.ofReal (x ^ q))
        (by simp [Real.zero_rpow (show q ≠ 0 by linarith)])
    _ = ∑' t, ENNReal.ofReal (drop (LampertiPath.scaled γ (ξ ω []) 1 c) t ^ q) := by
      rw [heq]
    _ = ∑' t, ENNReal.ofReal (drop (lamperti γ (ξ ω [])) t ^ q) :=
      tsum_drop_scaled_one hcad hdecay hlife hc (fun t => (hdrop t).1) (by linarith)
    _ = _ := tsum_drop_lamperti hcad hdecay hlife (fun t => (hdrop t).1) (by linarith)


end PlanarMapsGrowthFragmentations.CellMoments
