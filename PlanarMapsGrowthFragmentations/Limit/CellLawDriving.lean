/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.CellLawMeasurable
public import PlanarMapsGrowthFragmentations.Limit.CellMoments
public import BGW.Probability.NNRealLebesgue

/-!
# Everywhere-regular versions of random drivers

Outside a measurable null cover, an almost-surely regular driving system is left unchanged. In
the cover it is replaced by one regular deterministic system. This gives a jointly measurable,
everywhere-regular version, almost surely equal to the original drivers.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.CellLaw.Driving

open CellLaw.Measurable CellLaw.Ranked CellMoments LampertiPath

/-- All drivers satisfy the deterministic regularity conditions simultaneously almost surely. -/
theorem ae_regularCellDrivers {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    {γ : ℝ} (hγ : 0 < γ) : ∀ᵐ ω ∂μ, RegularCellDrivers γ (ξ ω) := by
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
  filter_upwards [ae_all_iff.2 hone] with ω hω
  exact ⟨fun u => (hω u).1, fun u => (hω u).2.1, fun u => (hω u).2.2.1,
    fun u => (hω u).2.2.2.1.ne, fun u => (hω u).2.2.2.2.1,
    fun u => (hω u).2.2.2.2.2.1, fun u => (hω u).2.2.2.2.2.2⟩

/-- Replacement by `y₀` on a prescribed measurable null set. -/
noncomputable def regularizeDrivers {Ω : Type*} (N : Set Ω)
    (y₀ : Ulam → ℝ≥0 → ℝ) (ξ : Ω → Ulam → ℝ≥0 → ℝ) : Ω → Ulam → ℝ≥0 → ℝ :=
  open Classical in fun ω u t => if ω ∈ N then y₀ u t else ξ ω u t

/-- There is an everywhere-regular, jointly measurable version which agrees with `ξ` almost
surely at every driver, word and time simultaneously. -/
theorem exists_regular_version {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    {γ : ℝ} {c : ℝ≥0} (hγ : 0 < γ) (_hc : 0 < c) :
    ∃ η : Ω → Ulam → ℝ≥0 → ℝ, (∀ ω, RegularCellDrivers γ (η ω)) ∧
      (∀ u t, Measurable fun ω => η ω u t) ∧ ∀ᵐ ω ∂μ, ∀ u t, η ω u t = ξ ω u t := by
  classical
  obtain ⟨ω₀, hω₀⟩ := (ae_regularCellDrivers hξ hγ).exists
  let N := toMeasurable μ {ω | ¬ RegularCellDrivers γ (ξ ω)}
  have hNmeas : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN : μ N = 0 := by
    change μ (toMeasurable μ {ω | ¬ RegularCellDrivers γ (ξ ω)}) = 0
    rw [measure_toMeasurable]
    exact ae_iff.mp (ae_regularCellDrivers hξ hγ)
  have hout : ∀ᵐ ω ∂μ, ω ∉ N := by
    apply ae_iff.mpr
    simpa only [not_not, Set.ofPred_mem_eq] using hN
  let η := regularizeDrivers N (ξ ω₀) ξ
  have hreg : ∀ ω, RegularCellDrivers γ (η ω) := by
    intro ω
    by_cases hω : ω ∈ N
    · change RegularCellDrivers γ (regularizeDrivers N (ξ ω₀) ξ ω)
      have heq : regularizeDrivers N (ξ ω₀) ξ ω = ξ ω₀ := by
        funext u t
        exact ite_eq_left hω
      rw [heq]
      exact hω₀
    · have hgood : RegularCellDrivers γ (ξ ω) := by
        by_contra hbad
        exact hω (subset_toMeasurable _ _ hbad)
      change RegularCellDrivers γ (regularizeDrivers N (ξ ω₀) ξ ω)
      have heq : regularizeDrivers N (ξ ω₀) ξ ω = ξ ω := by
        funext u t
        exact ite_eq_right hω
      rw [heq]
      exact hgood
  refine ⟨η, hreg, ?_, ?_⟩
  · intro u t
    exact Measurable.ite hNmeas measurable_const (hξ.isXi u |>.measurable t)
  · filter_upwards [hout] with ω hω u t
    change (if ω ∈ N then ξ ω₀ u t else ξ ω u t) = ξ ω u t
    simp only [hω, ↓reduceIte]

private theorem driver_congr {Ω : Type*} [MeasurableSpace Ω] {η ξ : Ω → Ulam → ℝ≥0 → ℝ}
    {μ : Measure Ω}
    (heq : ∀ᵐ ω ∂μ, ∀ u t, η ω u t = ξ ω u t) {A : Type*}
    (F : (Ulam → ℝ≥0 → ℝ) → A) : ∀ᵐ ω ∂μ, F (η ω) = F (ξ ω) :=
  heq.mono fun _ hω => congrArg F (funext fun u => funext fun t => hω u t)

private theorem driver_congr_prod {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {η ξ : Ω → Ulam → ℝ≥0 → ℝ}
    (heq : ∀ᵐ ω ∂μ, ∀ u t, η ω u t = ξ ω u t) {A : Type*}
    (F : (Ulam → ℝ≥0 → ℝ) → ℝ≥0 → A) :
    (fun p : Ω × ℝ≥0 => F (η p.1) p.2) =ᵐ[μ.prod BGW.Probability.lebNN]
      fun p : Ω × ℝ≥0 => F (ξ p.1) p.2 := by
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ)
    (ν := BGW.Probability.lebNN)).ae (driver_congr heq F)] with p hp
  exact congrFun hp p.2

/-- Cells of a driving system are jointly a.e.-measurable. -/
theorem aemeasurable_cell {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    {γ : ℝ} {c : ℝ≥0} (hγ : 0 < γ) (hc : 0 < c) (u : Ulam) :
    AEMeasurable (fun p : Ω × ℝ≥0 => cell γ c (ξ p.1) u p.2)
      (μ.prod BGW.Probability.lebNN) := by
  obtain ⟨η, hreg, hmeas, heq⟩ := exists_regular_version hξ hγ hc
  have hm := measurable_cell (fun ω => (hreg ω).cadlag) hmeas hc hreg u
  exact hm.aemeasurable.congr (driver_congr_prod heq fun y t => cell γ c y u t)

/-- Cells at a fixed age are a.e.-measurable. -/
theorem aemeasurable_cell_apply {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    {γ : ℝ} {c : ℝ≥0} (hγ : 0 < γ) (hc : 0 < c) (u : Ulam) (t : ℝ≥0) :
    AEMeasurable (fun ω => cell γ c (ξ ω) u t) μ := by
  obtain ⟨η, hreg, hmeas, heq⟩ := exists_regular_version hξ hγ hc
  have hm := measurable_cell (fun ω => (hreg ω).cadlag) hmeas hc hreg u
  exact (hm.comp (measurable_id.prodMk measurable_const)).aemeasurable.congr
    (driver_congr heq fun y => cell γ c y u t)

/-- Ranked cell sizes are a.e.-measurable, with no extra regularity hypothesis. -/
theorem aemeasurable_jumpSize {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    {γ : ℝ} {c : ℝ≥0} (hγ : 0 < γ) (hc : 0 < c) (u : Ulam) (j : ℕ) :
    AEMeasurable (fun ω => jumpSize (cell γ c (ξ ω) u) j) μ := by
  obtain ⟨η, hreg, hmeas, heq⟩ := exists_regular_version hξ hγ hc
  have hparent : ∀ ω, IsCadlag (cell γ c (η ω) u) :=
    fun ω => (cell_regularity_of_regular_drivers hc (hreg ω).cadlag (hreg ω).zero
      (hreg ω).decay (hreg ω).lifetime (hreg ω).nonneg (hreg ω).infinite
      (hreg ω).ties u).2.1
  have hcell := measurable_cell (fun ω => (hreg ω).cadlag) hmeas hc hreg u
  have heval : ∀ t, Measurable fun ω => cell γ c (η ω) u t :=
    fun t => hcell.comp (measurable_id.prodMk measurable_const)
  have habs : ∀ ω, ∃ T : ℝ≥0, ∀ t ≥ T, cell γ c (η ω) u t = 0 := by
    intro ω
    obtain ⟨T, -, -, habs, -⟩ := (cell_regularity_of_regular_drivers hc
      (hreg ω).cadlag (hreg ω).zero (hreg ω).decay (hreg ω).lifetime
      (hreg ω).nonneg (hreg ω).infinite (hreg ω).ties u).2.2.2.1
    exact ⟨T, habs⟩
  exact (measurable_jumpSize hparent heval habs j).aemeasurable.congr
    (driver_congr heq fun y => jumpSize (cell γ c y u) j)

/-- Ranked cell times are a.e.-measurable, with no extra regularity hypothesis. -/
theorem aemeasurable_jumpTime {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    {γ : ℝ} {c : ℝ≥0} (hγ : 0 < γ) (hc : 0 < c) (u : Ulam) (j : ℕ) :
    AEMeasurable (fun ω => jumpTime (cell γ c (ξ ω) u) j) μ := by
  obtain ⟨η, hreg, hmeas, heq⟩ := exists_regular_version hξ hγ hc
  exact (measurable_cell_jumpTime (fun ω => (hreg ω).cadlag) hmeas hc hreg u j).aemeasurable.congr
    (driver_congr heq fun y => jumpTime (cell γ c y u) j)

/-- Cell birth ages are a.e.-measurable. -/
theorem aemeasurable_birthAge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    {γ : ℝ} {c : ℝ≥0} (hγ : 0 < γ) (hc : 0 < c) (u : Ulam) :
    AEMeasurable (fun ω => birthAge γ c (ξ ω) u) μ := by
  cases u with
  | nil => exact aemeasurable_const
  | cons j u => exact aemeasurable_jumpTime hξ hγ hc u j

/-- Cell birth times are a.e.-measurable. -/
theorem aemeasurable_birthTime {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    {γ : ℝ} {c : ℝ≥0} (hγ : 0 < γ) (hc : 0 < c) (u : Ulam) :
    AEMeasurable (fun ω => birthTime γ c (ξ ω) u) μ := by
  obtain ⟨η, hreg, hmeas, heq⟩ := exists_regular_version hξ hγ hc
  exact (measurable_birthTime (fun ω => (hreg ω).cadlag) hmeas hc hreg u).aemeasurable.congr
    (driver_congr heq fun y => birthTime γ c y u)

/-- Absolute-time cells are jointly a.e.-measurable. -/
theorem aemeasurable_cellAt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    {γ : ℝ} {c : ℝ≥0} (hγ : 0 < γ) (hc : 0 < c) (u : Ulam) :
    AEMeasurable (fun p : Ω × ℝ≥0 => cellAt γ c (ξ p.1) u p.2)
      (μ.prod BGW.Probability.lebNN) := by
  obtain ⟨η, hreg, hmeas, heq⟩ := exists_regular_version hξ hγ hc
  have hm := measurable_cellAt (fun ω => (hreg ω).cadlag) hmeas hc hreg u
  exact hm.aemeasurable.congr (driver_congr_prod heq fun y t => cellAt γ c y u t)

/-- Absolute-time cells at a fixed time are a.e.-measurable. -/
theorem aemeasurable_cellAt_apply {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → Ulam → ℝ≥0 → ℝ} (hξ : IsDriving ξ μ)
    {γ : ℝ} {c : ℝ≥0} (hγ : 0 < γ) (hc : 0 < c) (u : Ulam) (t : ℝ≥0) :
    AEMeasurable (fun ω => cellAt γ c (ξ ω) u t) μ := by
  obtain ⟨η, hreg, hmeas, heq⟩ := exists_regular_version hξ hγ hc
  have hm := measurable_cellAt (fun ω => (hreg ω).cadlag) hmeas hc hreg u
  exact (hm.comp (measurable_id.prodMk measurable_const)).aemeasurable.congr
    (driver_congr heq fun y => cellAt γ c y u t)

end PlanarMapsGrowthFragmentations.CellLaw.Driving
