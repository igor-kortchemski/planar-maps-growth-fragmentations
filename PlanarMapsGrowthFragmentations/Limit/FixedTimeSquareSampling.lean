/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.FixedTimeSquareClock

/-!
# Sampling square compensation on a time grid
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology Function
open BGW.Skorokhod
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.FixedTime

open Xi LampertiPath

private noncomputable def grid (h : ℝ≥0) (n : ℕ) : ℝ≥0 := n * h

private theorem grid_mono (h : ℝ≥0) : Monotone (grid h) :=
  fun _ _ hab => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) zero_le

private theorem grid_succ (h : ℝ≥0) (n : ℕ) : grid h (n + 1) = grid h n + h := by
  simp [grid, add_mul]

private noncomputable def gridStop (γ : ℝ) (t h : ℝ≥0) (f : DLoc) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if clock γ f.1 (grid h n) < (t : ℝ≥0∞) then n + 1 else gridStop γ t h f n

private theorem gridStop_eq_of_clock_lt {γ : ℝ} {t h : ℝ≥0} {f : DLoc} {n : ℕ}
    (hn : clock γ f.1 (grid h n) < (t : ℝ≥0∞)) : gridStop γ t h f n = n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [gridStop, ite_eq_left]
    exact ((strictMono_clock f.2).monotone (grid_mono h (Nat.le_succ n))).trans_lt hn

private theorem clock_le_clock_gridStop {γ : ℝ} {t h : ℝ≥0} {f : DLoc} {n : ℕ}
    (hn : (t : ℝ≥0∞) ≤ clock γ f.1 (grid h n)) :
    (t : ℝ≥0∞) ≤ clock γ f.1 (grid h (gridStop γ t h f n)) := by
  induction n with
  | zero => exact hn
  | succ n ih =>
    rw [gridStop]
    split_ifs with htest
    · exact hn
    · exact ih (le_of_not_gt htest)

private theorem clock_gridStop_pred_lt {γ : ℝ} {t h : ℝ≥0} {f : DLoc} {n : ℕ}
    (hn : 0 < gridStop γ t h f n) :
    clock γ f.1 (grid h (gridStop γ t h f n - 1)) < (t : ℝ≥0∞) := by
  induction n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n ih =>
    rw [gridStop] at hn ⊢
    split_ifs at hn ⊢ with htest
    · simpa only [Nat.add_sub_cancel] using htest
    · exact ih hn

private theorem measurable_clock_at (γ : ℝ) (a : ℝ≥0) :
    Measurable fun f : DLoc => clock γ f.1 a :=
  (CellMeasurable.measurable_clock (fun f : DLoc => f.2) DLoc.measurable_eval γ).comp
    (measurable_id.prodMk measurable_const)

private noncomputable def budget (f : DLoc) (s : ℝ≥0) : ℝ≥0∞ :=
  rawSquare f.1 s + windowSquare f.1 0 s

private noncomputable def stoppedBudget (γ : ℝ) (t h : ℝ≥0) (n : ℕ) (f : DLoc) : ℝ≥0∞ :=
  budget f (grid h (gridStop γ t h f n))

private theorem measurable_budget (s : ℝ≥0) : Measurable fun f : DLoc => budget f s :=
  (measurable_rawSquare s).add (measurable_windowSquare 0 s)

private theorem measurable_stoppedBudget (γ : ℝ) (t h : ℝ≥0) (n : ℕ) :
    Measurable (stoppedBudget γ t h n) := by
  induction n with
  | zero =>
    change Measurable fun f => budget f (grid h 0)
    exact measurable_budget _
  | succ n ih =>
    have he (f : DLoc) : stoppedBudget γ t h (n + 1) f =
        if clock γ f.1 (grid h n) < (t : ℝ≥0∞) then budget f (grid h (n + 1))
        else stoppedBudget γ t h n f := by
      unfold stoppedBudget
      rw [gridStop]
      split_ifs <;> rfl
    change Measurable fun f => stoppedBudget γ t h (n + 1) f
    simp_rw [he]
    exact (measurable_budget _).ite
      (measurableSet_lt (measurable_clock_at γ (grid h n)) measurable_const) ih

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- At the first grid point where the clock reaches the observation time, capped by a
deterministic grid horizon, the compensated square still has mean one. -/
private theorem lintegral_stoppedBudget {Z : Ω → DLoc} (hZ : Measurable Z)
    (hξ : IsXi (fun ω => (Z ω).1) μ) (γ : ℝ) (t h : ℝ≥0) (n : ℕ) :
    (∫⁻ ω, stoppedBudget γ t h n (Z ω) ∂μ) = 1 := by
  let := Xi.isProbabilityMeasure hξ
  induction n with
  | zero =>
    change (∫⁻ ω, budget (Z ω) (grid h 0) ∂μ) = 1
    have hz : grid h 0 = 0 := by simp [grid]
    rw [hz]
    exact lintegral_rawSquare_add_windowSquare hξ 0
  | succ n ih =>
    let a := grid h n
    let A : Set Ω := {ω | clock γ (Z ω).1 a < (t : ℝ≥0∞)}
    have hA : MeasurableSet A :=
      measurableSet_lt ((measurable_clock_at γ a).comp hZ) measurable_const
    let b (ω : Ω) := if ω ∈ A then windowSquare (Z ω).1 0 a
      else stoppedBudget γ t h n (Z ω)
    have hb : Measurable b :=
      ((measurable_windowSquare 0 a).comp hZ).ite hA
        ((measurable_stoppedBudget γ t h n).comp hZ)
    let w (ω : Ω) := if ω ∈ A then rawSquare (Z ω).1 a else 0
    let v (ω : Ω) := if ω ∈ A then
      rawSquare (Z ω).1 (a + h) + windowSquare (Z ω).1 a (a + h) else 0
    have hnew (ω : Ω) : stoppedBudget γ t h (n + 1) (Z ω) = b ω + v ω := by
      by_cases hw : ω ∈ A
      · have ht : clock γ (Z ω).1 a < (t : ℝ≥0∞) := hw
        simp only [stoppedBudget, gridStop, show grid h n = a from rfl, ht, ite_eq_left,
          grid_succ, budget, b, v, hw]
        rw [windowSquare_add _ zero_le le_self_add]
        ac_rfl
      · have ht : ¬ clock γ (Z ω).1 a < (t : ℝ≥0∞) := hw
        simp [stoppedBudget, gridStop, show grid h n = a from rfl, ht, b, v, hw]
    have hold (ω : Ω) : stoppedBudget γ t h n (Z ω) = b ω + w ω := by
      by_cases hw : ω ∈ A
      · rw [stoppedBudget, gridStop_eq_of_clock_lt (show clock γ (Z ω).1 a < t from hw)]
        simp [b, w, hw, budget, a, add_comm]
      · simp [b, w, hw]
    have hv : (∫⁻ ω, v ω ∂μ) = ∫⁻ ω, w ω ∂μ := lintegral_clock_gate hZ hξ γ t a h
    calc
      _ = ∫⁻ ω, b ω + v ω ∂μ := lintegral_congr hnew
      _ = (∫⁻ ω, b ω ∂μ) + ∫⁻ ω, v ω ∂μ := lintegral_add_left hb v
      _ = (∫⁻ ω, b ω ∂μ) + ∫⁻ ω, w ω ∂μ := by rw [hv]
      _ = ∫⁻ ω, b ω + w ω ∂μ := (lintegral_add_left hb w).symm
      _ = 1 := (lintegral_congr fun ω => (hold ω).symm).trans ih

/-- The daughters born by physical time `t`, expressed in raw jump coordinates. -/
noncomputable def clockDaughterSquare (γ : ℝ) (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  open Classical in
  ∑' s : jumpTimes f, if clock γ f s.1 ≤ (t : ℝ≥0∞) then daughterSquare f s.1 else 0

private noncomputable def mesh (n : ℕ) : ℝ≥0 := 1 / (n + 1 : ℝ≥0)

private def horizon (n : ℕ) : ℕ := (n + 1) ^ 2

private theorem grid_horizon (n : ℕ) : grid (mesh n) (horizon n) = n + 1 := by
  have hn : (n : ℝ≥0) + 1 ≠ 0 := by positivity
  simp only [grid, mesh, horizon, pow_two, Nat.cast_mul, Nat.cast_succ]
  rw [mul_one_div, mul_div_cancel_right₀ _ hn]

private noncomputable def sampledTime (γ : ℝ) (t : ℝ≥0) (f : DLoc) (n : ℕ) : ℝ≥0 :=
  grid (mesh n) (gridStop γ t (mesh n) f (horizon n))

private theorem eventually_le_sampledTime (γ : ℝ) (t : ℝ≥0) (f : DLoc) {s : ℝ≥0}
    (hs : clock γ f.1 s ≤ (t : ℝ≥0∞)) : ∀ᶠ n in atTop, s ≤ sampledTime γ t f n := by
  obtain ⟨N, hN⟩ := exists_nat_ge s
  filter_upwards [eventually_ge_atTop N] with n hn
  have hH : s ≤ grid (mesh n) (horizon n) := by
    rw [grid_horizon]
    exact hN.trans ((Nat.cast_le.mpr hn).trans le_self_add)
  by_cases hh : clock γ f.1 (grid (mesh n) (horizon n)) < (t : ℝ≥0∞)
  · simpa only [sampledTime, gridStop_eq_of_clock_lt hh] using hH
  · exact (strictMono_clock f.2).le_iff_le.mp
      (hs.trans (clock_le_clock_gridStop (le_of_not_gt hh)))

private theorem sampledTime_le (γ : ℝ) (t : ℝ≥0) (f : DLoc)
    (ht : (t : ℝ≥0∞) < lifetime γ f.1) (n : ℕ) :
    sampledTime γ t f n ≤ inverseClock γ f.1 t + mesh n := by
  let k := gridStop γ t (mesh n) f (horizon n)
  by_cases hk : k = 0
  · change grid (mesh n) k ≤ _
    simp [hk, grid]
  · have hh := clock_gridStop_pred_lt (show 0 < k from Nat.pos_of_ne_zero hk)
    rw [← clock_inverseClock f.2 ht] at hh
    have hu := (strictMono_clock f.2).le_iff_le.mp hh.le
    change grid (mesh n) k ≤ _
    have he : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)
    rw [← he, grid_succ]
    exact add_le_add_left hu _

private theorem tendsto_sampledTime (γ : ℝ) (t : ℝ≥0) (f : DLoc)
    (ht : (t : ℝ≥0∞) < lifetime γ f.1) :
    Tendsto (sampledTime γ t f) atTop (𝓝[≥] inverseClock γ f.1 t) := by
  have hl := eventually_le_sampledTime γ t f (clock_inverseClock f.2 ht).le
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, hl⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds _ hl
    (Eventually.of_forall (sampledTime_le γ t f ht))
  simpa only [mesh, add_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).const_add (inverseClock γ f.1 t)

private theorem timedSquare_le_liminf (γ : ℝ) (t : ℝ≥0) (f : DLoc) :
    ENNReal.ofReal (lamperti γ f.1 t ^ (2 : ℝ)) + clockDaughterSquare γ f.1 t ≤
      liminf (fun n => stoppedBudget γ t (mesh n) (horizon n) f) atTop := by
  classical
  let d (s : jumpTimes f.1) :=
    if clock γ f.1 s.1 ≤ (t : ℝ≥0∞) then daughterSquare f.1 s.1 else 0
  change _ + ∑' s, d s ≤ _
  rw [ENNReal.tsum_eq_iSup_sum, ENNReal.add_iSup]
  apply iSup_le
  intro S
  have hsum : ∀ᶠ n in atTop, ∑ s ∈ S, d s ≤ windowSquare f.1 0 (sampledTime γ t f n) := by
    have hs (s : jumpTimes f.1) : ∀ᶠ n in atTop, d s ≤
        if s.1 ∈ Ioc 0 (sampledTime γ t f n) then daughterSquare f.1 s.1 else 0 := by
      by_cases h : clock γ f.1 s.1 ≤ (t : ℝ≥0∞)
      · filter_upwards [eventually_le_sampledTime γ t f h] with n hn
        simp [d, h, Set.mem_Ioc, s.2.1, hn]
      · simp [d, h]
    filter_upwards [S.eventually_all.mpr fun s _ => hs s] with n hn
    exact (Finset.sum_le_sum hn).trans (ENNReal.sum_le_tsum S)
  by_cases ht : (t : ℝ≥0∞) < lifetime γ f.1
  · have hcont : Tendsto (fun n => rawSquare f.1 (sampledTime γ t f n)) atTop
        (𝓝 (ENNReal.ofReal (lamperti γ f.1 t ^ (2 : ℝ)))) := by
      rw [lamperti_eq_exp f.2 ht, ← Real.exp_mul, mul_comm (f.1 _) 2]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (Real.continuous_exp.continuousAt.tendsto.comp
          (((continuousWithinAt_Ioi_iff_Ici.mp (f.2.isRightContinuous _)).tendsto.comp
            (tendsto_sampledTime γ t f ht)).const_mul 2))
    rw [← (hcont.add tendsto_const_nhds).liminf_eq]
    refine liminf_le_liminf (hv := ⟨0, Eventually.of_forall fun _ => zero_le⟩)
      (hu := ⟨⊤, fun _ _ => le_top⟩) ?_
    filter_upwards [hsum] with n hn
    exact add_le_add_right hn _
  · rw [lamperti_eq_zero (le_of_not_gt ht), Real.zero_rpow (by norm_num),
      ENNReal.ofReal_zero, zero_add, ← liminf_const (f := atTop (α := ℕ)) (∑ s ∈ S, d s)]
    refine liminf_le_liminf (hv := ⟨0, Eventually.of_forall fun _ => zero_le⟩)
      (hu := ⟨⊤, fun _ _ => le_top⟩) ?_
    filter_upwards [hsum] with n hn
    exact hn.trans le_add_self

/-- At fixed physical time the expected square of the cell and the expected squares of its
daughters already born sum to at most one. -/
theorem lintegral_lamperti_add_clockDaughterSquare {Z : Ω → DLoc} (hZ : Measurable Z)
    (hξ : IsXi (fun ω => (Z ω).1) μ) (γ : ℝ) (t : ℝ≥0) :
    (∫⁻ ω, ENNReal.ofReal (lamperti γ (Z ω).1 t ^ (2 : ℝ)) +
      clockDaughterSquare γ (Z ω).1 t ∂μ) ≤ 1 := by
  calc
    _ ≤ ∫⁻ ω, liminf (fun n => stoppedBudget γ t (mesh n) (horizon n) (Z ω)) atTop ∂μ :=
      lintegral_mono fun ω => timedSquare_le_liminf γ t (Z ω)
    _ ≤ liminf (fun n => ∫⁻ ω, stoppedBudget γ t (mesh n) (horizon n) (Z ω) ∂μ) atTop :=
      lintegral_liminf_le fun n => (measurable_stoppedBudget γ t _ _).comp hZ
    _ = 1 := by simp_rw [lintegral_stoppedBudget hZ hξ]; exact liminf_const _

end PlanarMapsGrowthFragmentations.FixedTime
