/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.ClockBasic

/-!
# Local and global clocks for half-line `J₁` convergence

The definition of `J1Tendsto` asks for clocks whose displacement is globally small. This file
proves that it is equivalent to the more usual local condition. A clock is truncated to move at
unit speed outside a sufficiently remote horizon; this preserves every fixed compact window.
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal

namespace PlanarMapsGrowthFragmentations

namespace K4Clocks


noncomputable def truncateClockFun (c : ℝ≥0 ≃o ℝ≥0) (T : ℝ≥0) (t : ℝ≥0) : ℝ≥0 :=
  c (min t T) + (t - min t T)

@[simp] theorem truncateClockFun_of_le (c : ℝ≥0 ≃o ℝ≥0) {T t : ℝ≥0} (ht : t ≤ T) :
    truncateClockFun c T t = c t := by
  simp [truncateClockFun, min_eq_left ht]

theorem truncateClockFun_of_gt (c : ℝ≥0 ≃o ℝ≥0) {T t : ℝ≥0} (ht : T ≤ t) :
    truncateClockFun c T t = c T + (t - T) := by
  simp [truncateClockFun, min_eq_right ht]

theorem strictMono_truncateClockFun (c : ℝ≥0 ≃o ℝ≥0) (T : ℝ≥0) :
    StrictMono (truncateClockFun c T) := by
  intro a b hab
  by_cases hb : b ≤ T
  · have ha : a ≤ T := hab.le.trans hb
    rw [truncateClockFun_of_le c ha, truncateClockFun_of_le c hb]
    exact c.strictMono hab
  · have hTb : T < b := lt_of_not_ge hb
    have hT : T ≤ b := hTb.le
    rw [truncateClockFun_of_gt c hT]
    by_cases ha : a ≤ T
    · rw [truncateClockFun_of_le c ha]
      have hac : c a ≤ c T := c.monotone ha
      have hpos : 0 < b - T := tsub_pos_of_lt hTb
      exact lt_of_le_of_lt hac (lt_add_of_pos_right _ hpos)
    · have hTa : T ≤ a := (lt_of_not_ge ha).le
      rw [truncateClockFun_of_gt c hTa]
      simpa only [add_comm] using add_lt_add_left (tsub_lt_tsub_right_of_le hTa hab) (c T)

theorem surjective_truncateClockFun (c : ℝ≥0 ≃o ℝ≥0) (T : ℝ≥0) :
    Function.Surjective (truncateClockFun c T) := by
  intro y
  by_cases hy : y ≤ c T
  · refine ⟨c.symm y, ?_⟩
    have hyT : c.symm y ≤ T := by
      rw [← c.le_iff_le]
      simpa using hy
    rw [truncateClockFun_of_le c hyT, c.apply_symm_apply]
  · have hcy : c T ≤ y := (lt_of_not_ge hy).le
    refine ⟨T + (y - c T), ?_⟩
    have hT : T ≤ T + (y - c T) := le_add_of_nonneg_right (zero_le)
    rw [truncateClockFun_of_gt c hT]
    simp only [add_tsub_cancel_left]
    exact add_tsub_cancel_of_le hcy

noncomputable def truncateClock (c : ℝ≥0 ≃o ℝ≥0) (T : ℝ≥0) : ℝ≥0 ≃o ℝ≥0 :=
  (strictMono_truncateClockFun c T).orderIsoOfSurjective _ (surjective_truncateClockFun c T)

@[simp] theorem truncateClock_apply (c : ℝ≥0 ≃o ℝ≥0) (T t : ℝ≥0) :
    truncateClock c T t = truncateClockFun c T t := rfl

example (c : ℝ≥0 ≃o ℝ≥0) {T t : ℝ≥0} (ht : t ≤ T) : truncateClock c T t = c t :=
  truncateClockFun_of_le c ht


theorem dist_truncateClock {c : ℝ≥0 ≃o ℝ≥0} {T : ℝ≥0} {ε : ℝ}
    (h : ∀ t ∈ Iic T, dist t (c t) < ε) (t : ℝ≥0) :
    dist t (truncateClock c T t) < ε := by
  by_cases ht : t ≤ T
  · simpa only [truncateClock_apply, truncateClockFun_of_le c ht] using h t ht
  · have hT : T ≤ t := (lt_of_not_ge ht).le
    have heq : dist t (truncateClock c T t) = dist T (c T) := by
      rw [NNReal.dist_eq, NNReal.dist_eq]
      simp only [truncateClock_apply, truncateClockFun_of_gt c hT, NNReal.coe_add,
        NNReal.coe_sub hT]
      congr 1
      ring
    rw [heq]
    exact h T (by simp)


/-- `J₁` convergence with clocks tending to the identity only locally uniformly. -/
def J1TendstoWithLocalClock {E : Type*} [PseudoMetricSpace E]
    (f : ℕ → ℝ≥0 → E) (g : ℝ≥0 → E) : Prop :=
  ∃ c : ℕ → ℝ≥0 ≃o ℝ≥0,
    (∀ T : ℝ≥0, TendstoUniformlyOn (fun n t => c n t) id atTop (Iic T)) ∧
    ∀ T : ℝ≥0, TendstoUniformlyOn (fun n t => f n (c n t)) g atTop (Iic T)

/-- Local clocks suffice to construct clocks with globally uniform displacement. -/
theorem j1Tendsto_of_withLocalClock {E : Type*} [PseudoMetricSpace E]
    {f : ℕ → ℝ≥0 → E} {g : ℝ≥0 → E} (h : J1TendstoWithLocalClock f g) :
    J1Tendsto f g := by
  classical
  obtain ⟨c, hc, hpath⟩ := h
  let Q : ℕ → ℕ → Prop := fun n k => ∀ j ≤ k, ∀ t ∈ Iic (j : ℝ≥0),
    dist t (c n t) < 1 / (j + 1 : ℝ)
  have hQzero (n : ℕ) : Q n 0 := by
    intro j hj t ht
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    rw [Set.mem_Iic] at ht
    simp only [Nat.cast_zero] at ht
    have ht0 : t = 0 := nonpos_iff_eq_zero.mp ht
    subst t
    rw [show (0 : ℝ≥0) = ⊥ from rfl, (c n).map_bot, dist_self]
    norm_num
  have hpoint (j : ℕ) : ∀ᶠ n in atTop, ∀ t ∈ Iic (j : ℝ≥0),
      dist t (c n t) < 1 / (j + 1 : ℝ) := by
    have hj := hc (j : ℝ≥0)
    rw [Metric.tendstoUniformlyOn_iff] at hj
    exact hj (1 / (j + 1 : ℝ)) (by positivity)
  have hQeventual : ∀ k : ℕ, ∀ᶠ n in atTop, Q n k := by
    intro k
    induction k with
    | zero => exact Eventually.of_forall hQzero
    | succ k ih =>
        filter_upwards [ih, hpoint (k + 1)] with n hn hk j hj
        by_cases hjk : j = k + 1
        · subst j
          exact hk
        · exact hn j (by omega)
  let K : ℕ → ℕ := fun n => Nat.findGreatest (Q n) n
  have hKspec (n : ℕ) : Q n (K n) :=
    Nat.findGreatest_spec (Nat.zero_le n) (hQzero n)
  have hKtop : Tendsto K atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [hQeventual k, eventually_ge_atTop k] with n hn hkn
    exact Nat.le_findGreatest hkn hn
  let d : ℕ → ℝ≥0 ≃o ℝ≥0 := fun n => truncateClock (c n) (K n)
  refine ⟨d, ?_, ?_⟩
  · rw [Metric.tendstoUniformly_iff]
    have hinv : Tendsto (fun n => 1 / (K n + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hKtop
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hinv ε hε] with n hn t
    have herr : dist t (d n t) < 1 / (K n + 1 : ℝ) :=
      dist_truncateClock (hKspec n (K n) le_rfl) t
    have hn' : 1 / (K n + 1 : ℝ) < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < 1 / (K n + 1 : ℝ))] at hn
      exact hn
    exact herr.trans hn' 
  · intro T
    have hKreal : Tendsto (fun n => (K n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hKtop
    apply (hpath T).congr
    filter_upwards [hKreal.eventually_ge_atTop (T : ℝ)] with n hn t ht
    have hTK : T ≤ (K n : ℝ≥0) := by exact_mod_cast hn
    simp only [d, truncateClock_apply, truncateClockFun_of_le _ (ht.trans hTK)]


end K4Clocks

/-- The global-clock and local-clock formulations of half-line `J₁` convergence agree. -/
theorem j1Tendsto_iff_withLocalClock {E : Type*} [PseudoMetricSpace E]
    {f : ℕ → ℝ≥0 → E} {g : ℝ≥0 → E} :
    J1Tendsto f g ↔ K4Clocks.J1TendstoWithLocalClock f g := by
  constructor
  · rintro ⟨c, hc, hpath⟩
    exact ⟨c, fun T => hc.tendstoUniformlyOn, hpath⟩
  · exact K4Clocks.j1Tendsto_of_withLocalClock

end PlanarMapsGrowthFragmentations
