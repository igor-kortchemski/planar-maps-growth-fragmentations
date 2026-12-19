/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.ClockBasic
public import PlanarMapsGrowthFragmentations.Defs.CellSystem

/-!
# Putting a path on the clock that starts at birth
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal ENNReal

namespace PlanarMapsGrowthFragmentations.Corollary19Node

/-- Run the age path from time `b`, with value zero before that time. -/
noncomputable def fromBirth (b : ℝ≥0) (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  if b ≤ t then f (t - b) else 0

private theorem leftLim_zero_before_birth {b t : ℝ≥0} {f : ℝ≥0 → ℝ} (h : t ≤ b)
    (ht : t ≠ 0) : Function.leftLim (fromBirth b f) t = 0 := by
  have he : fromBirth b f =ᶠ[𝓝[<] t] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact ite_eq_right ((show s < t from hs).trans_le h).not_ge
  let : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_of_ne_zero ht⟩
  exact leftLim_eq_of_tendsto (tendsto_const_nhds.congr' he.symm)


/-- At a positive birth time, the path jumps from zero to the age-zero size. -/
theorem drop_fromBirth_at {b : ℝ≥0} (hb : 0 < b) (f : ℝ≥0 → ℝ) :
    drop (fromBirth b f) b = -f 0 := by
  rw [drop, leftLim_zero_before_birth le_rfl hb.ne', fromBirth, ite_eq_left le_rfl,
    tsub_self, zero_sub]

private theorem continuous_age (b : ℝ≥0) : Continuous (fun t : ℝ≥0 => t - b) := by
  change Continuous (fun t : ℝ≥0 => Real.toNNReal ((t : ℝ) - b))
  exact continuous_real_toNNReal.comp (continuous_subtype_val.sub continuous_const)

private theorem tendsto_age_nhdsLT {b t : ℝ≥0} (ht : b < t) :
    Tendsto (fun s : ℝ≥0 => s - b) (𝓝[<] t) (𝓝[<] (t - b)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact (continuous_age b).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)]
      with s hs hs'
    change s - b < t - b
    exact tsub_lt_tsub_right_of_le hs'.le hs

/-- At later times, the jump of the absolute path is the jump at the corresponding age. -/
theorem drop_fromBirth_of_lt {b t : ℝ≥0} {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (ht : b < t) :
    drop (fromBirth b f) t = drop f (t - b) := by
  have hh := tendsto_age_nhdsLT ht
  have he : fromBirth b f =ᶠ[𝓝[<] t] fun s => f (s - b) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)] with s hs
    exact ite_eq_left hs.le
  let : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨b, ht⟩
  have hl := leftLim_eq_of_tendsto
    (((hf.tendsto_nhdsLT_leftLim (t - b)).comp hh).congr' he.symm)
  rw [drop, hl, fromBirth, ite_eq_left ht.le, drop]

/-- The extension by zero is càdlàg, including at the birth point. -/
theorem isCadlag_fromBirth (b : ℝ≥0) {f : ℝ≥0 → ℝ} (hf : IsCadlag f) :
    IsCadlag (fromBirth b f) := by
  constructor
  · intro t
    by_cases ht : b ≤ t
    · have hmap : MapsTo (fun s : ℝ≥0 => s - b) (Ioi t) (Ioi (t - b)) :=
        fun _ hs => tsub_lt_tsub_right_of_le ht hs
      have hh := (hf.isRightContinuous (t - b)).comp (f := fun s : ℝ≥0 => s - b)
        (continuous_age b).continuousWithinAt hmap
      apply hh.congr
      · intro s hs
        exact ite_eq_left (ht.trans hs.le)
      · exact ite_eq_left ht
    · have he : fromBirth b f =ᶠ[𝓝[>] t] fun _ => 0 := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_of_not_ge ht))] with s hs
        exact ite_eq_right hs.not_ge
      exact continuousWithinAt_const.congr_of_eventuallyEq he (ite_eq_right ht)
  · intro t
    by_cases ht : b < t
    · have hh := tendsto_age_nhdsLT ht
      have he : fromBirth b f =ᶠ[𝓝[<] t] fun s => f (s - b) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)] with s hs
        exact ite_eq_left hs.le
      exact ⟨_, ((hf.tendsto_nhdsLT_leftLim _).comp hh).congr' he.symm⟩
    · have he : fromBirth b f =ᶠ[𝓝[<] t] fun _ => 0 := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact ite_eq_right ((show s < t from hs).trans_le (le_of_not_gt ht)).not_ge
      exact ⟨0, tendsto_const_nhds.congr' he.symm⟩

private noncomputable def birthClockFun (b d : ℝ≥0) (c : ℝ≥0 ≃o ℝ≥0) (t : ℝ≥0) : ℝ≥0 :=
  if t < b then d / b * t else d + c (t - b)

private theorem birthClockFun_below {b d : ℝ≥0} (hd : 0 < d)
    (c : ℝ≥0 ≃o ℝ≥0) {t : ℝ≥0} (ht : t < b) : birthClockFun b d c t < d := by
  rw [birthClockFun, ite_eq_left ht]
  have hb : 0 < b := zero_le.trans_lt ht
  simpa only [div_mul_cancel₀ _ hb.ne'] using mul_lt_mul_of_pos_left ht (div_pos hd hb)

private theorem strictMono_birthClockFun {b d : ℝ≥0} (hd : 0 < d)
    (c : ℝ≥0 ≃o ℝ≥0) : StrictMono (birthClockFun b d c) := by
  intro t s hts
  by_cases hs : s < b
  · simp only [birthClockFun, ite_eq_left hs, ite_eq_left (hts.trans hs)]
    exact mul_lt_mul_of_pos_left hts (div_pos hd (zero_le.trans_lt hs))
  · rw [show birthClockFun b d c s = d + c (s - b) by simp [birthClockFun, hs]]
    by_cases ht : t < b
    · exact (birthClockFun_below hd c ht).trans_le (le_add_of_nonneg_right zero_le)
    · rw [birthClockFun, ite_eq_right ht]
      exact add_lt_add_right (c.strictMono (tsub_lt_tsub_right_of_le (le_of_not_gt ht) hts)) d

private theorem surjective_birthClockFun {b d : ℝ≥0} (hb : 0 < b) (hd : 0 < d)
    (c : ℝ≥0 ≃o ℝ≥0) : Function.Surjective (birthClockFun b d c) := by
  intro t
  by_cases ht : t < d
  · refine ⟨b / d * t, ?_⟩
    have hlt : b / d * t < b := by
      simpa only [div_mul_cancel₀ _ hd.ne'] using mul_lt_mul_of_pos_left ht (div_pos hb hd)
    rw [birthClockFun, ite_eq_left hlt]
    field_simp
  · refine ⟨b + c.symm (t - d), ?_⟩
    rw [birthClockFun, ite_eq_right (not_lt_of_ge (le_add_of_nonneg_right zero_le)),
      add_tsub_cancel_left, c.apply_symm_apply, add_tsub_cancel_of_le (le_of_not_gt ht)]

private noncomputable def birthClock {b d : ℝ≥0} (hb : 0 < b) (hd : 0 < d)
    (c : ℝ≥0 ≃o ℝ≥0) : ℝ≥0 ≃o ℝ≥0 :=
  (strictMono_birthClockFun hd c).orderIsoOfSurjective _ (surjective_birthClockFun hb hd c)

/-- A positive birth time can move continuously in `J₁`. The time change sends the birth point
exactly to the discrete birth point. -/
theorem j1Tendsto_fromBirth {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ}
    (h : J1Tendsto f g) {d : ℕ → ℝ≥0} {b : ℝ≥0} (hb : 0 < b)
    (hd : Tendsto d atTop (𝓝 b)) :
    ∃ c : ℕ → ℝ≥0 ≃o ℝ≥0, TendstoUniformly (fun n t => c n t) id atTop ∧
      (∀ R : ℝ≥0, TendstoUniformlyOn (fun n t => fromBirth (d n) (f n) (c n t))
        (fromBirth b g) atTop (Iic R)) ∧ ∀ᶠ n in atTop, c n b = d n := by
  obtain ⟨a, ha, hp⟩ := h
  let c (n : ℕ) := if hn : 0 < d n then birthClock hb hn (a n) else a n
  have hdpos : ∀ᶠ n in atTop, 0 < d n := hd.eventually (Ioi_mem_nhds hb)
  have hc (n : ℕ) (hn : 0 < d n) (t : ℝ≥0) : c n t = birthClockFun b (d n) (a n) t := by
    simp only [c, dite_eq_left hn]
    rfl
  refine ⟨c, ?_, ?_, ?_⟩
  · rw [Metric.tendstoUniformly_iff] at ha ⊢
    rw [Metric.tendsto_nhds] at hd
    intro ε hε
    filter_upwards [hdpos, hd (ε / 2) (half_pos hε), ha (ε / 2) (half_pos hε)] with
      n hn hdn han t
    rw [hc n hn, birthClockFun]
    split
    · rename_i ht
      rw [NNReal.dist_eq]
      have hbt : (t : ℝ) ≤ b := by exact_mod_cast ht.le
      have hmul : (t : ℝ) / b ≤ 1 := (div_le_one hb).2 hbt
      have he : (t : ℝ) - (d n : ℝ) / b * t = ((b : ℝ) - d n) * (t / b) := by
        field_simp
      simp only [id_eq, NNReal.coe_mul, NNReal.coe_div]
      rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (t : ℝ) / b)]
      have hbound := mul_le_mul_of_nonneg_left hmul (abs_nonneg ((b : ℝ) - d n))
      rw [mul_one] at hbound
      rw [abs_sub_comm (b : ℝ)] at hbound ⊢
      exact hbound.trans_lt ((by simpa only [NNReal.dist_eq] using hdn :
        |(d n : ℝ) - b| < ε / 2).trans (half_lt_self hε))
    · rename_i ht
      have hbt := le_of_not_gt ht
      have ht' : b + (t - b) = t := add_tsub_cancel_of_le hbt
      conv_lhs => arg 1; rw [id_eq, ← ht']
      simp only [NNReal.dist_eq, NNReal.coe_add, id_eq] at hdn han ⊢
      have h₁ := han (t - b)
      have he : (b : ℝ) + (↑(t - b) : ℝ) - (↑(d n) + (↑(a n (t - b)) : ℝ)) =
          ((b : ℝ) - d n) + ((↑(t - b) : ℝ) - a n (t - b)) := by ring
      rw [he]
      exact (abs_add_le ..).trans_lt (by rw [abs_sub_comm (b : ℝ)]; linarith)
  · intro R
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hdpos, Metric.tendstoUniformlyOn_iff.mp (hp R) ε hε] with n hn hnear t ht
    rw [hc n hn]
    by_cases hbt : t < b
    · simp [fromBirth, hbt.not_ge, (birthClockFun_below hn (a n) hbt).not_ge, hε]
    · have hbt' := le_of_not_gt hbt
      rw [birthClockFun, ite_eq_right hbt, fromBirth, fromBirth,
        ite_eq_left hbt', ite_eq_left (le_add_of_nonneg_right zero_le), add_tsub_cancel_left]
      exact hnear (t - b) ((tsub_le_self : t - b ≤ t).trans ht)
  · filter_upwards [hdpos] with n hn
    rw [hc n hn, birthClockFun, ite_eq_right (lt_irrefl _), tsub_self]
    have hzero : a n 0 = 0 := (a n).map_bot
    rw [hzero, add_zero]

end PlanarMapsGrowthFragmentations.Corollary19Node
