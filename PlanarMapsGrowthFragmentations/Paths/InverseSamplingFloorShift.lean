/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.ClockTranslation
public import PlanarMapsGrowthFragmentations.Paths.ClockFloor

/-!
# Shifts in floor-sampled paths

A bounded shift of the discrete index is a vanishing time translation, so it leaves the `J₁` limit
unchanged.
-/

@[expose] public section


open Filter Set Topology
open scoped NNReal

namespace PlanarMapsGrowthFragmentations.K4InverseSampling

lemma tendsto_nat_div_of_bounded (a : ℕ → ℝ≥0) (ha : Tendsto a atTop atTop)
    {k : ℕ → ℕ} (hk : BddAbove (Set.range k)) :
    Tendsto (fun n => (k n : ℝ≥0) / a n) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hk
  have haR : Tendsto (fun n => (a n : ℝ)) atTop atTop := by exact_mod_cast ha
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [haR.eventually_gt_atTop ((C + 1 : ℝ) / ε)] with n hn
  have hapos : 0 < (a n : ℝ) := (div_pos (by positivity) hε).trans hn
  have hkC : (k n : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC ⟨n, rfl⟩
  have hbase : (k n : ℝ) ≤ C + 1 := hkC.trans (by norm_num)
  have hlarge : (C + 1 : ℝ) < ε * (a n : ℝ) := by
    simpa only [mul_comm] using (div_lt_iff₀ hε).mp hn
  have hdiv : (k n : ℝ) / (a n : ℝ) < ε := by
    apply (div_lt_iff₀ hapos).mpr
    exact hbase.trans_lt hlarge
  simp only [NNReal.dist_eq, NNReal.coe_div, NNReal.coe_natCast]
  have hz : 0 ≤ (k n : ℝ) / (a n : ℝ) :=
    div_nonneg (Nat.cast_nonneg (k n)) (by positivity)
  norm_num at hz ⊢
  rw [abs_of_nonneg hz]
  exact hdiv


/-- A bounded number of steps in a floor-sampled process has no effect on the J1 limit. -/
theorem j1Tendsto_natFloor_add {E : Type*} [PseudoMetricSpace E]
    {f : ℕ → ℕ → E} {g : ℝ≥0 → E} {a : ℕ → ℝ} {k : ℕ → ℕ}
    (h : J1Tendsto (fun n t => f n ⌊a n * (t : ℝ)⌋₊) g) (hg : IsCadlag g)
    (ha : Tendsto a atTop atTop) (hk : BddAbove (Set.range k)) :
    J1Tendsto (fun n t => f n (⌊a n * (t : ℝ)⌋₊ + k n)) g := by
  let δ : ℕ → ℝ≥0 := fun n => ((k n : ℝ≥0) / Real.toNNReal (|a n|))
  have habs : Tendsto (fun n => |a n|) atTop atTop := tendsto_abs_atTop_atTop.comp ha
  have habsNN : Tendsto (fun n => Real.toNNReal (|a n|)) atTop atTop := by
    exact Real.tendsto_toNNReal_atTop.comp habs
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_nat_div_of_bounded _ habsNN hk
  obtain ⟨c, hc, hp⟩ := PlanarMapsGrowthFragmentations.K4Clocks.J1Tendsto.translate_right h hg
    (fun n => zero_le) hδ
  refine ⟨c, hc, ?_⟩
  intro T
  apply (hp T).congr
  filter_upwards [ha.eventually_gt_atTop 0] with n ha' t ht
  have hd : ((δ n : ℝ≥0) : ℝ) = (k n : ℝ) / |a n| := by
    dsimp only [δ]
    norm_num [NNReal.coe_div, Real.coe_toNNReal _ (by positivity)]
  have hmul : a n * ((δ n : ℝ≥0) : ℝ) = (k n : ℝ) := by
    rw [hd, abs_of_pos ha']
    field_simp
  change f n ⌊a n * ((c n t : ℝ) + ((δ n : ℝ≥0) : ℝ))⌋₊ =
    f n (⌊a n * (c n t : ℝ)⌋₊ + k n)
  calc
    f n ⌊a n * ((c n t : ℝ) + ((δ n : ℝ≥0) : ℝ))⌋₊ =
        f n ⌊a n * (c n t : ℝ) + a n * ((δ n : ℝ≥0) : ℝ)⌋₊ := by
      apply congrArg (f n)
      ring
    _ = f n ⌊a n * (c n t : ℝ) + (k n : ℝ)⌋₊ := by rw [hmul]
    _ = f n (⌊a n * (c n t : ℝ)⌋₊ + k n) := by
      exact congrArg (f n) (Nat.floor_add_natCast (mul_nonneg ha'.le (c n t).2) (k n))

end PlanarMapsGrowthFragmentations.K4InverseSampling
