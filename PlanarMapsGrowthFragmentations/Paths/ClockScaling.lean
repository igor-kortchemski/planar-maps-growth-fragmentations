/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.ClockLocal

/-!
# Positive time scaling of `J₁` convergence

A positive deterministic time scaling is absorbed into the clocks. Although the resulting clocks
can have unbounded global displacement, their local displacement tends to zero, so `ClockLocal`
converts them to clocks valid for `J1Tendsto`.
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal

namespace PlanarMapsGrowthFragmentations

namespace K4Clocks


noncomputable def scaleReclock (c : ℕ → ℝ≥0 ≃o ℝ≥0) (a : ℕ → ℝ≥0)
    (A : ℝ≥0) (hA : 0 < A) (n : ℕ) : ℝ≥0 ≃o ℝ≥0 :=
  if ha : 0 < a n then
    ((OrderIso.mulLeft₀ A hA).trans (c n)).trans (OrderIso.mulLeft₀ (a n) ha).symm
  else OrderIso.refl _

theorem scaleReclock_apply {c : ℕ → ℝ≥0 ≃o ℝ≥0} {a : ℕ → ℝ≥0}
    {A : ℝ≥0} {hA : 0 < A} {n : ℕ} (ha : 0 < a n) (t : ℝ≥0) :
    a n * scaleReclock c a A hA n t = c n (A * t) := by
  rw [scaleReclock, dite_eq_left ha]
  change a n * ((a n)⁻¹ * c n (A * t)) = c n (A * t)
  rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

/-- The path identity for scaling clocks. -/
theorem tendstoUniformlyOn_scaleReclock_path {E : Type*} [PseudoMetricSpace E]
    {f : ℕ → ℝ≥0 → E} {g : ℝ≥0 → E}
    {c : ℕ → ℝ≥0 ≃o ℝ≥0}
    (hpath : ∀ T : ℝ≥0, TendstoUniformlyOn (fun n t => f n (c n t)) g atTop (Iic T))
    {a : ℕ → ℝ≥0} {A : ℝ≥0} (hA : 0 < A) (ha : Tendsto a atTop (𝓝 A)) (T : ℝ≥0) :
    TendstoUniformlyOn (fun n t => f n (a n * scaleReclock c a A hA n t))
      (fun t => g (A * t)) atTop (Iic T) := by
  have hpos : ∀ᶠ n in atTop, 0 < a n :=
    ha.eventually (Ioi_mem_nhds hA)
  have hp := hpath (A * T)
  rw [Metric.tendstoUniformlyOn_iff] at hp ⊢
  intro ε hε
  filter_upwards [hpos, hp ε hε] with n han hnp t ht
  have hAt : A * t ∈ Iic (A * T) :=
    Set.mem_Iic.mpr (mul_le_mul_of_nonneg_left (Set.mem_Iic.mp ht) A.2)
  simpa only [scaleReclock_apply han] using hnp (A * t) hAt


theorem scaleReclock_value {c : ℕ → ℝ≥0 ≃o ℝ≥0} {a : ℕ → ℝ≥0}
    {A : ℝ≥0} {hA : 0 < A} {n : ℕ} (ha : 0 < a n) (t : ℝ≥0) :
    scaleReclock c a A hA n t = (a n)⁻¹ * c n (A * t) := by
  rw [scaleReclock, dite_eq_left ha]
  rfl

/-- Scaling clocks converge locally uniformly to the identity. -/
theorem tendstoUniformlyOn_scaleReclock {c : ℕ → ℝ≥0 ≃o ℝ≥0}
    (hc : ∀ T : ℝ≥0, TendstoUniformlyOn (fun n t => c n t) id atTop (Iic T))
    {a : ℕ → ℝ≥0} {A : ℝ≥0} (hA : 0 < A) (ha : Tendsto a atTop (𝓝 A)) (T : ℝ≥0) :
    TendstoUniformlyOn (fun n t => scaleReclock c a A hA n t) id atTop (Iic T) := by
  have hpos : ∀ᶠ n in atTop, 0 < a n := ha.eventually (Ioi_mem_nhds hA)
  have hhalf : ∀ᶠ n in atTop, A / 2 < a n :=
    ha.eventually_const_lt (half_lt_self hA)
  have hc' := hc (A * T)
  rw [Metric.tendstoUniformlyOn_iff] at hc'
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let ε₁ : ℝ := (A : ℝ) * ε / 4
  let ε₂ : ℝ := (A : ℝ) * ε / (4 * ((T : ℝ) + 1))
  have hε₁ : 0 < ε₁ := by dsimp [ε₁]; positivity
  have hε₂ : 0 < ε₂ := by dsimp [ε₂]; positivity
  filter_upwards [hpos, hhalf, hc' ε₁ hε₁, Metric.tendsto_nhds.mp ha ε₂ hε₂] with
    n han hhan hn hna t ht
  have hAt : A * t ∈ Iic (A * T) :=
    Set.mem_Iic.mpr (mul_le_mul_of_nonneg_left (Set.mem_Iic.mp ht) A.2)
  have h1 : |(c n (A * t) : ℝ) - (A : ℝ) * (t : ℝ)| < ε₁ := by
    have hdist := hn (A * t) hAt
    simp only [id_eq] at hdist
    rw [show dist (A * t) (c n (A * t)) = dist (c n (A * t)) (A * t) from dist_comm _ _,
      NNReal.dist_eq] at hdist
    simpa only [NNReal.coe_mul] using hdist
  have h2 : |(A : ℝ) - (a n : ℝ)| < ε₂ := by
    simpa only [NNReal.dist_eq, abs_sub_comm] using hna
  have hhalfR : (A : ℝ) / 2 ≤ (a n : ℝ) := by exact_mod_cast hhan.le
  have hanR : 0 < (a n : ℝ) := by exact_mod_cast han
  have hAR : 0 < (A : ℝ) := by exact_mod_cast hA
  have htR : (t : ℝ) ≤ (T : ℝ) + 1 := by
    exact_mod_cast (Set.mem_Iic.mp ht).trans (le_add_of_nonneg_right zero_le_one)
  rw [scaleReclock_value han, NNReal.dist_eq, abs_sub_comm]
  push_cast
  simp only [id_eq]
  have herr : (a n : ℝ)⁻¹ * (c n (A * t) : ℝ) - (t : ℝ) =
      ((c n (A * t) : ℝ) - (A : ℝ) * (t : ℝ)) / (a n : ℝ) +
        ((A : ℝ) - (a n : ℝ)) * (t : ℝ) / (a n : ℝ) := by
    field_simp [hanR.ne']
    ring
  rw [herr]
  have hfirst : |(c n (A * t) : ℝ) - (A : ℝ) * (t : ℝ)| / (a n : ℝ) < ε / 2 := by
    calc
      _ ≤ |(c n (A * t) : ℝ) - (A : ℝ) * (t : ℝ)| / ((A : ℝ) / 2) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hhalfR
      _ < ε₁ / ((A : ℝ) / 2) := (div_lt_div_iff_of_pos_right (by positivity)).mpr h1
      _ = ε / 2 := by dsimp [ε₁]; field_simp; ring
  have hsecond : |(A : ℝ) - (a n : ℝ)| * (t : ℝ) / (a n : ℝ) < ε / 2 := by
    calc
      _ ≤ |(A : ℝ) - (a n : ℝ)| * ((T : ℝ) + 1) / ((A : ℝ) / 2) := by
        apply div_le_div₀ (mul_nonneg (abs_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left htR (abs_nonneg _)) (by positivity) hhalfR
      _ < ε₂ * ((T : ℝ) + 1) / ((A : ℝ) / 2) :=
        (div_lt_div_iff_of_pos_right (by positivity)).mpr
          (mul_lt_mul_of_pos_right h2 (by positivity))
      _ = ε / 2 := by dsimp [ε₂]; field_simp; ring
  calc
    _ ≤ |((c n (A * t) : ℝ) - (A : ℝ) * (t : ℝ)) / (a n : ℝ)| +
        |((A : ℝ) - (a n : ℝ)) * (t : ℝ) / (a n : ℝ)| := abs_add_le _ _
    _ = |(c n (A * t) : ℝ) - (A : ℝ) * (t : ℝ)| / (a n : ℝ) +
        |(A : ℝ) - (a n : ℝ)| * (t : ℝ) / (a n : ℝ) := by
      rw [abs_div, abs_div, abs_of_pos hanR, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (t:ℝ))]
    _ < ε / 2 + ε / 2 := add_lt_add hfirst hsecond
    _ = ε := add_halves ε


end K4Clocks

/-- Positive deterministic time scaling preserves `J₁` convergence. -/
theorem J1Tendsto.timeScale {E : Type*} [PseudoMetricSpace E]
    {f : ℕ → ℝ≥0 → E} {g : ℝ≥0 → E} (h : J1Tendsto f g)
    {a : ℕ → ℝ≥0} {A : ℝ≥0} (hA : 0 < A) (ha : Tendsto a atTop (𝓝 A)) :
    J1Tendsto (fun n t => f n (a n * t)) (fun t => g (A * t)) := by
  obtain ⟨c, hc, hpath⟩ := j1Tendsto_iff_withLocalClock.mp h
  apply j1Tendsto_iff_withLocalClock.mpr
  let d := K4Clocks.scaleReclock c a A hA
  exact ⟨d, K4Clocks.tendstoUniformlyOn_scaleReclock hc hA ha,
    K4Clocks.tendstoUniformlyOn_scaleReclock_path hpath hA ha⟩

end PlanarMapsGrowthFragmentations
