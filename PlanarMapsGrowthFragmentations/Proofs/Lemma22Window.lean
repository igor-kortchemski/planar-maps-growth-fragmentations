/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.LawMapping

/-!
# Continuous bounded time windows for path suprema
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal

namespace PlanarMapsGrowthFragmentations.Lemma22Proof

/-- A nonnegative functional that equals the ordinary clipped supremum when the input vanishes
after time `H`. Its time penalty vanishes up to `H` and makes the window continuous in J₁. -/
noncomputable def window (H : ℝ) (f : ℝ≥0 → ℝ) : ℝ :=
  ⨆ t, max (f t - max ((t : ℝ) - H) 0) 0

private theorem window_bdd {H M : ℝ} {f : ℝ≥0 → ℝ} (hM : 0 ≤ M) (hf : ∀ t, f t ≤ M) :
    BddAbove (range fun t : ℝ≥0 => max (f t - max ((t : ℝ) - H) 0) 0) :=
  ⟨M, by
    rintro _ ⟨t, rfl⟩
    exact max_le ((sub_le_self _ (le_max_right _ _)).trans (hf t)) hM⟩

/-- The window dominates all nonnegative input values up to its cutoff. -/
theorem le_window_of_le {H M : ℝ} {f : ℝ≥0 → ℝ} (hM : 0 ≤ M) (hf : ∀ t, f t ≤ M)
    {t : ℝ≥0} (ht : (t : ℝ) ≤ H) : f t ≤ window H f := by
  refine le_ciSup_of_le (window_bdd hM hf) t ?_
  simpa only [max_eq_right (sub_nonpos.2 ht), sub_zero] using le_max_left (f t) 0

/-- The window is bounded by every nonnegative bound on the input. -/
theorem window_le {H M : ℝ} {f : ℝ≥0 → ℝ} (hM : 0 ≤ M) (hf : ∀ t, f t ≤ M) :
    window H f ≤ M :=
  ciSup_le fun t => max_le ((sub_le_self _ (le_max_right _ _)).trans (hf t)) hM

/-- The window is nonnegative. -/
theorem window_nonneg {H M : ℝ} {f : ℝ≥0 → ℝ} (hM : 0 ≤ M) (hf : ∀ t, f t ≤ M) :
    0 ≤ window H f :=
  le_ciSup_of_le (window_bdd hM hf) 0 (le_max_right _ _)

private theorem abs_window_sub_le {H M ε : ℝ} {f g : ℝ≥0 → ℝ}
    (hM : 0 ≤ M) (hf : ∀ t, f t ≤ M) (hg : ∀ t, g t ≤ M) (c : ℝ≥0 ≃o ℝ≥0)
    (h : ∀ t, |max (f (c t) - max ((c t : ℝ) - H) 0) 0 -
      max (g t - max ((t : ℝ) - H) 0) 0| ≤ ε) :
    |window H f - window H g| ≤ ε := by
  apply abs_le.2
  constructor
  · have hle : window H g ≤ window H f + ε := by
      apply ciSup_le
      intro t
      have hh := (abs_le.1 (h t)).1
      have hf' := le_ciSup (window_bdd (H := H) hM hf) (c t)
      change _ ≤ window H f at hf'
      linarith
    linarith
  · have hle : window H f ≤ window H g + ε := by
      apply ciSup_le
      intro t
      have hh := (abs_le.1 (h (c.symm t))).2
      rw [c.apply_symm_apply] at hh
      have hg' := le_ciSup (window_bdd (H := H) hM hg) (c.symm t)
      change _ ≤ window H g at hg'
      linarith
    linarith

/-- Taking the bounded window supremum after a continuous bounded function of the path values
is continuous for the local J₁ topology. -/
theorem continuous_window_comp {E : Type*} [MetricSpace E] [CompleteSpace E]
    {g : E → ℝ} (hg : Continuous g) {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ x, g x ≤ M)
    (H : ℝ≥0) : Continuous fun f : CadlagPath E => window H (fun t => g (f t)) := by
  apply SeqContinuous.continuous
  intro f z hz
  obtain ⟨c, hc, h⟩ := (CadlagPath.tendsto_nhds_iff_j1Tendsto.1 hz).comp_continuous z.isCadlag hg
  let T : ℝ≥0 := H + M.toNNReal + 1
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.1 hc (min (ε / 4) 1) (by positivity),
    Metric.tendstoUniformlyOn_iff.1 (h T) (ε / 4) (by positivity)] with n hn hn'
  rw [Real.dist_eq]
  refine (abs_window_sub_le hM (fun t => hbound (f n t)) (fun t => hbound (z t)) (c n)
    (ε := ε / 2) fun t => ?_).trans_lt (half_lt_self hε)
  have ht' : |((c n t : ℝ≥0) : ℝ) - (t : ℝ)| < min (ε / 4) 1 := by
    simpa [NNReal.dist_eq, abs_sub_comm] using hn t
  by_cases ht : t ≤ T
  · have hg' : |g (f n (c n t)) - g (z t)| < ε / 4 := by
      simpa [Real.dist_eq, abs_sub_comm] using hn' t ht
    have hc' : |max ((c n t : ℝ≥0) - (H : ℝ)) 0 - max ((t : ℝ) - H) 0| ≤
        |((c n t : ℝ≥0) : ℝ) - t| := by
      refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
      congr 1
      ring
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    have htriangle := abs_sub (g (f n (c n t)) - g (z t))
      (max ((c n t : ℝ≥0) - (H : ℝ)) 0 - max ((t : ℝ) - H) 0)
    rw [show g (f n (c n t)) - max ((c n t : ℝ≥0) - (H : ℝ)) 0 -
        (g (z t) - max ((t : ℝ) - H) 0) =
        (g (f n (c n t)) - g (z t)) -
          (max ((c n t : ℝ≥0) - (H : ℝ)) 0 - max ((t : ℝ) - H) 0) by ring]
    linarith [ht'.trans_le (min_le_left (ε / 4) 1)]
  · have htT : (H : ℝ) + M + 1 < t := by
      simpa [T, Real.coe_toNNReal _ hM] using (show (T : ℝ) < t by exact_mod_cast lt_of_not_ge ht)
    have htc : (H : ℝ) + M ≤ c n t := by
      linarith [(abs_lt.1 (ht'.trans_le (min_le_right (ε / 4) 1))).1]
    have hleft : g (f n (c n t)) - max ((c n t : ℝ≥0) - (H : ℝ)) 0 ≤ 0 := by
      linarith [hbound (f n (c n t)), le_max_left ((c n t : ℝ≥0) - (H : ℝ)) 0]
    have hright : g (z t) - max ((t : ℝ) - H) 0 ≤ 0 := by
      linarith [hbound (z t), le_max_left ((t : ℝ) - H) 0]
    simp [max_eq_right hleft, max_eq_right hright, le_of_lt (half_pos hε)]

end PlanarMapsGrowthFragmentations.Lemma22Proof
