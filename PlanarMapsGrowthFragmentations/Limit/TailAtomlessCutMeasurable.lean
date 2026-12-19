/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.TailAtomlessInputs
public import PlanarMapsGrowthFragmentations.Limit.CellCanonicalCells

/-!
# Measurability of the tail observable on canonical path space
-/

@[expose] public section

open BGW.Skorokhod Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.TailAtomless

open CellCanonical CellLaw.Measurable

private theorem rightContinuous_delayed {b : ℝ≥0∞} {f : ℝ≥0 → ℝ}
    (hf : IsRightContinuous f) :
    IsRightContinuous fun (t : ℝ≥0) => if b ≤ (t : ℝ≥0∞) then f (t - b.toNNReal) else 0 := by
  intro t
  by_cases hbt : b ≤ (t : ℝ≥0∞)
  · have hcont : Continuous fun s : ℝ≥0 => s - b.toNNReal := by fun_prop
    have hg : ContinuousWithinAt f (Ici (t - b.toNNReal)) (t - b.toNNReal) :=
      continuousWithinAt_Ioi_iff_Ici.mp (hf _)
    have hcomp : ContinuousWithinAt (fun s => f (s - b.toNNReal)) (Ioi t) t :=
      hg.comp (f := fun s : ℝ≥0 => s - b.toNNReal) (x := t)
        hcont.continuousWithinAt (fun s (hs : t < s) => tsub_le_tsub_right hs.le _)
    refine hcomp.congr (fun s hs => ?_) (ite_eq_left hbt)
    exact ite_eq_left (hbt.trans (ENNReal.coe_le_coe.mpr hs.le))
  · apply continuousWithinAt_const.congr_of_eventuallyEq
    · have hpre : ∀ᶠ s : ℝ≥0 in 𝓝 t, (s : ℝ≥0∞) < b :=
        ENNReal.continuous_coe.continuousAt.eventually (Iio_mem_nhds (lt_of_not_ge hbt))
      filter_upwards [hpre.filter_mono nhdsWithin_le_nhds] with s hs
      exact ite_eq_right hs.not_ge
    · exact ite_eq_right hbt

/-- Each cell size in absolute time is right-continuous. -/
theorem rightContinuous_cellAt {γ : ℝ} {c : ℝ≥0} {y : Ulam → ℝ≥0 → ℝ}
    (u : Ulam) (hu : IsCadlag (cell γ c y u)) : IsRightContinuous (cellAt γ c y u) :=
  rightContinuous_delayed hu.isRightContinuous

private theorem le_iSup_nnrat {f : ℝ≥0 → ℝ≥0∞} (hf : IsRightContinuous f) (t : ℝ≥0) :
    f t ≤ ⨆ q : ℚ≥0, f (q : ℝ≥0) := by
  refine le_of_not_gt fun ht => ?_
  let B : ℝ≥0∞ := ⨆ q : ℚ≥0, f (q : ℝ≥0)
  change B < f t at ht
  obtain ⟨U, hU, htU, hsub⟩ := mem_nhdsWithin.mp (hf t (Ioi_mem_nhds ht))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU t htU
  obtain ⟨q, htq, hqε⟩ := exists_rat_btwn (show (t : ℝ) < t + ε / 2 by linarith)
  have hq0 : 0 ≤ q := by exact_mod_cast (t.2.trans htq.le)
  let q' : ℚ≥0 := ⟨q, hq0⟩
  have hqt : t < (q' : ℝ≥0) := by exact_mod_cast htq
  have hballq : (q' : ℝ≥0) ∈ Metric.ball t ε := by
    rw [Metric.mem_ball]
    change |(q : ℝ) - (t : ℝ)| < ε
    rw [abs_of_pos (sub_pos.mpr htq)]
    linarith
  exact (hsub ⟨hball hballq, hqt⟩).not_ge (le_iSup (fun q : ℚ≥0 => f (q : ℝ≥0)) q')

/-- The nonnegative series permits reducing the time supremum to rational times by
taking finite sums first. -/
theorem tailSup_eq_iSup_nnrat {Ω : Type*} {γ : ℝ} {c : ℝ≥0}
    {ξ : Ω → Ulam → ℝ≥0 → ℝ} {k : ℕ} {ω : Ω}
    (hω : ∀ u, IsCadlag (cell γ c (ξ ω) u)) :
    tailSup γ c ξ k ω = ⨆ q : ℚ≥0, ∑' u : ↥(ulamBlock k)ᶜ,
      ENNReal.ofReal (cellAt γ c (ξ ω) u (q : ℝ≥0) ^ 3) := by
  let I := ↥(ulamBlock k)ᶜ
  let F (t : ℝ≥0) (u : I) := ENNReal.ofReal (cellAt γ c (ξ ω) u t ^ 3)
  change (⨆ t, ∑' u, F t u) = ⨆ q : ℚ≥0, ∑' u, F (q : ℝ≥0) u
  refine le_antisymm ?_ (iSup_le fun q => le_iSup (fun t => ∑' u, F t u) (q : ℝ≥0))
  apply iSup_le
  intro t
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro S
  have hS : IsRightContinuous fun s => ∑ u ∈ S, F s u := by
    intro s
    have hF (u : I) : ContinuousWithinAt (fun t => F t u) (Ioi s) s :=
      ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt
        ((rightContinuous_cellAt u.1 (hω u) s).pow 3)
    classical
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using continuousWithinAt_const
    | insert u S hu ih =>
      simp only [Finset.sum_insert hu]
      exact (hF u).add ih
  exact (le_iSup_nnrat hS t).trans
    (iSup_mono fun _ => ENNReal.sum_le_tsum _)

/-- The tail supremum is a measurable functional of the regular canonical drivers. -/
theorem measurable_canonicalTail {γ : ℝ} {ν : Measure DLoc} (R : RegularPath γ ν)
    {c : ℝ≥0} (hc : 0 < c) (k : ℕ) :
    Measurable (tailSup γ c (drivers R) k) := by
  have he (z : PathFamily) := tailSup_eq_iSup_nnrat (ξ := drivers R) (k := k)
    (fun u => (cell_regular R hc z u).2.1)
  simp_rw [funext he]
  apply Measurable.iSup
  intro q
  apply Measurable.tsum
  intro u
  apply Measurable.ennreal_ofReal
  apply Measurable.pow_const
  exact (measurable_cellAt (fun z => (regular_drivers R z).cadlag)
    (measurable_drivers R) hc (regular_drivers R) u.1).comp
    (measurable_id.prodMk measurable_const)

end PlanarMapsGrowthFragmentations.TailAtomless
