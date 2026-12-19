/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma21Exits
public import PlanarMapsGrowthFragmentations.Proofs.Lemma22Window
public import PlanarMapsGrowthFragmentations.Limit.GenerationsSummability

/-!
# Finite projections of the cubic mass
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Classical

namespace PlanarMapsGrowthFragmentations.Lemma22Proof

open Lemma21Proof

/-- The cubic mass profile outside a block. -/
noncomputable def mass (k : ℕ) (x : Ulam → ℝ) : ℝ≥0∞ :=
  ∑' u : ↥(ulamBlock k)ᶜ, ENNReal.ofReal (x u ^ 3)

/-- The finite cubic mass profile outside `k` and inside `n`. -/
noncomputable def projectedMass (k n : ℕ) (x : block n → ℝ) : ℝ := by
  classical
  exact ∑ u : block n, if u.1 ∉ ulamBlock k then (max (x u) 0) ^ 3 else 0

/-- Finite cubic summation is continuous in the vector of sizes. -/
theorem continuous_projectedMass (k n : ℕ) : Continuous (projectedMass k n) := by
  classical
  unfold projectedMass
  apply continuous_finsetSum _ fun u _ => ?_
  split
  · exact ((continuous_apply u).max continuous_const).pow 3
  · exact continuous_const

theorem projectedMass_nonneg (k n : ℕ) (x : block n → ℝ) : 0 ≤ projectedMass k n x := by
  classical
  apply Finset.sum_nonneg
  intro u _
  split <;> positivity

private theorem projectedMass_split (k n : ℕ) (x : Ulam → ℝ) :
    mass k x = ENNReal.ofReal (projectedMass k n (fun u => x u)) +
      ∑' u : ↥(ulamBlock n)ᶜ, if u.1 ∉ ulamBlock k then ENNReal.ofReal (x u ^ 3) else 0 := by
  classical
  let f (u : Ulam) := if u ∉ ulamBlock k then ENNReal.ofReal (x u ^ 3) else 0
  have he : mass k x = ∑' u, f u := by
    simpa [mass, f, Set.indicator] using
      tsum_subtype ((ulamBlock k)ᶜ) (fun u => ENNReal.ofReal (x u ^ 3))
  rw [he, ← ENNReal.sum_add_tsum_compl (block n) f]
  have hblock : (↑(block n) : Set Ulam) = ulamBlock n := Set.ext fun _ => mem_block
  rw [hblock]
  congr 1
  rw [← Finset.sum_attach]
  unfold projectedMass
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by split <;> positivity)]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : u.1 ∉ ulamBlock k
  · by_cases hx : 0 ≤ x u
    · simp [f, hu, max_eq_left hx]
    · have hp : x u ^ 3 ≤ 0 := (by decide : Odd 3).pow_nonpos (le_of_not_ge hx)
      simp [f, hu, max_eq_right (le_of_not_ge hx), ENNReal.ofReal_of_nonpos hp]
  · simp [f, hu]

/-- The discarded cubic mass bounds the error of a finite projection. -/
theorem projectedMass_bounds (k n : ℕ) (x : Ulam → ℝ) :
    ENNReal.ofReal (projectedMass k n (fun u => x u)) ≤ mass k x ∧
      mass k x ≤ ENNReal.ofReal (projectedMass k n (fun u => x u)) + mass n x := by
  rw [projectedMass_split k n x]
  refine ⟨le_self_add, add_le_add le_rfl (ENNReal.tsum_le_tsum fun u => ?_)⟩
  split
  · rfl
  · exact zero_le

/-- Real-valued clipping of an extended nonnegative mass. -/
noncomputable def clip (M : ℝ) (s : ℝ≥0∞) : ℝ := (min (ENNReal.ofReal M) s).toReal

theorem clip_nonneg (M : ℝ) (s : ℝ≥0∞) : 0 ≤ clip M s := ENNReal.toReal_nonneg

theorem clip_le {M : ℝ} (hM : 0 ≤ M) (s : ℝ≥0∞) : clip M s ≤ M :=
  ENNReal.toReal_le_of_le_ofReal hM (min_le_left _ _)

theorem clip_mono (M : ℝ) : Monotone (clip M) := fun _ _ h =>
  ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _))
    (min_le_min_left _ h)

theorem clip_ofReal {M x : ℝ} (hM : 0 ≤ M) (hx : 0 ≤ x) :
    clip M (ENNReal.ofReal x) = min M x := by
  rw [clip, ← ENNReal.ofReal_min, ENNReal.toReal_ofReal (le_min hM hx)]

theorem ofReal_clip {M : ℝ} (s : ℝ≥0∞) :
    ENNReal.ofReal (clip M s) = min (ENNReal.ofReal M) s :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _))

theorem clip_add_le {M η : ℝ} (hM : 0 ≤ M) (hη : 0 ≤ η) (s : ℝ≥0∞) :
    clip M (s + ENNReal.ofReal η) ≤ clip M s + η := by
  by_cases hs : ENNReal.ofReal M ≤ s
  · have he : clip M s = M := by rw [clip, min_eq_left hs, ENNReal.toReal_ofReal hM]
    linarith [clip_le hM (s + ENNReal.ofReal η)]
  · apply ENNReal.toReal_le_of_le_ofReal (add_nonneg (clip_nonneg _ _) hη)
    rw [ENNReal.ofReal_add (clip_nonneg _ _) hη, ofReal_clip, min_eq_right (le_of_not_ge hs)]
    exact min_le_right _ _

/-- The bounded finite projection for the proof of convergence in law. -/
noncomputable def projectedWindow {ι : Type*} (k n : ℕ) (M : ℝ) (H : ℝ≥0)
    (x : ι → ℝ≥0 → block n → ℝ) (ω : ι) : ℝ :=
  window H fun t => min M (projectedMass k n (x ω t))

theorem projectedWindow_nonneg {ι : Type*} {k n : ℕ} {M : ℝ} (hM : 0 ≤ M) {H : ℝ≥0}
    {x : ι → ℝ≥0 → block n → ℝ} (ω : ι) : 0 ≤ projectedWindow k n M H x ω :=
  window_nonneg hM fun _ => min_le_left _ _

theorem projectedWindow_le {ι : Type*} {k n : ℕ} {M : ℝ} (hM : 0 ≤ M) {H : ℝ≥0}
    {x : ι → ℝ≥0 → block n → ℝ} {y : ι → Ulam → ℝ≥0 → ℝ} (ω : ι)
    (hxy : ∀ t u, x ω t u = y ω u t) :
    projectedWindow k n M H x ω ≤ clip M (⨆ t, mass k (fun u => y ω u t)) := by
  apply window_le (clip_nonneg _ _)
  intro t
  rw [← clip_ofReal hM (projectedMass_nonneg k n _)]
  have hx : x ω t = fun u : block n => y ω u t := funext (hxy t)
  rw [hx]
  exact (clip_mono M) ((projectedMass_bounds k n (fun u => y ω u t)).1.trans
    (le_iSup (fun t => mass k (fun u => y ω u t)) t))

/-- A finite time window approximates the supremum when the profile vanishes beyond the window
and the discarded mass is uniformly small. -/
theorem clip_sup_le_projectedWindow_add {ι : Type*} {k n : ℕ} {M η : ℝ}
    (hM : 0 ≤ M) (hη : 0 ≤ η) {H : ℝ≥0} {x : ι → ℝ≥0 → block n → ℝ}
    {y : ι → Ulam → ℝ≥0 → ℝ} (ω : ι) (hxy : ∀ t u, x ω t u = y ω u t)
    (htail : ∀ t, mass n (fun u => y ω u t) ≤ ENNReal.ofReal η)
    (htime : ∀ t, H < t → ∀ u, y ω u t = 0) :
    clip M (⨆ t, mass k (fun u => y ω u t)) ≤ projectedWindow k n M H x ω + η := by
  have hw := projectedWindow_nonneg hM (x := x) (k := k) (H := H) ω
  apply ENNReal.toReal_le_of_le_ofReal (add_nonneg hw hη)
  rw [inf_iSup_eq]
  apply iSup_le
  intro t
  by_cases ht : t ≤ H
  · have hproj := (projectedMass_bounds k n (fun u => y ω u t)).2.trans
      (add_le_add le_rfl (htail t))
    have hclip := (clip_mono M hproj).trans (clip_add_le hM hη _)
    have hwin : min M (projectedMass k n (fun u => y ω u t)) ≤
        projectedWindow k n M H x ω := by
      rw [← show x ω t = fun u : block n => y ω u t from funext (hxy t)]
      exact le_window_of_le (f := fun s => min M (projectedMass k n (x ω s)))
        hM (fun _ => min_le_left _ _) (by exact_mod_cast ht)
    rw [clip_ofReal hM (projectedMass_nonneg k n _)] at hclip
    rw [← ofReal_clip]
    exact ENNReal.ofReal_le_ofReal (hclip.trans (add_le_add hwin le_rfl))
  · simp [mass, htime t (lt_of_not_ge ht)]

end PlanarMapsGrowthFragmentations.Lemma22Proof
