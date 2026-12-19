/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Limit.TailAtomlessCutLaw

/-!
# The post-cut tail of a canonical cell system
-/

@[expose] public section

open BGW.Skorokhod Function MeasureTheory Set
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations.TailAtomless

open CellCanonical LampertiPath LampertiRestart

variable {γ : ℝ} {ν : Measure DLoc} (R : RegularPath γ ν) {c : ℝ≥0}

private theorem finite_unitJumpTime (hc : 0 < c) (p : DLoc) (j : ℕ) :
    jumpTime (unitCell R c p) j ≠ ⊤ := by
  have h := unitCell_regular R hc p
  obtain ⟨_, -, -, habs, -⟩ := h.2.2.2.1
  obtain ⟨t, ht⟩ := exists_isRankedJump h.2.1 habs h.2.2.2.2.2 j
  rw [jumpTime_of_isRankedJump h.2.1 habs ht]
  exact ENNReal.coe_ne_top

/-- On regular original and shifted roots, the canonical embedding orders exactly the
post-cut daughter labels, and its cut tail has the scaled restarted value. -/
theorem canonicalCutTail_spec (hc : 0 < c) (z : PathFamily) (s : ℝ≥0) (k : ℕ)
    (hp : R.path (z []) = z [])
    (hps : R.path (DLoc.shift s (z [])) = DLoc.shift s (z [])) :
    let r := canonicalCutEmbedding R c s (z [])
    let y := drivers R z
    let a := rootCutTime γ c (y []) s
    StrictMono r ∧ range r = {j | a < (jumpTime (cell γ c y []) j).toNNReal} ∧
      cutTailSup γ c y k r = ENNReal.ofReal (Real.exp (3 * y [] s)) *
        tailSup γ c (drivers R) k (canonicalRestart R c s z) := by
  dsimp only
  let p := z []
  let y := drivers R z
  let z' := canonicalRestart R c s z
  let y' := drivers R z'
  let r := canonicalCutEmbedding R c s p
  obtain ⟨hinj, hrange, hmatch⟩ := canonicalCutRank_spec R hc s hp hps
  have hr : (r : ℕ → ℕ) = canonicalCutRank R c s p := by
    unfold r canonicalCutEmbedding
    rw [dite_eq_left hinj]
    rfl
  have hyroot : y [] = p.1 := by
    unfold y p drivers
    rw [hp]
  have hroot' : cell γ c y' [] = unitCell R c (DLoc.shift s p) := by
    funext t
    change lamperti γ (R.path (z' [])).1 (c * t) = _
    have he : z' [] = DLoc.shift s p := canonicalRestart_nil R c s z
    rw [he]
    rfl
  have hf : cell γ c y [] = unitCell R c p := rfl
  have hx : 0 < sizeFactor p.1 s := Real.exp_pos _
  have hdecr (q : DLoc) : StrictAnti (jumpSize (unitCell R c q)) := by
    have h := unitCell_regular R hc q
    obtain ⟨_, -, -, habs, -⟩ := h.2.2.2.1
    exact strictAnti_jumpSize h.2.1 habs h.2.2.2.2.2 h.2.2.2.2.1
  change StrictMono r ∧ _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · intro j l hjl
    apply (hdecr p).lt_iff_gt.mp
    rw [hr, (hmatch l).2, (hmatch j).2]
    exact mul_lt_mul_of_pos_left (hdecr _ hjl) hx
  · change range r = {j | rootCutTime γ c (y []) s < (jumpTime (cell γ c y []) j).toNNReal}
    rw [hyroot, hf, hr]
    exact hrange
  · have hscale := cutTailSup_eq (k := k) hc (regular_drivers R z) (regular_drivers R z') r hx
      (a := rootCutTime γ c p.1 s) ?_ ?_ ?_ ?_
    · have hpow : ((sizeFactor p.1 s : ℝ≥0) : ℝ) ^ 3 = Real.exp (3 * y [] s) := by
        change Real.exp (p.1 s) ^ 3 = _
        rw [hyroot, ← Real.exp_nat_mul]
        norm_num
      rw [hpow] at hscale
      exact hscale
    · intro j
      rw [hf, hroot']
      exact ⟨finite_unitJumpTime R hc p _, finite_unitJumpTime R hc (DLoc.shift s p) _⟩
    · intro j
      rw [hf, hroot', sizeFactor_rpow, hr]
      exact (hmatch j).1
    · intro j
      rw [hf, hroot', hr]
      exact (hmatch j).2
    · intro j w
      dsimp only [y, y', drivers]
      have he : z' (w ++ [j]) = z (w ++ [r j]) := by
        change canonicalRestart R c s z (w ++ [j]) = _
        rw [canonicalRestart_of_ne_nil R c s z (by simp), relabelWord_append_singleton]
      rw [he]

end PlanarMapsGrowthFragmentations.TailAtomless
