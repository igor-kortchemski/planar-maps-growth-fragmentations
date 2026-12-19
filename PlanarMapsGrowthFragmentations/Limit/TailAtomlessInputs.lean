/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Defs.CellSystem

/-!
# Restart inputs for atomlessness of a limiting tail supremum

This file fixes the tail supremum and the restart interface used in the proof of Lemma B5.1.
The interface records precisely the scaling, independence, restarted-law, and small-time
identification facts supplied by the cell-system construction.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

universe u

namespace PlanarMapsGrowthFragmentations.TailAtomless

/-- The supremum over time of the cubic cell mass outside `ulamBlock k`. -/
noncomputable def tailSup {Ω : Type*} (γ : ℝ) (c : ℝ≥0)
    (ξ : Ω → Ulam → ℝ≥0 → ℝ) (k : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ t, ∑' u : ↥(ulamBlock k)ᶜ, ENNReal.ofReal (cellAt γ c (ξ ω) u t ^ 3)

/-- The restart facts needed for Lemma B5.1.

At each positive cut time, the daughters born after the cut are ranked within the
surviving forest. Almost surely the resulting tail is the restarted tail scaled by the
cube of the original root size at the cut. The restarted tail has the original tail law
and is independent of that root size. The positive full tail agrees with all sufficiently
late terms of the sequence of cut tails. -/
structure RestartInputs {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : Ω → Ulam → ℝ≥0 → ℝ) (γ : ℝ) (c : ℝ≥0) (k : ℕ) where
  /-- Deterministic times at which the ancestor is cut. -/
  cutTime : ℕ → ℝ≥0
  /-- The cut times are positive, so the one-time ancestor law has no atoms. -/
  cutTime_pos : ∀ n, 0 < cutTime n
  /-- The tail obtained after deleting all families born by the cut. -/
  cutTail : ℕ → Ω → ℝ≥0∞
  /-- The restarted tail before multiplication by the ancestor's size factor. -/
  restartedTail : ℕ → Ω → ℝ≥0∞
  /-- The restarted tail is a.e.-measurable. -/
  restartedTail_aemeasurable : ∀ n, AEMeasurable (restartedTail n) μ
  /-- Restarting at the cut gives the original tail law. -/
  restartedTail_law : ∀ n, μ.map (restartedTail n) = μ.map (tailSup γ c ξ k)
  /-- The ancestor at the cut is independent of the restarted tail. -/
  indep : ∀ n, IndepFun (fun ω => ξ ω [] (cutTime n)) (restartedTail n) μ
  /-- Almost-sure size scaling of the restarted cell system. -/
  cutTail_eq : ∀ n, ∀ᵐ ω ∂μ, cutTail n ω =
    ENNReal.ofReal (Real.exp (3 * ξ ω [] (cutTime n))) * restartedTail n ω
  /-- Small cuts eventually capture every positive value of the original tail. -/
  eventually_eq : ∀ᵐ ω ∂μ, 0 < tailSup γ c ξ k ω →
    ∀ᶠ n in atTop, tailSup γ c ξ k ω = cutTail n ω

end PlanarMapsGrowthFragmentations.TailAtomless
