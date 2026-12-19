/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.MeasureTheory.Measure.Continuity

/-!
# A maximal inequality on an event known at the starting time
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations
namespace Proposition15Node

/-- On an event measurable at time k, the maximal inequality after k charges only
the integral at time k on that event. -/
theorem maximal_on_history {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {f : ℕ → Ω → ℝ}
    (hf : Martingale f ℱ μ) (hnonneg : ∀ n ω, 0 ≤ f n ω) (k : ℕ)
    {S : Set Ω} (hS : MeasurableSet[ℱ k] S) (threshold : ℝ≥0) :
    (threshold : ℝ≥0∞) * μ ({ω | ∃ n : ℕ, (threshold : ℝ) ≤ f (k + n) ω} ∩ S) ≤
      ∫⁻ ω in S, ENNReal.ofReal (f k ω) ∂μ := by
  let G : Filtration ℕ ‹MeasurableSpace Ω› :=
    ⟨fun n => ℱ (k + n), fun i j h => ℱ.mono (Nat.add_le_add_left h k), fun n => ℱ.le (k + n)⟩
  let g (n : ℕ) := f (k + n)
  let ν := μ.restrict S
  have hm : Martingale g G ν := by
    apply martingale_of_setIntegral_eq_succ (fun i => hf.stronglyMeasurable (k + i))
      (fun i => (hf.integrable (k + i)).integrableOn)
    intro n E hE
    have hE' : MeasurableSet E := G.le n E hE
    change MeasurableSet[ℱ (k + n)] E at hE
    have hES : MeasurableSet[ℱ (k + n)] (E ∩ S) :=
      hE.inter (ℱ.mono (Nat.le_add_right k n) S hS)
    simpa only [g, ν, Measure.restrict_restrict hE'] using
      hf.setIntegral_eq (show k + n ≤ k + (n + 1) by omega) hES
  let E (m : ℕ) : Set Ω := {ω | ∃ n ≤ m, (threshold : ℝ) ≤ g n ω}
  have hE (m : ℕ) : E m = {ω | (threshold : ℝ) ≤
      (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one fun n => g n ω} := by
    ext ω
    simp only [E, Set.mem_ofPred_eq, Finset.le_sup'_iff, Finset.mem_range, Nat.lt_succ_iff]
  have hbound (m : ℕ) : (threshold : ℝ≥0∞) * ν (E m) ≤ ∫⁻ ω, ENNReal.ofReal (f k ω) ∂ν := by
    have h0 := maximal_ineq hm.submartingale (fun n ω => hnonneg (k + n) ω) (ε := threshold) m
    rw [← hE] at h0
    refine h0.trans ((ENNReal.ofReal_le_ofReal (setIntegral_le_integral (hm.integrable m)
      (Eventually.of_forall (hnonneg (k + m))))).trans ?_)
    have hint := hm.setIntegral_eq (Nat.zero_le m) (s := Set.univ) MeasurableSet.univ
    simp only [Measure.restrict_univ, g, Nat.add_zero] at hint
    rw [← hint, ofReal_integral_eq_lintegral_ofReal (by simpa [g] using hm.integrable 0)
      (Eventually.of_forall (hnonneg k))]
  have hU : (⋃ m, E m) = {ω | ∃ n : ℕ, (threshold : ℝ) ≤ f (k + n) ω} := by
    ext ω
    simp only [mem_iUnion, E, g, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, n, _, hn⟩ => ⟨n, hn⟩, fun ⟨n, hn⟩ => ⟨n, n, le_rfl, hn⟩⟩
  have hmono : Monotone E := fun i j hij ω ⟨n, hn, hω⟩ => ⟨n, hn.trans hij, hω⟩
  rw [← Measure.restrict_apply' (ℱ.le k S hS), ← hU, hmono.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le hbound

end Proposition15Node
end PlanarMapsGrowthFragmentations
