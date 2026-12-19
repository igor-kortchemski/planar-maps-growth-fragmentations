/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Sequences

/-!
# Choosing shrinking cutoffs along a subsequence
-/

@[expose] public section

open Filter Topology

namespace PlanarMapsGrowthFragmentations.Proposition12Node

/-- A sequence of cutoff limits can be approached along a diagonal subsequence of the original
laws. The choice can also satisfy any prescribed lower bounds on the selected indices. -/
theorem exists_tendsto_diagonal {E : Type*} [PseudoMetricSpace E]
    {x : ℕ → ℕ → E} {y : ℕ → E} {z : E}
    (hx : ∀ k, Tendsto (x k) atTop (𝓝 (y k))) (hy : Tendsto y atTop (𝓝 z))
    (lower : ℕ → ℕ) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ (∀ k, lower k ≤ m k) ∧
      Tendsto (fun k => x k (m k)) atTop (𝓝 z) := by
  let e (k : ℕ) : ℝ := (1 / 2) ^ k
  have he (k : ℕ) : 0 < e k := by dsimp [e]; positivity
  choose N hN using fun k =>
    eventually_atTop.1 ((Metric.tendsto_nhds.mp (hx k)) (e k) (he k))
  let m : ℕ → ℕ := Nat.rec (max (lower 0) (N 0))
    (fun k prev => max (prev + 1) (max (lower (k + 1)) (N (k + 1))))
  have hm (k : ℕ) : max (lower k) (N k) ≤ m k := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  refine ⟨m, strictMono_nat_of_lt_succ fun k => ?_, fun k => (le_max_left _ _).trans (hm k), ?_⟩
  · exact (Nat.lt_succ_self _).trans_le (le_max_left _ _)
  · have hdist (k : ℕ) : dist (x k (m k)) (y k) < e k :=
      hN k _ ((le_max_right _ _).trans (hm k))
    have he0 : Tendsto e atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hy (ε / 2) (half_pos hε),
      he0.eventually (Iio_mem_nhds (half_pos hε))] with k hk he'
    exact (dist_triangle _ (y k) _).trans_lt (by linarith [hdist k])

end PlanarMapsGrowthFragmentations.Proposition12Node
