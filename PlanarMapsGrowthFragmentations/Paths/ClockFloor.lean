/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.ClockBasic
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# Floor-sampled paths

The step path `t ↦ f ⌊a t⌋₊` is càdlàg for every nonnegative real sampling rate, in every
codomain topology. The proof uses the one-sided limits of integer floor.
-/

@[expose] public section


open Filter Set Topology
open scoped NNReal

namespace PlanarMapsGrowthFragmentations.K4Clocks

/-- The right-continuous step path associated with a real sampling rate. -/
noncomputable def natFloorPath {E : Type*} (a : ℝ) (f : ℕ → E) (t : ℝ≥0) : E :=
  f ⌊a * (t : ℝ)⌋₊

/-- Floor sampling at a nonnegative rate gives a càdlàg path in every topology. -/
theorem isCadlag_natFloorPath {E : Type*} [TopologicalSpace E]
    (a : ℝ) (ha : 0 ≤ a) (f : ℕ → E) : IsCadlag (natFloorPath a f) := by
  by_cases hzero : a = 0
  · subst a
    unfold natFloorPath
    simp only [zero_mul, Nat.floor_zero]
    exact IsCadlag.const
  have ha : 0 < a := lt_of_le_of_ne ha (Ne.symm hzero)
  let time : ℝ≥0 → ℝ := fun t => a * (t : ℝ)
  have htime : Continuous time := continuous_const.mul NNReal.continuous_coe
  have hstrict : StrictMono time := fun s t h => mul_lt_mul_of_pos_left h ha
  constructor
  · intro t
    have ht : Tendsto time (𝓝[>] t) (𝓝[≥] (time t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨htime.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with s hs using (hstrict hs).le⟩
    have hfloor := (tendsto_floor_right_pure_floor (time t)).comp ht
    change Tendsto (fun t : ℝ≥0 => f ⌊a * (t : ℝ)⌋₊) (𝓝[>] t)
      (𝓝 (f ⌊a * (t : ℝ)⌋₊))
    simpa only [time, Function.comp_def, Int.floor_toNat] using
      (tendsto_pure_nhds (fun j : ℤ => f j.toNat) ⌊time t⌋).comp hfloor
  · intro t
    have ht : Tendsto time (𝓝[<] t) (𝓝[<] (time t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨htime.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with s hs using hstrict hs⟩
    have hfloor := (tendsto_floor_left_pure_ceil_sub_one (time t)).comp ht
    refine ⟨f (⌈time t⌉ - 1).toNat, ?_⟩
    change Tendsto (fun t : ℝ≥0 => f ⌊a * (t : ℝ)⌋₊) (𝓝[<] t)
      (𝓝 (f (⌈a * (t : ℝ)⌉ - 1).toNat))
    simpa only [time, Function.comp_def, Int.floor_toNat] using
      (tendsto_pure_nhds (fun j : ℤ => f j.toNat) (⌈time t⌉ - 1)).comp hfloor

end PlanarMapsGrowthFragmentations.K4Clocks
