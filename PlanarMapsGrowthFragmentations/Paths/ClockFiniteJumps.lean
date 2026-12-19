/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.ClockUnique

/-!
# Large jumps on nonnegative compact time horizons

Left limits commute with compact restriction. Consequently BGW's finite large-jump criterion
applies directly to càdlàg real paths on the nonnegative half-line.
-/

@[expose] public section


open Filter Set Topology
open scoped NNReal

namespace PlanarMapsGrowthFragmentations.K4Clocks

private lemma leftLim_cadlagRestrict {T : ℝ} {g : ℝ≥0 → ℝ} (hg : IsCadlag g)
    {t : ℝ≥0} (htT : t ≤ T) {x : Set.Icc (0 : ℝ) T} (hx : (x : ℝ) = (t : ℝ)) :
    Function.leftLim (cadlagRestrict T g hg) x = Function.leftLim g t := by
  by_cases ht0 : t = 0
  · subst t
    have hT : 0 ≤ T := (show (0 : ℝ) ≤ 0 from le_rfl).trans htT
    let z : Set.Icc (0 : ℝ) T := ⟨0, le_rfl, hT⟩
    have hx0 : x = z := Subtype.ext hx
    subst x
    rw [leftLim_eq_of_isBot (f := cadlagRestrict T g hg) (a := z)
      (by intro b; exact b.2.1)]
    rw [leftLim_eq_of_isBot (f := g) (a := (0 : ℝ≥0)) (by intro b; exact b.2)]
    rfl
  · let _ : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt
      ⟨0, (bot_lt_iff_ne_bot.mpr ht0)⟩
    let F := cadlagRestrict T g hg
    let inc : ℝ≥0 → Set.Icc (0 : ℝ) T := fun s =>
      ⟨min (s : ℝ) T, le_min s.2 (t.2.trans htT), min_le_right _ _⟩
    have hinc : Continuous inc := by
      apply Continuous.subtype_mk (continuous_subtype_val.min continuous_const)
    have hinct : inc t = x := by
      apply Subtype.ext
      change min (t : ℝ) T = (x : ℝ)
      rw [hx, min_eq_left htT]
    have hwithin : Tendsto inc (𝓝[<] t) (𝓝[<] x) := by
      apply tendsto_nhdsWithin_iff.mpr
      rw [← hinct]
      refine ⟨hinc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [Set.mem_Iio] at hs
      apply Set.mem_Iio.mpr
      have hsle : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hs.le
      have hsT : (s : ℝ) ≤ T := hsle.trans htT
      change min (s : ℝ) T < min (t : ℝ) T
      rw [min_eq_left hsT, min_eq_left htT]
      exact hs
    have hlimF := (BGW.Skorokhod.isCadlag F).tendsto_nhdsLT_leftLim x |>.comp hwithin
    have heq : (fun s => F (inc s)) =ᶠ[𝓝[<] t] g := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [Set.mem_Iio] at hs
      simp only [F, inc, cadlagRestrict]
      apply congrArg g
      apply NNReal.eq
      have hsle : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hs.le
      have hsT : (s : ℝ) ≤ T := hsle.trans htT
      change min (s : ℝ) T = (s : ℝ)
      exact min_eq_left hsT
    have hlimF' : Tendsto g (𝓝[<] t)
        (𝓝 (Function.leftLim F x)) := (tendsto_congr' heq).mp hlimF
    exact tendsto_nhds_unique hlimF' (hg.tendsto_nhdsLT_leftLim t)

/-- On a bounded nonnegative-time horizon there are finitely many jumps above a threshold. -/
theorem finite_largeJumps {g : ℝ≥0 → ℝ} (hg : IsCadlag g)
    {R : ℝ≥0} {ε : ℝ} (hε : 0 < ε) :
    {t : Iic R | ε < |g t - Function.leftLim g t|}.Finite := by
  let F := cadlagRestrict (R : ℝ) g hg
  let inc : Iic R → Set.Icc (0 : ℝ) (R : ℝ) := fun t => ⟨t.1, t.1.2, t.2⟩
  refine Set.Finite.of_injOn (f := inc) (s := {t : Iic R | ε < |g t - Function.leftLim g t|})
    (t := {x : Set.Icc (0 : ℝ) (R : ℝ) | ε < dist (Function.leftLim F x) (F x)}) ?_ ?_
    (BGW.Skorokhod.finite_setOf_jump_gt F hε)
  · intro t ht
    change ε < dist (Function.leftLim F (inc t)) (F (inc t))
    have hleft := leftLim_cadlagRestrict hg (Set.mem_Iic.mp t.2) (x := inc t) rfl
    change Function.leftLim F (inc t) = Function.leftLim g t at hleft
    rw [hleft]
    change ε < dist (Function.leftLim g t) (g t)
    rw [Real.dist_eq, abs_sub_comm]
    exact ht
  · intro a _ b _ hab
    apply Subtype.ext
    apply NNReal.eq
    exact congrArg (fun x : Set.Icc (0 : ℝ) (R : ℝ) => (x : ℝ)) hab

end PlanarMapsGrowthFragmentations.K4Clocks
