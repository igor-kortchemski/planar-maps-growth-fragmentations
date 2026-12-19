/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition16Tail
public import PlanarMapsGrowthFragmentations.Proofs.Theorem2FinalHoles
public import PlanarMapsGrowthFragmentations.Peeling.FillingVolume

/-!
# Proposition 16
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace PlanarMapsGrowthFragmentations
namespace T2b

open PeelingD2 WithHoles

/-- The probability in Proposition 16 is bounded by a constant times `ε`
uniformly in the original perimeter. -/
theorem proposition16_proof : Proposition16 := by
  intro A hA δ hδ
  obtain ⟨K, hK, htail⟩ := boltzmann_volume_tail
  have hbdd (ε : ℝ) (hε : 0 < ε) (p : ℕ) (hp : 1 ≤ p) :
      boltzmann p {T | ENNReal.ofReal δ <
        ⨆ c ∈ ((A (ε * p)).final T).holes, (T.volumeInside c : ℝ≥0∞) / (p : ℝ≥0∞) ^ 2} ≤
          ENNReal.ofReal (18 * K / (δ * √δ) * ε) := by
    let b : ℝ := ε * p
    let v : ℝ := δ * (p : ℝ) ^ 2
    let D : ℝ := K * b / (v * √v)
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp
    have hv : 0 < v := mul_pos hδ (sq_pos_of_pos hp0)
    have hD : 0 ≤ D := by dsimp [D, b]; positivity
    have hmeasure := measure_final_event_le (A b) (hA b) p hp
      {T | ENNReal.ofReal δ <
        ⨆ c ∈ ((A b).final T).holes, (T.volumeInside c : ℝ≥0∞) / (p : ℝ≥0∞) ^ 2}
      {T | v ≤ (T.innerVertices : ℝ)}
      (ENNReal.ofReal D) ENNReal.ofReal_ne_top
      (fun {_ _} hi ht => volume_event_iso v hi ht)
      (fun T hT he => by
        let := hT
        let H := (A b).final T
        have hH : H.Reachable := explore_reachable (A b) T (((A b).stopTime T).untopD 0)
        obtain ⟨R, hr⟩ := reachableRegions T H hH
        have hbad : ∃ c ∈ H.holes, v ≤ (T.volumeInside c : ℝ) := by
          by_contra! hno
          change ENNReal.ofReal δ <
            ⨆ c ∈ H.holes, (T.volumeInside c : ℝ≥0∞) / (p : ℝ≥0∞) ^ 2 at he
          apply (not_le_of_gt he)
          refine iSup_le fun c => iSup_le fun hc => ?_
          have hp' : (p : ℝ≥0∞) ^ 2 ≠ 0 := by positivity
          apply (ENNReal.div_le_iff hp' (by simp)).mpr
          have hprod : ENNReal.ofReal v = ENNReal.ofReal δ * (p : ℝ≥0∞) ^ 2 := by
            dsimp [v]
            rw [ENNReal.ofReal_mul hδ.le, ENNReal.ofReal_pow hp0.le, ENNReal.ofReal_natCast]
          rw [← hprod, ← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal (hno c hc).le
        obtain ⟨c, hc, hcv⟩ := hbad
        have henc := hr.encloses (valid_of_reachable hH).external hc
        obtain ⟨t, _, ht⟩ := henc.exists_filling_of_finite
        refine ⟨c, hc, t, ?_, ht⟩
        change v ≤ (t.innerVertices : ℝ)
        simpa only [volumeInside_eq henc ht] using hcv)
      (fun q hq hqb => by
        apply (htail q hq v hv).trans
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg q),
          ← ENNReal.ofReal_mul hD]
        apply ENNReal.ofReal_le_ofReal
        dsimp [D]
        calc
          _ = K * (q : ℝ) / (v * √v) * (q : ℝ) ^ 2 := by ring
          _ ≤ _ := by gcongr)
    rw [← ENNReal.ofReal_mul hD] at hmeasure
    have heq : D * (18 * (p : ℝ) ^ 2) = 18 * K / (δ * √δ) * ε := by
      dsimp [D, b, v]
      rw [Real.sqrt_mul hδ.le, Real.sqrt_sq hp0.le]
      have hs : √δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
      field_simp [hδ.ne', hp0.ne', hs]
    rwa [heq] at hmeasure
  have hc : Continuous fun ε : ℝ => ENNReal.ofReal (18 * K / (δ * √δ) * ε) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)
  have ht : Tendsto (fun ε : ℝ => ENNReal.ofReal (18 * K / (δ * √δ) * ε))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, ENNReal.ofReal_zero] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact iSup_le fun p => iSup_le fun hp => hbdd ε hε p hp

end T2b
end PlanarMapsGrowthFragmentations
