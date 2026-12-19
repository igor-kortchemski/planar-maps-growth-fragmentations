/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.HeightTailPeeling
public import PlanarMapsGrowthFragmentations.Proofs.Theorem2FinalHoles
public import PlanarMapsGrowthFragmentations.Proofs.Theorem2Geometry

/-!
# Theorem 2
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace PlanarMapsGrowthFragmentations
namespace T2b

open PeelingD2

private theorem measure_tall_vertices_le {K : ℝ}
    (hK : ∀ p : ℕ, 1 ≤ p → ∀ h : ℝ, 0 < h →
      boltzmann p {T | h ≤ ((⨆ x, T.height x : ℕ) : ℝ)} ≤
        ENNReal.ofReal (K * (p : ℝ) ^ 2 * √(p : ℝ) / h ^ 5))
    (p : ℕ) (hp : 1 ≤ p) (h : ℝ) (hh : 0 < h) :
    boltzmann p {T | ∃ x : T.Vertex, h ≤ (T.height x : ℝ)} ≤
      ENNReal.ofReal (K * (p : ℝ) ^ 2 * √(p : ℝ) / h ^ 5) := by
  apply le_trans _ (hK p hp h hh)
  apply measure_mono_ae
  filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T ht
  rintro ⟨x, hx⟩
  let := ht.1
  have : Finite T.Vertex := inferInstanceAs (Finite (Quotient _))
  have hb : BddAbove (range T.height) := (Set.finite_range T.height).bddAbove
  exact hx.trans (by exact_mod_cast le_ciSup hb x)

private theorem fifth_sqrt (x : ℝ) (hx : 0 ≤ x) : (√x) ^ 5 = x ^ 2 * √x := by
  linear_combination ((√x) ^ 2 + x) * √x * Real.sq_sqrt hx

/-- The probability in Theorem 2 is bounded by a constant times `√ε` for every perimeter. -/
theorem theorem2_proof : Theorem2 := by
  intro A hA δ hδ
  obtain ⟨K, hK, htail⟩ := HeightTail.T2b.boltzmann_height_tail
  have hbdd (ε : ℝ) (hε : 0 < ε) (p : ℕ) (hp : 1 ≤ p) :
      boltzmann p {T | ENNReal.ofReal (δ * √(p : ℝ)) ≤
        (T.hausdorffDist univ ((A (ε * p)).final T).vertices : ℝ≥0∞)} ≤
          ENNReal.ofReal (18 * K / δ ^ 5 * √ε) := by
    let b : ℝ := ε * p
    let h : ℝ := δ * √(p : ℝ)
    let D : ℝ := K * √b / h ^ 5
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp
    have hh : 0 < h := mul_pos hδ (Real.sqrt_pos.mpr hp0)
    have hD : 0 ≤ D := div_nonneg (mul_nonneg hK (Real.sqrt_nonneg _)) (pow_nonneg hh.le _)
    have hmeasure := measure_final_event_le (A b) (hA b) p hp
      {T | ENNReal.ofReal h ≤ (T.hausdorffDist univ ((A b).final T).vertices : ℝ≥0∞)}
      {T | ∃ x : T.Vertex, h ≤ (T.height x : ℝ)}
      (ENNReal.ofReal D) ENNReal.ofReal_ne_top
      (fun {_ _} hi ht => height_event_iso h hi ht)
      (fun T hT he => by
        let := hT
        obtain ⟨c, hc, t, ht, htall⟩ :=
          exists_tall_filling (explore_reachable (A b) T (((A b).stopTime T).untopD 0)) hh he
        exact ⟨c, hc, t, htall, ht⟩)
      (fun q hq hqb => by
        apply (measure_tall_vertices_le htail q hq h hh).trans
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg q),
          ← ENNReal.ofReal_mul hD]
        apply ENNReal.ofReal_le_ofReal
        dsimp [D]
        calc
          _ ≤ K * (q : ℝ) ^ 2 * √b / h ^ 5 := by gcongr
          _ = _ := by ring)
    rw [← ENNReal.ofReal_mul hD] at hmeasure
    have heq : D * (18 * (p : ℝ) ^ 2) = 18 * K / δ ^ 5 * √ε := by
      dsimp [D, b, h]
      rw [mul_pow, fifth_sqrt _ hp0.le, Real.sqrt_mul hε.le]
      have hps : √(p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
      field_simp [hδ.ne', hp0.ne', hps]
    rwa [heq] at hmeasure
  have hc : Continuous fun ε : ℝ => ENNReal.ofReal (18 * K / δ ^ 5 * √ε) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul Real.continuous_sqrt)
  have ht : Tendsto (fun ε : ℝ => ENNReal.ofReal (18 * K / δ ^ 5 * √ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero, ENNReal.ofReal_zero] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact iSup_le fun p => iSup_le fun hp => hbdd ε hε p hp

end T2b
end PlanarMapsGrowthFragmentations
