/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition16Count
public import PlanarMapsGrowthFragmentations.Proofs.Proposition3FiniteTransport

/-!
# The Boltzmann volume tail
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal BigOperators

namespace PlanarMapsGrowthFragmentations
namespace T2b

open Triangulation Counting BoltzmannProbability Proposition3Finite

/-- Rooted isomorphisms preserve the volume threshold event. -/
theorem volume_event_iso (v : ℝ) {T U : Triangulation} (h : T.Iso U)
    (ht : v ≤ (T.innerVertices : ℝ)) : v ≤ (U.innerVertices : ℝ) := by
  obtain ⟨e⟩ := iso_mapIso h
  rwa [← e.innerVertices]

private theorem measure_volume_eq (p : ℕ) (v : ℝ) :
    boltzmann p {T | v ≤ (T.innerVertices : ℝ)} =
      ∑' n : ℕ, if v ≤ (n : ℝ) then ENNReal.ofReal (criticalWeight ^ n / Z p) *
        ((triangulations n p).ncard : ℝ≥0∞) else 0 := by
  classical
  let B := {T : Triangulation | v ≤ (T.innerVertices : ℝ)}
  let B' := {T : Triangulation | Finite T.Dart ∧ T.perimeter = p ∧ T ∈ B}
  have hB' : MeasurableSet B' := measurable_finite_event p B
    (fun {_ _} h ht => volume_event_iso v h ht)
  have he : B =ᵐ[boltzmann p] B' := by
    filter_upwards [ae_finite_perimeter p] with T ht
    apply propext
    exact ⟨fun h => ⟨ht.1, ht.2, h⟩, fun h => h.2.2⟩
  change boltzmann p B = _
  rw [measure_congr he]
  simp only [boltzmann, Measure.sum_apply _ hB', Measure.smul_apply, smul_eq_mul]
  apply tsum_congr
  intro n
  have hc : countingLaw n p B' =
      if v ≤ (n : ℝ) then ((triangulations n p).ncard : ℝ≥0∞) else 0 := by
    let := (Enumeration.finite_triangulations n p).fintype
    rw [countingLaw, Measure.sum_apply _ hB']
    have hv (q : triangulations n p) :
        Quotient.out q.val ∈ B' ↔ v ≤ (n : ℝ) := by
      obtain ⟨hf, hp, hn⟩ := out_spec q
      simp only [B', B, mem_ofPred_eq, hf, hp, hn, true_and]
    simp only [Measure.dirac_apply' _ hB', indicator_apply, Pi.one_apply, hv]
    split_ifs
    · simp [tsum_fintype, Set.ncard]
    · simp
  rw [hc]
  split_ifs <;> simp only [mul_zero]

/-- Summing the pointwise volume bounds gives a tail proportional to
`p³ / (v √v)`. -/
theorem boltzmann_volume_tail : ∃ K : ℝ, 0 < K ∧ ∀ p : ℕ, 1 ≤ p →
    ∀ v : ℝ, 0 < v → boltzmann p {T | v ≤ (T.innerVertices : ℝ)} ≤
      ENNReal.ofReal (K * (p : ℝ) ^ 3 / (v * √v)) := by
  obtain ⟨K, hK, hmass⟩ := boltzmann_mass_le
  refine ⟨2 * K, by positivity, fun p hp v hv => ?_⟩
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp
  let a := 2 * K * (p : ℝ) ^ 3 / √v
  have ha : 0 ≤ a := by dsimp [a]; positivity
  let P (n : ℕ) := a / max v (n : ℝ)
  have hP (n : ℕ) : 0 ≤ P n := div_nonneg ha ((le_max_left _ _).trans' hv.le)
  have hP' (n : ℕ) : 0 ≤ P n - P (n + 1) := by
    apply sub_nonneg.mpr
    apply div_le_div_of_nonneg_left ha (hv.trans_le (le_max_left _ _))
    exact max_le_max_left _ (by push_cast; linarith)
  have hterm (n : ℕ) : (if v ≤ (n : ℝ) then ENNReal.ofReal (criticalWeight ^ n / Z p) *
      ((triangulations n p).ncard : ℝ≥0∞) else 0) ≤ ENNReal.ofReal (P n - P (n + 1)) := by
    split_ifs with hn
    · have hn0 := hv.trans_le hn
      have hn1 : 1 ≤ n := by exact_mod_cast hn0
      have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by
        unfold criticalWeight
        exact div_nonneg (by positivity) (K1Weights.Z_pos partitionFunction hp).le)]
      apply ENNReal.ofReal_le_ofReal
      apply (hmass n p hn1 hp).trans
      have hnext : v ≤ ((n + 1 : ℕ) : ℝ) := hn.trans (by push_cast; linarith)
      have hd : 0 < (n : ℝ) * ((n : ℝ) + 1) := by positivity
      have he : P n - P (n + 1) = a / ((n : ℝ) * ((n : ℝ) + 1)) := by
        dsimp only [P]
        rw [max_eq_right hn, max_eq_right hnext, Nat.cast_add, Nat.cast_one]
        field_simp [hn0.ne', (show 0 < (n : ℝ) + 1 by positivity).ne']
        ring
      rw [he, div_le_div_iff₀ (by positivity) hd]
      have hsq : (n : ℝ) * ((n : ℝ) + 1) ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
      have hroot := Real.sqrt_le_sqrt hn
      have hscale : K * (p : ℝ) ^ 3 * (2 * (n : ℝ) ^ 2) ≤ a * ((n : ℝ) ^ 2 * √(n : ℝ)) := by
        dsimp [a]
        rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hv)]
        calc
          _ = (2 * K * (p : ℝ) ^ 3 * (n : ℝ) ^ 2) * √v := by ring
          _ ≤ (2 * K * (p : ℝ) ^ 3 * (n : ℝ) ^ 2) * √(n : ℝ) := by gcongr
          _ = _ := by ring
      exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans hscale
    · exact bot_le
  rw [measure_volume_eq]
  apply (ENNReal.tsum_le_tsum hterm).trans
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro N
  rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => hP' n), Finset.sum_range_sub']
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ P 0 := sub_le_self _ (hP N)
    _ = _ := by dsimp [P, a]; rw [Nat.cast_zero, max_eq_left hv.le]; ring

end T2b
end PlanarMapsGrowthFragmentations
