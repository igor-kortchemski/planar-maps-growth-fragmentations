/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma13DiscreteError
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Stopped height approximation on compact time intervals
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace Lemma13Geometry

/-- The probability that the stopped centered height somewhere on a compact physical-time
interval exceeds a fixed multiple of the square root of the initial perimeter tends to zero. -/
theorem tendsto_measure_centeredHeight_max {A : PeelingAlgorithm} (hA : A.IsLayers)
    {ε : ℝ} (hε : 0 < ε) (L : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun p : ℕ => boltzmann p {T | ∃ i ≤ ⌊(p : ℝ) ^ (3 / 2 : ℝ) * L⌋₊,
      r * √(p : ℝ) ≤ |centeredHeight A (ε * p) i T|}) atTop (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := measure_centeredHeight_max_le
  let D := 1 + C * L * ε ^ (-(3 / 2) : ℝ)
  have hcast : Tendsto (fun p : ℕ => (p : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun p : ℕ => r * √(p : ℝ)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp hcast).const_mul_atTop hr
  have hlim : Tendsto (fun p : ℕ => D / (r * √(p : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have hs : ∀ᶠ p : ℕ in atTop, 2 ≤ ε * (p : ℝ) :=
    (hcast.const_mul_atTop hε).eventually_ge_atTop 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ENNReal.tendsto_ofReal hlim) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hs, eventually_ge_atTop 1] with p hb hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  refine (h hA hp hb _ (mul_pos hr (Real.sqrt_pos.2 hp'))).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity)))
  have hN := Nat.floor_le (show 0 ≤ (p : ℝ) ^ (3 / 2 : ℝ) * (L : ℝ) by positivity)
  have ht : (p : ℝ) ^ (3 / 2 : ℝ) * (p : ℝ) ^ (-(3 / 2) : ℝ) = 1 := by
    rw [← Real.rpow_add hp']
    norm_num
  have hcalc :
      C * ((p : ℝ) ^ (3 / 2 : ℝ) * (L : ℝ)) * (ε * p) ^ (-(3 / 2) : ℝ) =
        C * L * ε ^ (-(3 / 2) : ℝ) := by
    rw [Real.mul_rpow hε.le hp'.le]
    calc
      _ = C * L * ε ^ (-(3 / 2) : ℝ) *
          ((p : ℝ) ^ (3 / 2 : ℝ) * (p : ℝ) ^ (-(3 / 2) : ℝ)) := by ring
      _ = _ := by rw [ht, mul_one]
  dsimp only [D]
  rw [← hcalc]
  gcongr

/-- Boundary occupation is the only remaining estimate needed for the stopped height
approximation. Its input here is convergence in probability of the normalized count. -/
theorem rootStoppedHeightApproximation_of_boundary
    (hbad : ∀ (A : PeelingAlgorithm), A.IsLayers → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∀ (L : ℝ≥0) (K : ℕ) {r : ℝ}, 0 < r →
        Tendsto (fun p : ℕ => boltzmann p
          {T | r * (p : ℝ) ^ (3 / 2 : ℝ) ≤
            boundaryVisits A (ε * p) ⌊(p : ℝ) ^ (3 / 2 : ℝ) * L⌋₊ K T}) atTop (𝓝 0)) :
    RootStoppedHeightApproximation := by
  intro A hA ε hε he L δ hδ
  let η := δ * ε / (4 * ((L : ℝ) + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨C, hC, h⟩ := abs_root_discrete_error_le A hA
  obtain ⟨K, hK⟩ := h η hη
  let r := δ * ε / (4 * C)
  have hr : 0 < r := by dsimp [r]; positivity
  let N (p : ℕ) := ⌊(p : ℝ) ^ (3 / 2 : ℝ) * L⌋₊
  let U (p : ℕ) := {T | ∃ i ≤ N p, δ / 4 * √(p : ℝ) ≤ |centeredHeight A (ε * p) i T|}
  let V (p : ℕ) := {T | r * (p : ℝ) ^ (3 / 2 : ℝ) ≤ boundaryVisits A (ε * p) (N p) K T}
  have hU := tendsto_measure_centeredHeight_max hA hε L (show 0 < δ / 4 by positivity)
  have hV := hbad A hA hε he L K hr
  have hUV : Tendsto (fun p => boltzmann p (U p) + boltzmann p (V p)) atTop (𝓝 0) := by
    simpa using hU.add hV
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUV
    (Eventually.of_forall fun _ => zero_le) ?_
  have hcast : Tendsto (fun p : ℕ => (p : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs : ∀ᶠ p : ℕ in atTop, 2 ≤ ε * (p : ℝ) :=
    (hcast.const_mul_atTop hε).eventually_ge_atTop 2
  have hinv := (Real.tendsto_sqrt_atTop.comp hcast).inv_tendsto_atTop
  have hpower := (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 2 by norm_num)).comp hcast
  have hmesh := hpower.inv_tendsto_atTop
  have herr : Tendsto (fun p : ℕ => 1 / √(p : ℝ) + (aTri : ℝ) *
      (1 / ε / (p : ℝ) ^ (3 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_zero, add_zero,
      Function.comp_apply, Pi.inv_apply] using
      hinv.add ((hmesh.const_mul (1 / ε)).const_mul (aTri : ℝ))
  have hδsmall : 0 < δ / 4 := by positivity
  filter_upwards [hs, eventually_ge_atTop 1, herr.eventually (gt_mem_nhds hδsmall)]
    with p hb hp hsmall
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hsp : 0 < √(p : ℝ) := Real.sqrt_pos.2 hp'
  have hscale : (p : ℝ) ^ (3 / 2 : ℝ) = p * √(p : ℝ) := by
    rw [mul_comm, Real.sqrt_eq_rpow, ← Real.rpow_add_one hp'.ne']
    norm_num
  have hbadset : {T | ∃ t ≤ L, δ < |rootStoppedHeight A ε p T t - (aTri : ℝ) *
      stoppedReciprocal (rootPerimeterPath A p T) (rootEntranceMark A ε p T) t|} ≤ᵐ[boltzmann p]
      U p ∪ V p := by
    filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T ht
    let := ht.1
    rintro ⟨t, htL, herror⟩
    by_contra hno
    have hu : T ∉ U p := fun h => hno (Or.inl h)
    have hv : T ∉ V p := fun h => hno (Or.inr h)
    let n := ⌊(p : ℝ) ^ (3 / 2 : ℝ) * t⌋₊
    have hn : n ≤ N p := Nat.floor_mono (mul_le_mul_of_nonneg_left htL (by positivity))
    have hmart : |centeredHeight A (ε * p) n T| / √(p : ℝ) ≤ δ / 4 :=
      (div_le_iff₀ hsp).mpr (le_of_not_ge fun hh => hu ⟨n, hn, hh⟩)
    have hh := exists_root_entrance hA T (show 0 ≤ ε * (p : ℝ) by positivity)
    have hD := hK T (ε * p) hb n
    have hI := abs_root_integral_mesh_error_le A hε hp T t hh
    let Q := ∑ i ∈ Finset.range (cutIndex A (ε * p) n T), 1 / ((A.cycle T [] i).length : ℝ)
    let H := ((A.minHeight T (cutIndex A (ε * p) n T)).toNat : ℝ)
    let I := stoppedReciprocal (rootPerimeterPath A p T) (rootEntranceMark A ε p T) t
    change δ < |rootStoppedHeight A ε p T t - (aTri : ℝ) * I| at herror
    rw [rootStoppedHeight_eq_cutIndex A ε p T t hh] at herror
    change δ < |H / √(p : ℝ) - (aTri : ℝ) * I| at herror
    have hηterm : η * (n : ℝ) / (ε * p) / √(p : ℝ) ≤ δ / 4 := by
      have hn' := Nat.floor_le (show 0 ≤ (p : ℝ) ^ (3 / 2 : ℝ) * (t : ℝ) by positivity)
      change (n : ℝ) ≤ (p : ℝ) ^ (3 / 2 : ℝ) * (t : ℝ) at hn'
      rw [hscale] at hn'
      have htL' : (t : ℝ) ≤ L := htL
      have hN' : (n : ℝ) ≤ (p * √(p : ℝ)) * (L : ℝ) :=
        hn'.trans (mul_le_mul_of_nonneg_left htL' (by positivity))
      have hle : η * (n : ℝ) / (ε * p) / √(p : ℝ) ≤ η * L / ε := by
        calc
          _ ≤ η * ((p * √(p : ℝ)) * L) / (ε * p) / √(p : ℝ) := by gcongr
          _ = _ := by field_simp
      refine hle.trans ?_
      dsimp [η]
      apply (div_le_iff₀ hε).mpr
      field_simp
      nlinarith
    have hocc : C * (boundaryVisits A (ε * p) n K T : ℝ) / (ε * p) / √(p : ℝ) ≤ δ / 4 := by
      have hV' : (boundaryVisits A (ε * p) (N p) K T : ℝ) ≤ r * (p : ℝ) ^ (3 / 2 : ℝ) :=
        le_of_not_ge (fun hh => hv hh)
      have hcN : (boundaryVisits A (ε * p) n K T : ℝ) ≤ boundaryVisits A (ε * p) (N p) K T := by
        exact_mod_cast boundaryVisits_mono A (ε * p) K T hn
      calc
        _ ≤ C * (r * (p : ℝ) ^ (3 / 2 : ℝ)) / (ε * p) / √(p : ℝ) := by
          gcongr
          exact hcN.trans hV'
        _ = δ / 4 := by rw [hscale]; dsimp [r]; field_simp
    have hD' := div_le_div_of_nonneg_right hD hsp.le
    change |H - (aTri : ℝ) * Q| / √(p : ℝ) ≤ _ at hD'
    change |I - Q / √(p : ℝ)| ≤ _ at hI
    have hc : 0 ≤ (aTri : ℝ) := NNReal.coe_nonneg _
    have htriangle : |H / √(p : ℝ) - (aTri : ℝ) * I| ≤
        |H - (aTri : ℝ) * Q| / √(p : ℝ) + (aTri : ℝ) * |I - Q / √(p : ℝ)| := by
      rw [show H / √(p : ℝ) - (aTri : ℝ) * I = (H - (aTri : ℝ) * Q) / √(p : ℝ) +
        (aTri : ℝ) * (Q / √(p : ℝ) - I) by ring]
      convert abs_add_le ((H - (aTri : ℝ) * Q) / √(p : ℝ))
        ((aTri : ℝ) * (Q / √(p : ℝ) - I)) using 1
      rw [abs_div, abs_of_pos hsp, abs_mul, abs_of_nonneg hc, abs_sub_comm I]
    have htotal := htriangle.trans (add_le_add hD' (mul_le_mul_of_nonneg_left hI hc))
    simp only [add_div] at htotal
    linarith
  exact (measure_mono_ae hbadset).trans (measure_union_le _ _)

end Lemma13Geometry
end PlanarMapsGrowthFragmentations
