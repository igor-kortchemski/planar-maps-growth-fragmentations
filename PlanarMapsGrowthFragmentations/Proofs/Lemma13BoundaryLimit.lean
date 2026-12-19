/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Lemma13BlockOccupation
public import PlanarMapsGrowthFragmentations.Proofs.Lemma13Reduction
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Vanishing boundary occupation and the proof of Lemma 13
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

universe u

namespace PlanarMapsGrowthFragmentations
namespace Lemma13Geometry

set_option maxHeartbeats 600000 in
/-- The expected boundary count is negligible on the `p^(3/2)` time scale. -/
theorem boundaryOccupation : BoundaryOccupation := by
  intro A hA ε hε _ L K
  let a (p : ℕ) := (p : ℝ) ^ (3 / 2 : ℝ)
  let N (p : ℕ) := ⌊a p * (L : ℝ)⌋₊
  let V (p : ℕ) (T : Triangulation) := (boundaryVisits A (ε * p) (N p) K T : ℝ)
  have hcst : Tendsto (fun p : ℕ => (p : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ha : Tendsto a atTop atTop :=
    (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 2 by norm_num)).comp hcst
  have hb : Tendsto (fun p : ℕ => ε * (p : ℝ)) atTop atTop := hcst.const_mul_atTop hε
  obtain ⟨c, C, hc, hC, M, h⟩ := integral_boundaryVisits_blocks_le
  have hlim : Tendsto (fun p => (∫ T, V p T ∂boltzmann p) / a p) atTop (𝓝 0) := by
    rw [tendsto_order]
    constructor
    · intro v hv
      apply Eventually.of_forall
      intro p
      exact hv.trans_le (div_nonneg (integral_nonneg (fun _ => Nat.cast_nonneg _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    · intro δ hδ
      let η := c * δ / (8 * ((L : ℝ) + 1))
      have hη : 0 < η := by dsimp [η]; positivity
      obtain ⟨D, hD, M', hosc⟩ := integral_perimeterDisplacement_le η hη
      let E := 2 * D + (2 * K + 1 : ℝ)
      have hE : 0 ≤ E := by dsimp [E]; positivity
      obtain ⟨l₀, hl₀⟩ := exists_nat_ge (E / η)
      let l := l₀ + 1
      have hl : 0 < l := Nat.succ_pos _
      have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
      have hlE : E ≤ η * l := by
        have hle : (l₀ : ℝ) ≤ l := by exact_mod_cast Nat.le_succ l₀
        exact (div_le_iff₀ hη).mp (hl₀.trans hle) |>.trans_eq (mul_comm ..)
      have hlA : Tendsto (fun p : ℕ => (l : ℝ) / a p) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ha
      have hCb : Tendsto (fun p : ℕ => C * l / (ε * (p : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hb
      let W (p : ℕ) := (l : ℝ) / a p +
        (C * l / (ε * (p : ℝ)) + 3 * η) * ((L : ℝ) + l / a p)
      have hW : Tendsto W atTop (𝓝 (3 * η * (L : ℝ))) := by
        simpa only [W, zero_add, add_zero] using
          hlA.add ((hCb.add_const (3 * η)).mul (hlA.const_add (L : ℝ)))
      have hsmall : 3 * η * (L : ℝ) < c * δ := by
        have hP : 0 < (8 : ℝ) * ((L : ℝ) + 1) := by positivity
        have he : 3 * η * (L : ℝ) =
            (3 * (L : ℝ) / (8 * ((L : ℝ) + 1))) * (c * δ) := by dsimp [η]; ring
        rw [he]
        apply mul_lt_of_lt_one_left (mul_pos hc hδ)
        exact (div_lt_one hP).mpr (by nlinarith [NNReal.coe_nonneg L])
      filter_upwards [eventually_ge_atTop (1 : ℕ), hb.eventually_ge_atTop 3,
        hb.eventually_ge_atTop (M : ℝ), hb.eventually_ge_atTop (M' : ℝ),
        hW.eventually (gt_mem_nhds hsmall)] with p hp hb3 hbM hbM' hWp
      let b := ε * (p : ℝ)
      let q := N p / l + 1
      have hap : 0 < a p := by dsimp [a]; positivity
      have hbp : 0 < b := by dsimp [b]; positivity
      have hN : N p ≤ q * l := by
        have hmod := Nat.mod_lt (N p) hl
        have he := Nat.mod_add_div (N p) l
        simp only [q, Nat.add_mul, one_mul]
        rw [Nat.mul_comm (N p / l) l]
        omega
      have hQ : ((q * l : ℕ) : ℝ) ≤ a p * (L : ℝ) + l := by
        have he : q * l ≤ N p + l := by
          simp only [q, Nat.add_mul, one_mul]
          have he := Nat.mod_add_div (N p) l
          rw [Nat.mul_comm (N p / l) l]
          omega
        have he' : ((q * l : ℕ) : ℝ) ≤ (N p : ℝ) + l := by exact_mod_cast he
        have hn : (N p : ℝ) ≤ a p * (L : ℝ) :=
          Nat.floor_le (mul_nonneg hap.le (NNReal.coe_nonneg L))
        exact he'.trans (add_le_add hn le_rfl)
      have hQ' : ((q * l : ℕ) : ℝ) / a p ≤ (L : ℝ) + l / a p := by
        apply (div_le_iff₀ hap).mpr
        calc
          _ ≤ a p * (L : ℝ) + l := hQ
          _ = _ := by
            symm
            rw [add_mul, div_mul_cancel₀ _ hap.ne', mul_comm (L : ℝ)]
      have hg := h hA hp hb3 hbM K l q (η * l + D)
        (fun s => hosc hA hp (by linarith : 2 ≤ b) hbM' s l hl)
      have hm : (∫ T, V p T ∂boltzmann p) ≤
          ∫ T, (boundaryVisits A b (q * l) K T : ℝ) ∂boltzmann p := by
        apply integral_mono (integrable_boundaryVisits hA hp b (N p) K)
          (integrable_boundaryVisits hA hp b (q * l) K)
        intro T
        change (boundaryVisits A b (N p) K T : ℝ) ≤ (boundaryVisits A b (q * l) K T : ℝ)
        exact_mod_cast boundaryVisits_mono A b K T hN
      have hh := (mul_le_mul_of_nonneg_left hm hc.le).trans hg
      have hs : (q : ℝ) * (2 * (η * l + D) + (2 * K + 1 : ℝ)) ≤
          3 * η * ((q * l : ℕ) : ℝ) := by
        have hcorr : 2 * (η * l + D) + (2 * K + 1 : ℝ) ≤ 3 * η * l := by
          dsimp only [E] at hlE
          linarith only [hlE]
        calc
          _ ≤ (q : ℝ) * (3 * η * l) :=
            mul_le_mul_of_nonneg_left hcorr (Nat.cast_nonneg _)
          _ = _ := by push_cast; ring
      have hcoef : 0 ≤ C * (l : ℝ) / b + 3 * η := by positivity
      refine lt_of_mul_lt_mul_left ?_ hc.le
      calc
        c * ((∫ T, V p T ∂boltzmann p) / a p)
            ≤ (l * (1 + C * (q * l : ℕ) / b) + q *
                (2 * (η * l + D) + (2 * K + 1 : ℝ))) / a p := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right hh hap.le
        _ ≤ ((l : ℝ) * (1 + C * (q * l : ℕ) / b) + 3 * η * (q * l : ℕ)) / a p :=
          div_le_div_of_nonneg_right (add_le_add le_rfl hs) hap.le
        _ = (l : ℝ) / a p + (C * l / b + 3 * η) * (((q * l : ℕ) : ℝ) / a p) := by
          ring
        _ ≤ W p := add_le_add le_rfl (mul_le_mul_of_nonneg_left hQ' hcoef)
        _ < c * δ := hWp
  have h := ENNReal.tendsto_ofReal hlim
  rw [ENNReal.ofReal_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with p hp
  have hap : 0 < a p := by dsimp [a]; positivity
  have hnon : 0 ≤ᵐ[boltzmann p] V p := ae_of_all _ fun T => Nat.cast_nonneg _
  have hI := integrable_boundaryVisits hA hp (ε * p) (N p) K
  rw [ENNReal.ofReal_div_of_pos hap, ofReal_integral_eq_lintegral_ofReal hI hnon]
  simp only [ENNReal.ofReal_natCast, div_eq_mul_inv]
  rw [lintegral_mul_const _ (measurable_boundaryVisits hA _ _ _)]
  rfl

/-- The height along the locally largest cycle, jointly with the perimeter and entrance time. -/
theorem lemma13_complete : Lemma13.{u} :=
  lemma13_of_boundary_occupation limitStrictPassage boundaryOccupation

end Lemma13Geometry
end PlanarMapsGrowthFragmentations
