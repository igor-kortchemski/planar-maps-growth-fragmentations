/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaH3ContactReward
public import PlanarMapsGrowthFragmentations.StageB.LemmaH3NoContact

/-!
# Integral radii for the two interior-center estimates

Use a third of the original radius before contact and half of it after
contact. The integer rounding and doubling the boundary scale change
only the constants in the power bounds.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace StageB.Corollary26

open Lemma25Node

/-- The UIPT lower-tail bound remains valid at the exploration radius used
in the no-contact case. -/
theorem rootSmallBall_third_le {μ : Measure Triangulation} (h₂ : RootVolumeLowerTail μ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ D : ℝ, 0 < D → ∃ K : ℝ, 0 < K ∧
      ∀ R s : ℕ, 1 ≤ s → C₀ * (s : ℝ) ≤ R →
        μ (rootSmallBall (R / 3) s) ≤ ENNReal.ofReal (K * ((s : ℝ) / R) ^ D) := by
  obtain ⟨C₀, hC₀, htail⟩ := h₂
  refine ⟨max 12 (4 * C₀), lt_max_of_lt_left (by norm_num), fun D hD => ?_⟩
  obtain ⟨K, hK, hb⟩ := htail D hD
  refine ⟨K * (4 : ℝ) ^ D, by positivity, fun R s hs hscale => ?_⟩
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hR : 12 ≤ R := by
    have hh := (mul_le_mul_of_nonneg_right (le_max_left 12 (4 * C₀)) (by positivity)).trans hscale
    exact_mod_cast (show (12 : ℝ) ≤ R by linarith)
  have hlo : (R : ℝ) ≤ 4 * (↑(R / 3 : ℕ) : ℝ) := by
    exact_mod_cast (show R ≤ 4 * (R / 3) by omega)
  have hscale' : C₀ * (s : ℝ) ≤ (↑(R / 3 : ℕ) : ℝ) := by
    have hh := (mul_le_mul_of_nonneg_right (le_max_right 12 (4 * C₀)) (by positivity)).trans hscale
    linarith only [hh, hlo]
  have hr : 0 < (↑(R / 3 : ℕ) : ℝ) := by exact_mod_cast (show 0 < R / 3 by omega)
  have hR' : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  refine (hb (R / 3) s hs hscale').trans (ENNReal.ofReal_le_ofReal ?_)
  have hratio : (s : ℝ) / (↑(R / 3 : ℕ) : ℝ) ≤ 4 * ((s : ℝ) / R) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hr hR']
    nlinarith only [mul_le_mul_of_nonneg_left hlo (show 0 ≤ (s : ℝ) by positivity)]
  have he := Real.rpow_le_rpow (by positivity) hratio hD.le
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by positivity)] at he
  exact (mul_le_mul_of_nonneg_left he hK.le).trans_eq (by ring)

/-- The early-contact reward at half radius and doubled boundary scale is
bounded at the original radius and scale. -/
theorem spineReward_earlyContact_le (hF : LemmaF.BoundarySmallBallTail) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ D : ℝ, 0 < D → ∃ K : ℝ, 0 < K ∧
      ∀ p R s n z : ℕ, 1 ≤ p → 1 ≤ s → 1 ≤ z → R ^ 2 ≤ p → C₀ * (s : ℝ) ≤ R →
        spineReward (Annulus.badContactReward p (R / 2) (2 * s)) n z ≤
          K * (p : ℝ) ^ 2 * Z p * ((s : ℝ) / R) ^ D := by
  obtain ⟨C₀, hC₀, htail⟩ := Annulus.spineReward_badContact_le hF
  refine ⟨max 12 (6 * C₀), lt_max_of_lt_left (by norm_num), fun D hD => ?_⟩
  obtain ⟨K, hK, hb⟩ := htail D hD
  refine ⟨K * (6 : ℝ) ^ D, by positivity, fun p R s n z hp hs hz hper hscale => ?_⟩
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hR : 12 ≤ R := by
    have hh := (mul_le_mul_of_nonneg_right (le_max_left 12 (6 * C₀)) (by positivity)).trans hscale
    exact_mod_cast (show (12 : ℝ) ≤ R by linarith)
  have hsR : s ≤ R := by
    have hh := (mul_le_mul_of_nonneg_right (le_max_left 12 (6 * C₀)) (by positivity)).trans hscale
    exact_mod_cast (show (s : ℝ) ≤ R by linarith)
  have hlo : (R : ℝ) ≤ 3 * (↑(R / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show R ≤ 3 * (R / 2) by omega)
  have hscale' : C₀ * (↑(2 * s : ℕ) : ℝ) ≤ (↑(R / 2 : ℕ) : ℝ) := by
    push_cast
    have hh := (mul_le_mul_of_nonneg_right (le_max_right 12 (6 * C₀)) (by positivity)).trans hscale
    linarith only [hh, hlo]
  have hl : (R / 2) * (2 * s) ≤ p := calc
    _ = (R / 2 * 2) * s := by rw [Nat.mul_assoc]
    _ ≤ R * R := Nat.mul_le_mul (by omega) hsR
    _ ≤ p := by simpa [pow_two] using hper
  have hr : 0 < (↑(R / 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < R / 2 by omega)
  have hR' : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  refine (hb p (R / 2) (2 * s) n z hp (by omega) (by omega) hz hscale' hl).trans ?_
  have hratio : (↑(2 * s : ℕ) : ℝ) / (↑(R / 2 : ℕ) : ℝ) ≤ 6 * ((s : ℝ) / R) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hr hR']
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hlo (show 0 ≤ (s : ℝ) by positivity)]
  have he := Real.rpow_le_rpow (by positivity) hratio hD.le
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) (by positivity)] at he
  have hz' := (K1Weights.Z_pos partitionFunction hp).le
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ K * (p : ℝ) ^ 2 * Z p)).trans_eq
    (by ring)

/-- A contact reached by the exploration radius leaves enough distance for the
half-radius ball extracted from the opened disk. -/
theorem Annulus.contact_at_third_smallBall {A : Annulus} (h : A.FirstContact)
    (x : A.Vertex) {R s : ℕ} (hR : 6 ≤ R) (hs : 1 ≤ s)
    (hd : A.graph.dist x (A.origin A.deleted.t2.val) ≤ R / 3 + 1)
    (hb : (Amplification.vertexBall A.graph x R).ncard ≤ s ^ 4)
    (hp : 1 < (A.openContact h).perimeter) :
    A.openContact h ∈ LemmaF.boundarySmallBall 1 (R / 2) (2 * s) :=
  contact_boundarySmallBall h x hs (by omega) hb hp

end StageB.Corollary26
end PlanarMapsGrowthFragmentations
