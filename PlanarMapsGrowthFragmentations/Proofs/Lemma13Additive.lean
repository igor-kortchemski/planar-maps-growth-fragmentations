/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PlanarMapsGrowthFragmentations.Proofs.Lemma13DriftLimit

/-!
# Discrete additive-functional estimates

The stopped drift sum is controlled by an interior error and the number of boundary visits.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace PlanarMapsGrowthFragmentations
namespace Lemma13Geometry

/-- Subtracting the interpolant at the beginning and the end costs at most one unit when
both corrections lie in `[0,1]`. -/
theorem abs_min_sub_additive_le {A A₀ H H₀ D : ℝ} (h : H ≤ A ∧ A ≤ H + 1)
    (h₀ : H₀ ≤ A₀ ∧ A₀ ≤ H₀ + 1) :
    |H - H₀ - D| ≤ |A - A₀ - D| + 1 := by
  have he : H - H₀ - D = (A - A₀ - D) + ((A₀ - H₀) - (A - H)) := by ring
  have hb : |(A₀ - H₀) - (A - H)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  rw [he]
  exact (abs_add_le ..).trans (add_le_add_right hb _)

/-- The discrepancy between the drift sum and the reciprocal-perimeter sum is at most the
interior tolerance times the number of steps, plus a bounded cost per boundary visit, all
divided by the cutoff perimeter. -/
theorem sum_drift_discrepancy_le (hZ : PartitionFunction) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → ∃ K : ℕ,
      ∀ (P G : ℕ → ℕ) (s : ℕ) (b : ℝ), 0 < b →
      (∀ i < s, 3 ≤ P i ∧ b ≤ (P i : ℝ) ∧ G i ≤ P i) →
      |∑ i ∈ Finset.range s, (drift (P i) (G i) - (aTri : ℝ) / P i)| ≤
        η * s / b + C * ((Finset.range s).filter
          (fun i => G i < K ∨ P i - G i < K)).card / b := by
  classical
  obtain ⟨C, hC, hbound⟩ := drift_secondMoment_bounds hZ
  refine ⟨C + (aTri : ℝ), by positivity, fun η hη => ?_⟩
  obtain ⟨K, hlimit⟩ := drift_uniform_internal hZ η hη
  refine ⟨K, fun P G s b hb hpre => ?_⟩
  let bad (i : ℕ) : Prop := G i < K ∨ P i - G i < K
  have ha : 0 ≤ (aTri : ℝ) := NNReal.coe_nonneg _
  have hpt (i : ℕ) (hi : i ∈ Finset.range s) :
      |drift (P i) (G i) - (aTri : ℝ) / P i| ≤
        η / b + if bad i then (C + (aTri : ℝ)) / b else 0 := by
    obtain ⟨h₃, hp, hg⟩ := hpre i (Finset.mem_range.mp hi)
    have hpos : (0 : ℝ) < P i := hb.trans_le hp
    by_cases h : bad i
    · have hδ := (hbound (P i) (G i) h₃ hg).1
      rw [ite_eq_left h]
      calc
        _ ≤ |drift (P i) (G i)| + (aTri : ℝ) / P i := by
          exact (abs_sub ..).trans_eq (by rw [abs_of_nonneg (div_nonneg ha hpos.le)])
        _ ≤ (C + (aTri : ℝ)) / P i := by rw [add_div]; exact add_le_add_left hδ _
        _ ≤ (C + (aTri : ℝ)) / b :=
          div_le_div_of_nonneg_left (by positivity) hb hp
        _ ≤ _ := le_add_of_nonneg_left (div_nonneg hη.le hb.le)
    · have hgood : K ≤ G i ∧ K ≤ P i - G i := by
        dsimp [bad] at h
        omega
      have hd := (hlimit (P i) (G i) hg hgood.1 hgood.2).le
      have he : drift (P i) (G i) - (aTri : ℝ) / P i =
          ((P i : ℝ) * drift (P i) (G i) - (aTri : ℝ)) / P i := by
        field_simp
      rw [he, abs_div, abs_of_pos hpos, ite_eq_right h, add_zero]
      exact (div_le_div_of_nonneg_right hd hpos.le).trans
        (div_le_div_of_nonneg_left hη.le hb hp)
  calc
    _ ≤ ∑ i ∈ Finset.range s, |drift (P i) (G i) - (aTri : ℝ) / P i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range s, (η / b + if bad i then (C + (aTri : ℝ)) / b else 0) :=
      Finset.sum_le_sum hpt
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_filter, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
      dsimp only [bad]
      ring

/-- Summing the drift of a stopped height interpolant bounds the expected number of completed
layers, with one unit of error from the endpoint corrections. -/
theorem integral_layers_le {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {I H : ℕ → Ω → ℝ} (N : ℕ) {D : ℝ}
    (hI : ∀ n ≤ N, MeasureTheory.Integrable (I n) μ)
    (hH₀ : MeasureTheory.Integrable (H 0) μ) (hHN : MeasureTheory.Integrable (H N) μ)
    (hlo : ∀ᵐ ω ∂μ, H N ω ≤ I N ω) (hhi : ∀ᵐ ω ∂μ, I 0 ω ≤ H 0 ω + 1)
    (hstep : ∀ i < N, (∫ ω, I (i + 1) ω - I i ω ∂μ) ≤ D) :
    (∫ ω, H N ω - H 0 ω ∂μ) ≤ 1 + (N : ℝ) * D := by
  have hsum : (∫ ω, I N ω ∂μ) - (∫ ω, I 0 ω ∂μ) ≤ (N : ℝ) * D := calc
    _ = ∑ i ∈ Finset.range N, ((∫ ω, I (i + 1) ω ∂μ) - (∫ ω, I i ω ∂μ)) :=
      (Finset.sum_range_sub (fun i => ∫ ω, I i ω ∂μ) N).symm
    _ ≤ ∑ _i ∈ Finset.range N, D := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [← MeasureTheory.integral_sub (hI _ (by omega)) (hI _ hi'.le)]
      exact hstep i hi'
    _ = _ := by simp [nsmul_eq_mul]
  have hcomp : (∫ ω, H N ω - H 0 ω ∂μ) ≤ ∫ ω, (I N ω - I 0 ω) + 1 ∂μ := by
    refine MeasureTheory.integral_mono_ae (hHN.sub hH₀)
      (((hI N le_rfl).sub (hI 0 (Nat.zero_le _))).add (MeasureTheory.integrable_const 1)) ?_
    filter_upwards [hlo, hhi] with ω hl hh
    linarith
  rw [MeasureTheory.integral_add (f := fun ω => I N ω - I 0 ω)
    (g := fun _ => (1 : ℝ)) ((hI N le_rfl).sub (hI 0 (Nat.zero_le _)))
    (MeasureTheory.integrable_const 1), MeasureTheory.integral_sub (hI N le_rfl)
    (hI 0 (Nat.zero_le _))] at hcomp
  simp at hcomp
  linarith

/-- Pathwise form of the discrete additive approximation. The only random errors left to
estimate are the centered fluctuation and the boundary occupation count. -/
theorem abs_height_additive_error (hZ : PartitionFunction) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → ∃ K : ℕ,
      ∀ (P G : ℕ → ℕ) (s : ℕ) (b : ℝ), 0 < b →
      (∀ i < s, 3 ≤ P i ∧ b ≤ (P i : ℝ) ∧ G i ≤ P i) →
      ∀ (A A₀ H H₀ : ℝ), H ≤ A → A ≤ H + 1 → H₀ ≤ A₀ → A₀ ≤ H₀ + 1 →
      |H - H₀ - (aTri : ℝ) * (∑ i ∈ Finset.range s, 1 / (P i : ℝ))| ≤
        |A - A₀ - (∑ i ∈ Finset.range s, drift (P i) (G i))| + 1 +
          η * s / b + C * ((Finset.range s).filter
            (fun i => G i < K ∨ P i - G i < K)).card / b := by
  obtain ⟨C, hC, h⟩ := sum_drift_discrepancy_le hZ
  refine ⟨C, hC, fun η hη => ?_⟩
  obtain ⟨K, hK⟩ := h η hη
  refine ⟨K, fun P G s b hb hpre A A₀ H H₀ hH hA hH₀ hA₀ => ?_⟩
  let D := (aTri : ℝ) * (∑ i ∈ Finset.range s, 1 / (P i : ℝ))
  let M := A - A₀ - ∑ i ∈ Finset.range s, drift (P i) (G i)
  have he : A - A₀ - D = M + ∑ i ∈ Finset.range s, (drift (P i) (G i) - (aTri : ℝ) / P i) := by
    dsimp only [D, M]
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    simp only [mul_one_div]
    ring
  refine (abs_min_sub_additive_le ⟨hH, hA⟩ ⟨hH₀, hA₀⟩).trans ?_
  change |A - A₀ - D| + 1 ≤ _
  rw [he]
  have hsum := hK P G s b hb hpre
  have hadd := (abs_add_le M _).trans (add_le_add_right hsum _)
  dsimp only [M] at hadd
  linarith

end Lemma13Geometry
end PlanarMapsGrowthFragmentations
