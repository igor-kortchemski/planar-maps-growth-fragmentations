/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.AmplificationAnalytic
public import PlanarMapsGrowthFragmentations.StageB.LemmaGInputs

/-!
# Assembly of Proposition 23 from the first-moment estimate

This module reconciles the finite-volume center count used in the amplification argument with
the count appearing in the first-moment estimate, and then applies the analytic amplification.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace StageB.Proposition23Assembly

open StageB.Amplification

/-- The natural-number radius condition in the first-moment estimate is the real fourth-root
condition used by the amplification theorem. -/
private lemma radius_eqv (n r : ℕ) :
    (r : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) ↔ r ^ 4 ≤ n := by
  constructor
  · intro h
    have hpow : (r : ℝ) ^ (4 : ℕ) ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) :=
      pow_le_pow_left₀ (by positivity) h _
    rw [fourth_root_pow (by positivity : (0 : ℝ) ≤ n)] at hpow
    exact_mod_cast hpow
  · intro h
    by_contra! hr
    have hpow : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) < (r : ℝ) ^ (4 : ℕ) :=
      pow_lt_pow_left₀ hr (by positivity) (by decide)
    rw [fourth_root_pow (by positivity : (0 : ℝ) ≤ n)] at hpow
    have : n < r ^ 4 := by exact_mod_cast hpow
    omega

/-- The uniform monogon law is supported on finite triangulations. -/
private lemma ae_finite_uniformLaw (n : ℕ) :
    ∀ᵐ T ∂uniformLaw n 1, Finite T.Dart := by
  let := (Enumeration.finite_triangulations n 1).to_subtype
  rw [uniformLaw]
  refine Measure.ae_smul_measure ?_ _
  rw [countingLaw, Measure.ae_sum_iff]
  intro q
  let _ : Finite (Quotient.out q.val).Dart := (Counting.out_spec q).1
  exact ((ae_dirac_iff
    (BoltzmannProbability.measurableSet_isoClass _ (Counting.out_spec q).1)).2
      (Triangulation.isoSetoid.iseqv.refl _)).mono fun T hT => by
        obtain ⟨e⟩ := Counting.iso_mapIso hT
        exact Finite.of_equiv _ e.darts

/-- On finite triangulations, the analytically extended center count is the unmodified natural
number of centers with a small ball. -/
private lemma centerCount_eq_of_finite (T : Triangulation) (hT : Finite T.Dart) (r s : ℕ) :
    centerCount r ((s : ℝ) ^ (4 : ℕ)) T =
      ({x : T.Vertex | {y : T.Vertex | T.graph.dist x y ≤ r}.ncard ≤ s ^ 4}.ncard : ℝ≥0∞) := by
  simp only [centerCount, hT, ↓reduceIte, vertexBall]
  congr 2
  ext x
  norm_cast

/-- The two center-count conventions have the same first moment under every uniform monogon law. -/
private lemma lintegral_centerCount (n r s : ℕ) :
    (∫⁻ T, centerCount r ((s : ℝ) ^ (4 : ℕ)) T ∂uniformLaw (n - 1) 1) =
      ∫⁻ T, ({x : T.Vertex | {y : T.Vertex | T.graph.dist x y ≤ r}.ncard ≤ s ^ 4}.ncard :
        ℝ≥0∞) ∂uniformLaw (n - 1) 1 := by
  apply lintegral_congr_ae
  filter_upwards [ae_finite_uniformLaw (n - 1)] with T hT
  exact centerCount_eq_of_finite T hT r s

end StageB.Proposition23Assembly

open StageB

/-- **Proposition 23**, assembled from the all-center first-moment estimate. -/
theorem proposition23_of_firstMoment (h : StageB.LemmaG.FirstMomentEstimate) : Proposition23 := by
  obtain ⟨C₀, hC₀, hfirst⟩ := h
  obtain ⟨K, hK, hfirst⟩ := hfirst 19 (by norm_num)
  apply Amplification.proposition23_of_centerCount
    (C₀ := max C₀ 1) (K := K) (a := 5 / 2) (D := 19) (le_max_right _ _) hK.le
      (by norm_num) (by norm_num)
  intro n r s hn hs hrs hrn
  have hrs' : C₀ * (s : ℝ) ≤ r := by
    exact (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) (by positivity)).trans hrs
  rw [Proposition23Assembly.lintegral_centerCount]
  exact hfirst n r s (by omega) hs hrs' (Proposition23Assembly.radius_eqv n r |>.mp hrn)

end PlanarMapsGrowthFragmentations
