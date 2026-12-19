/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Statements.StageB
public import PlanarMapsGrowthFragmentations.Proofs.Proposition16Tail

/-!
# Conditioning a successful exploration for Lemma 25

The unconditioned success event already meets the volume threshold, so the second conditioning
preserves the law on that event.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

/-- The volume threshold used in the conditioned monogon law. -/
def monogonThreshold (n : ℕ) : Set Triangulation :=
  {T | Finite T.Dart ∧ T.perimeter = 1 ∧ n ≤ T.innerVertices}

/-- The monogon volume threshold is measurable. -/
theorem measurableSet_monogonThreshold (n : ℕ) : MeasurableSet (monogonThreshold n) := by
  apply Proposition3Finite.measurable_finite_event 1 {T | n ≤ T.innerVertices}
  intro T U h hT
  obtain ⟨e⟩ := Counting.iso_mapIso h
  change n ≤ U.innerVertices
  rwa [← e.innerVertices]

/-- At the threshold of Lemma 25 the monogon tail is bounded above by a constant times
the inverse cube of the target perimeter. -/
theorem monogonThreshold_square_le :
    ∃ K : ℝ, 0 < K ∧ ∀ p : ℕ, 1 ≤ p →
      boltzmann 1 (monogonThreshold (p ^ 2)) ≤ ENNReal.ofReal (K / (p : ℝ) ^ 3) := by
  obtain ⟨K, hK, htail⟩ := T2b.boltzmann_volume_tail
  refine ⟨K, hK, fun p hp => ?_⟩
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hsub : monogonThreshold (p ^ 2) ⊆ {T : Triangulation |
      (p : ℝ) ^ 2 ≤ (T.innerVertices : ℝ)} := by
    intro T hT
    exact_mod_cast hT.2.2
  refine (measure_mono hsub).trans ?_
  have h := htail 1 le_rfl ((p : ℝ) ^ 2) (sq_pos_of_pos hp')
  rw [Nat.cast_one, one_pow, mul_one, Real.sqrt_sq hp'.le, ← pow_succ] at h
  exact h

/-- Conditioning on the volume threshold and then on a measurable success event contained
in it gives the original Boltzmann law conditioned on success. -/
theorem cond_monogonAtLeast_eq {n : ℕ} {E : Set Triangulation} (hE : MeasurableSet E)
    (hsub : E ⊆ monogonThreshold n) :
    ProbabilityTheory.cond (boltzmannMonogonAtLeast n) E =
      ProbabilityTheory.cond (boltzmann 1) E := by
  let := boltzmannProbability 1 le_rfl
  change ProbabilityTheory.cond (ProbabilityTheory.cond (boltzmann 1) (monogonThreshold n)) E = _
  rw [ProbabilityTheory.cond_cond_eq_cond_inter (measurableSet_monogonThreshold n) hE,
    Set.inter_eq_right.mpr hsub]

/-- An inverse-cube lower bound on success under the unconditioned law gives a uniform
positive lower bound after conditioning on volume. -/
theorem successProbability_ge_of_boltzmann
    {E : ℕ → Set Triangulation} {c : ℝ} (hc : 0 < c)
    (hE : ∀ᶠ p in atTop, E p ⊆ monogonThreshold (p ^ 2) ∧
      ENNReal.ofReal (c / (p : ℝ) ^ 3) ≤ boltzmann 1 (E p)) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ᶠ p in atTop, δ ≤ boltzmannMonogonAtLeast (p ^ 2) (E p) := by
  obtain ⟨K, hK, htail⟩ := monogonThreshold_square_le
  refine ⟨ENNReal.ofReal (c / K), ENNReal.ofReal_pos.mpr (div_pos hc hK), ?_⟩
  filter_upwards [hE, eventually_ge_atTop (1 : ℕ)] with p ⟨hsub, hmass⟩ hp
  let := boltzmannProbability 1 le_rfl
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  let S := monogonThreshold (p ^ 2)
  have hs : 0 < boltzmann 1 S :=
    (ENNReal.ofReal_pos.mpr (div_pos hc (pow_pos hp' _))).trans_le
      (hmass.trans (measure_mono hsub))
  have hsTop := measure_ne_top (boltzmann 1) S
  change _ ≤ ProbabilityTheory.cond (boltzmann 1) S (E p)
  rw [ProbabilityTheory.cond_apply (measurableSet_monogonThreshold _),
    Set.inter_eq_right.mpr hsub]
  suffices hh : ENNReal.ofReal (c / K) * boltzmann 1 S ≤ boltzmann 1 (E p) by
    calc
      _ = (boltzmann 1 S)⁻¹ * (boltzmann 1 S * ENNReal.ofReal (c / K)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hs.ne' hsTop, one_mul]
      _ ≤ _ := by gcongr; exact (mul_comm _ _).trans_le hh
  calc
    ENNReal.ofReal (c / K) * boltzmann 1 S ≤
        ENNReal.ofReal (c / K) * ENNReal.ofReal (K / (p : ℝ) ^ 3) :=
      by gcongr; exact htail p hp
    _ = ENNReal.ofReal (c / (p : ℝ) ^ 3) := by
      rw [← ENNReal.ofReal_mul (div_nonneg hc.le hK.le)]
      congr 1
      field_simp
    _ ≤ boltzmann 1 (E p) := hmass

end Lemma25Node
end PlanarMapsGrowthFragmentations
