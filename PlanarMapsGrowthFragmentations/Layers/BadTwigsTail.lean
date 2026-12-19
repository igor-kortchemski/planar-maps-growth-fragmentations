/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.BadTwigsMaximal
public import PlanarMapsGrowthFragmentations.Statements.Scaling
public import PlanarMapsGrowthFragmentations.Results.BoltzmannProbability

/-!
# The discrete tail estimate from a dominating supermartingale

Lemma B3.1 is reduced here to its two geometric and dynamical inputs: a nonnegative supermartingale
which dominates the selected cubic mass at the layer times, and an initial expectation bounded by
`3 ε p³`. No geometric or one-step fact is assumed by the exported definitions in this file.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace PlanarMapsGrowthFragmentations
namespace BadTwigs

/-- The normalized cubic mass at height `r` carried by a selected set of twigs. -/
noncomputable def cubicMass (A : PeelingAlgorithm) (p : ℕ) (S : Triangulation → Set Ulam)
    (T : Triangulation) (r : ℕ) : ℝ≥0∞ :=
  ∑' u : ↥(S T), ENNReal.ofReal (((A.sizeAtHeight T u r : ℝ) / p) ^ 3)

/-- The event that the supremum over heights of the selected cubic mass exceeds `δ`. -/
def crossingEvent (A : PeelingAlgorithm) (p : ℕ) (S : Triangulation → Set Ulam) (δ : ℝ) :
    Set Triangulation :=
  {T | ENNReal.ofReal δ < ⨆ r, cubicMass A p S T r}

/-- **Lemma B3.1, probabilistic reduction.** A nonnegative supermartingale with initial integral at
most `3 ε p³`, dominating `p³/6` times the selected cubic mass at each layer time, gives the uniform
bound `18 ε / δ`. The domination hypothesis includes a finite representative of `θ r`, as supplied
by the finite-peeling layer-time theorem. -/
theorem crossing_probability_bound {A : PeelingAlgorithm} (S : Triangulation → Set Ulam)
    {p : ℕ} (hp : 1 ≤ p) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {Z : ℕ → Triangulation → ℝ} (hZ : Supermartingale Z A.filtration (boltzmann p))
    (hnonneg : 0 ≤ Z) (hinitial : (∫ T, Z 0 T ∂boltzmann p) ≤ 3 * ε * (p : ℝ) ^ 3)
    (hdom : ∀ T r, ∃ n : ℕ, A.theta r T = n ∧
      cubicMass A p S T r * ENNReal.ofReal ((p : ℝ) ^ 3 / 6) ≤
        ENNReal.ofReal (Z n T)) :
    boltzmann p (crossingEvent A p S δ) ≤ ENNReal.ofReal (18 * ε / δ) := by
  let := boltzmannProbability p hp
  let B : ℝ := δ * (p : ℝ) ^ 3 / 6
  let C : ℝ := (p : ℝ) ^ 3 / 6
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hC : 0 < C := div_pos (pow_pos hp0 3) (by norm_num)
  have hB : 0 < B := div_pos (mul_pos hδ (pow_pos hp0 3)) (by norm_num)
  have hcross : ∀ T ∈ crossingEvent A p S δ, ∃ n, B ≤ Z n T := by
    intro T hT
    change ENNReal.ofReal δ < ⨆ r, cubicMass A p S T r at hT
    obtain ⟨r, hr⟩ := lt_iSup_iff.mp hT
    obtain ⟨n, -, hdom⟩ := hdom T r
    refine ⟨n, ?_⟩
    have hC0 : ENNReal.ofReal C ≠ 0 := ENNReal.ofReal_pos.mpr hC |>.ne'
    have hCtop : ENNReal.ofReal C ≠ ⊤ := ENNReal.ofReal_ne_top
    have hlt : ENNReal.ofReal B < ENNReal.ofReal (Z n T) := by
      have hBC : ENNReal.ofReal B = ENNReal.ofReal δ * ENNReal.ofReal C := by
        change ENNReal.ofReal (δ * (p : ℝ) ^ 3 / 6) = _
        rw [show δ * (p : ℝ) ^ 3 / 6 = δ * ((p : ℝ) ^ 3 / 6) by ring,
          ENNReal.ofReal_mul hδ.le]
      have hmul : ENNReal.ofReal δ * ENNReal.ofReal C <
          cubicMass A p S T r * ENNReal.ofReal C :=
        ENNReal.mul_lt_mul_left hC0 hCtop hr
      calc
        ENNReal.ofReal B = ENNReal.ofReal δ * ENNReal.ofReal C := hBC
        _ < cubicMass A p S T r * ENNReal.ofReal C := hmul
        _ = cubicMass A p S T r * ENNReal.ofReal ((p : ℝ) ^ 3 / 6) := rfl
        _ ≤ ENNReal.ofReal (Z n T) := hdom
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp hlt).1.le
  have hmeasure := measure_le_of_initial_integral_le hZ hnonneg hB hinitial hcross
  have heq : (3 * ε * (p : ℝ) ^ 3) / B = 18 * ε / δ := by
    dsimp [B]
    field_simp [hδ.ne', hp0.ne']
    ring
  rwa [heq] at hmeasure

/-- **Lemma B3.1, inequality (B2).** This is the exact bad-twig bound, conditional only on the
construction of its dominating weight supermartingale. -/
theorem bad_twig_tail {A : PeelingAlgorithm} (_hA : A.IsLayers)
    {p : ℕ} (hp : 1 ≤ p) {ε : ℝ} (_hε0 : 0 < ε) (_hε1 : ε < 1)
    {δ : ℝ} (hδ : 0 < δ) {Z : ℕ → Triangulation → ℝ}
    (hZ : Supermartingale Z A.filtration (boltzmann p)) (hnonneg : 0 ≤ Z)
    (hinitial : (∫ T, Z 0 T ∂boltzmann p) ≤ 3 * ε * (p : ℝ) ^ 3)
    (hdom : ∀ T r, ∃ n : ℕ, A.theta r T = n ∧
      cubicMass A p (fun V : Triangulation => (good A ε p V)ᶜ) T r *
        ENNReal.ofReal ((p : ℝ) ^ 3 / 6) ≤ ENNReal.ofReal (Z n T)) :
    boltzmann p {T | ENNReal.ofReal δ <
      ⨆ r, ∑' u : ↥(good A ε p T)ᶜ,
        ENNReal.ofReal (((A.sizeAtHeight T u r : ℝ) / p) ^ 3)} ≤
      ENNReal.ofReal (18 * ε / δ) := by
  have h := crossing_probability_bound (fun T : Triangulation => (good A ε p T)ᶜ)
    hp _hε0 hδ hZ hnonneg hinitial hdom
  simpa only [crossingEvent, cubicMass, mul_assoc] using h

/-- The same estimate for bad twigs outside `ulamBlock k`, in the shape used by Lemma 22. -/
theorem bad_outside_block_tail {A : PeelingAlgorithm} (_hA : A.IsLayers) (k : ℕ)
    {p : ℕ} (hp : 1 ≤ p) {ε : ℝ} (_hε0 : 0 < ε) (_hε1 : ε < 1)
    {δ : ℝ} (hδ : 0 < δ) {Z : ℕ → Triangulation → ℝ}
    (hZ : Supermartingale Z A.filtration (boltzmann p)) (hnonneg : 0 ≤ Z)
    (hinitial : (∫ T, Z 0 T ∂boltzmann p) ≤ 3 * ε * (p : ℝ) ^ 3)
    (hdom : ∀ T r, ∃ n : ℕ, A.theta r T = n ∧
      cubicMass A p (fun V : Triangulation => (ulamBlock k)ᶜ ∩ (good A ε p V)ᶜ) T r *
        ENNReal.ofReal ((p : ℝ) ^ 3 / 6) ≤ ENNReal.ofReal (Z n T)) :
    boltzmann p {T | ENNReal.ofReal δ <
      ⨆ r, ∑' u : ↥((ulamBlock k)ᶜ ∩ (good A ε p T)ᶜ),
        ENNReal.ofReal (((A.sizeAtHeight T u r : ℝ) / p) ^ 3)} ≤
      ENNReal.ofReal (18 * ε / δ) := by
  exact crossing_probability_bound
    (fun T : Triangulation => (ulamBlock k)ᶜ ∩ (good A ε p T)ᶜ)
    hp _hε0 hδ hZ hnonneg hinitial hdom

end BadTwigs
end PlanarMapsGrowthFragmentations
