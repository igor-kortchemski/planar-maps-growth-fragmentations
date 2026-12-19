/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.Lemma25Conditioning
public import PlanarMapsGrowthFragmentations.StageB.Lemma25Coupling
public import PlanarMapsGrowthFragmentations.StageB.Lemma25SuccessMass

/-!
# Proof module for Lemma 25

The unconditioned stopping-line estimate implies the required probability after conditioning
on volume. The coupling at the successful stopping line carries over to the conditioned law.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

/-- It suffices to find a measurable success event of inverse-cube Boltzmann mass that already
meets the volume threshold, together with a coupling under conditioning on this event. -/
theorem lemma25_of_unconditioned_success
    (E : ℕ → Set Triangulation) {c : ℝ} (hc : 0 < c)
    (hE : ∀ᶠ p in atTop, MeasurableSet (E p) ∧ E p ⊆ monogonThreshold (p ^ 2) ∧
      ENNReal.ofReal (c / (p : ℝ) ^ 3) ≤ boltzmann 1 (E p))
    (hγ : ∀ᶠ p in atTop, ∃ γ : Measure (Triangulation × Triangulation),
      IsProbabilityMeasure γ ∧
      γ.fst = ProbabilityTheory.cond (boltzmann 1) (E p) ∧ γ.snd = boltzmann p ∧
      ∀ᵐ pair ∂γ, ∃ q : List pair.1.Dart,
        q.length = p ∧ PeelingD2.Encloses pair.1.toRootedMap q ∧ pair.1.IsFilling q pair.2) :
    Lemma25 := by
  obtain ⟨δ, hδ, hmass⟩ := successProbability_ge_of_boltzmann hc (hE.mono fun _ h => h.2)
  refine ⟨E, hδ.trans_le (le_liminf_of_le (by isBoundedDefault) hmass), ?_⟩
  filter_upwards [hE, hγ, hmass] with p ⟨hMeas, hsub, _⟩ ⟨γ, hP, hfst, hsnd, hfill⟩ hp
  exact ⟨hMeas, hδ.trans_le hp, γ, hP, hfst.trans (cond_monogonAtLeast_eq hMeas hsub).symm,
    hsnd, hfill⟩

/-- The selected filling field on a successful exploration yields the coupling required
by Lemma 25 once its filling law and unconditioned success probability are established. -/
theorem lemma25_of_selected_filling
    (E : ℕ → Set Triangulation) (cycle : ℕ → (T : Triangulation) → List T.Dart)
    {c : ℝ} (hc : 0 < c)
    (hE : ∀ᶠ p in atTop, MeasurableSet (E p) ∧ E p ⊆ monogonThreshold (p ^ 2) ∧
      ENNReal.ofReal (c / (p : ℝ) ^ 3) ≤ boltzmann 1 (E p))
    (hcycle : ∀ᶠ p in atTop, ∀ T ∈ E p,
      (cycle p T).length = p ∧ PeelingD2.Encloses T.toRootedMap (cycle p T) ∧
        ∃ U, T.IsFilling (cycle p T) U)
    (hlaw : ∀ᶠ p in atTop, ∀ B : Set Triangulation, MeasurableSet B →
      MeasurableSet {T ∈ E p | ∃ U ∈ B, T.IsFilling (cycle p T) U} ∧
      boltzmann 1 {T ∈ E p | ∃ U ∈ B, T.IsFilling (cycle p T) U} =
        boltzmann 1 (E p) * boltzmann p B) :
    Lemma25 := by
  apply lemma25_of_unconditioned_success E hc hE
  filter_upwards [hE, hcycle, hlaw, eventually_ge_atTop (1 : ℕ)] with p
    ⟨hm, _, hprob⟩ hcy hfill hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hpos : 0 < boltzmann 1 (E p) :=
    (ENNReal.ofReal_pos.mpr (div_pos hc (pow_pos hp' _))).trans_le hprob
  exact coupling_of_selected_filling hm hpos (cycle p) hcy
    (fun B hB => (hfill B hB).1) (fun B hB => (hfill B hB).2)

/-- The staged exploration proves Lemma 25 once its unconditioned mass has the
inverse-cube lower bound. Its terminal history already supplies the fresh filling. -/
theorem lemma25_of_staged_success_mass {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ p : ℕ in atTop, ENNReal.ofReal (c / (p : ℝ) ^ 3) ≤
      boltzmann 1 (stagedSuccessPiece p).event) :
    Lemma25 := by
  refine lemma25_of_selected_filling (fun p => (stagedSuccessPiece p).event)
    (fun p => (stagedSuccessPiece p).cycle) hc ?_ ?_ ?_
  · exact h.mono fun p hp =>
      ⟨(stagedSuccessPiece p).measurable_event, (stagedSuccessPiece p).threshold, hp⟩
  · exact Eventually.of_forall fun p => (stagedSuccessPiece p).encloses
  · exact Eventually.of_forall fun p => (stagedSuccessPiece p).law

/-- The large-hole stopping line proves Lemma 25. -/
theorem lemma25_proof : Lemma25 := by
  obtain ⟨c, hc, h⟩ := boltzmann_staged_success_ge
  exact lemma25_of_staged_success_mass hc ((eventually_ge_atTop (16 : ℕ)).mono fun p hp => h p hp)

end Lemma25Node
end PlanarMapsGrowthFragmentations
