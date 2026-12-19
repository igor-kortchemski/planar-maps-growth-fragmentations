/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary18ChronologicalStopping
public import PlanarMapsGrowthFragmentations.Proofs.Lemma13PerimeterDrift

/-!
# Oriented splits used in the chronological occupation estimate
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical ENNReal

namespace PlanarMapsGrowthFragmentations.Corollary18Node

open WithHoles PeelingD2 Twigs Proposition3Finite Lemma13Geometry

/-- At a stopped history which selects a sufficiently large cycle, the split of
Lemma 13 that omits one low vertex has uniformly positive probability. -/
theorem measure_le_lintegral_selected_omit_one_low :
    ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, 4 ≤ M ∧ ∀ {A : PeelingAlgorithm}, A.IsLayers →
      ∀ (p : ℕ) {τ : Triangulation → WithTop ℕ} (hτ : IsStoppingTime A.filtration τ)
      {B : Set Triangulation},
      MeasurableSet[hτ.measurableSpace] B →
      (∀ T ∈ B, τ T ≠ ⊤) →
      (∀ T ∈ B, M ≤ (selectedCycle A T ((τ T).untopD 0)).length) →
      ENNReal.ofReal c * boltzmann p B ≤
        ∫⁻ T in B, (if selectedEvent A T ((τ T).untopD 0) =
          .split ((selectedCycle A T ((τ T).untopD 0)).length - 2)
          then 1 else 0) ∂boltzmann p := by
  obtain ⟨c, hc, M, hM⟩ := one_low_probability_lower partitionFunction
  refine ⟨c, hc, max 4 M, le_max_left _ _, ?_⟩
  intro A hA p τ hτ B hB hfinite hb
  let F : ℕ → ℕ → Event → ℝ → ℝ≥0∞ := fun m _ E _ => if E = .split (m - 2) then 1 else 0
  have he (T : Triangulation) (hT : T ∈ B) :
      3 ≤ (selectedCycle A T ((τ T).untopD 0)).length :=
    (show 3 ≤ max 4 M by omega).trans (hb T hT)
  have hm := setLIntegral_selectedStep_at_stoppingTime A hA p hτ F hB hfinite he
  change _ ≤ ∫⁻ T in B, F (selectedCycle A T ((τ T).untopD 0)).length
    (highCount (selectedCycle A T ((τ T).untopD 0))) (selectedEvent A T ((τ T).untopD 0))
    (selectedIncrement A T ((τ T).untopD 0)) ∂boltzmann p
  rw [hm, ← Measure.restrict_apply_univ, ← lintegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := boltzmann p) (hτ.measurableSpace_le _ hB)] with T hT
  let m := (selectedCycle A T ((τ T).untopD 0)).length
  let j := highCount (selectedCycle A T ((τ T).untopD 0))
  change ENNReal.ofReal c ≤ selectedStepMean m j F
  have h₄ : 4 ≤ m := (le_max_left _ _).trans (hb T hT)
  have hlarge : M ≤ m := (le_max_right _ _).trans (hb T hT)
  have hE : Admissible m (.split (m - 2)) := by
    change m - 2 < m
    omega
  apply (ENNReal.ofReal_le_ofReal (hM m hlarge)).trans
  unfold selectedStepMean
  have h := ENNReal.le_tsum (⟨.split (m - 2), hE⟩ : {E // Admissible m E})
    (f := fun E => ENNReal.ofReal (eventWeight m E.val) *
      F m j E.val (eventIncrement m j E.val))
  simpa only [eventWeight, F, ite_eq_left rfl, mul_one] using h

/-- The selected oriented split either completes the current layer or subtracts one
from the low count of the continuing child. -/
theorem selected_omit_one_low_progress {A : PeelingAlgorithm} (hA : A.IsLayers)
    {T : Triangulation} {n : ℕ} (hm : 4 ≤ (selectedCycle A T n).length)
    (hE : selectedEvent A T n = .split ((selectedCycle A T n).length - 2)) :
    ∃ (d : T.Dart) (q : List T.Dart), let c := selectedCycle A T n
      A.next T (A.explore T n) = some d ∧ (newCycles d c)[0]? = some q ∧
        (minOn T.toRootedMap c < minOn T.toRootedMap q ∨ lowCount q + 1 = lowCount c) := by
  cases hn : A.next T (A.explore T n) with
  | none => simp [selectedCycle, selectedHoleIndex, hn] at hm
  | some d =>
    obtain ⟨c, hc, hd⟩ := A.mem_hole T _ _ hn
    obtain ⟨L, R, hh⟩ := List.append_of_mem hc
    have hs := selectedCycle_eq hh hd hn
    rw [hs] at hm
    have he : event d (after d c) = .split (c.length - 2) := by
      simpa only [selectedEvent, hn, Option.map_some, Option.getD_some, hs] using hE
    obtain ⟨q, hq⟩ : ∃ q, (newCycles d c)[0]? = some q := by
      rcases newCycles_cases hd with h | ⟨q, hq, -⟩ | ⟨q, r, hq, -⟩
      · omega
      · exact ⟨q, by simp [hq]⟩
      · exact ⟨q, by simp [hq]⟩
    refine ⟨d, q, rfl, hs.symm ▸ hq, ?_⟩
    rw [hs]
    have hmono := (split_minOn_lowCount hA hc hd hn he
      (mem_newCycles.mp (List.mem_of_getElem? hq))).1
    rcases lt_or_eq_of_le hmono with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr (split_omit_one_low hA hc hd hn hm he hq heq.symm)

end PlanarMapsGrowthFragmentations.Corollary18Node
