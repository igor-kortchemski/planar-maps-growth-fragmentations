/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary8
public import PlanarMapsGrowthFragmentations.Proofs.BallEqLayers
public import PlanarMapsGrowthFragmentations.Layers.Intrinsic
public import PlanarMapsGrowthFragmentations.Results.UIPTExists

/-!
# Sampling the cycle martingale at the layer times
-/

@[expose] public section

open Set MeasureTheory

namespace PlanarMapsGrowthFragmentations
namespace MartingaleNode

open PeelingD2 WithHoles

private theorem firstTime_le_iff {P : ℕ → Prop} {n : ℕ} :
    firstTime P ≤ (n : WithTop ℕ) ↔ ∃ k ≤ n, P k := by
  classical
  by_cases h : ∃ k, P k
  · rw [firstTime, dite_eq_left h]
    change WithTop.some (Nat.find h) ≤ WithTop.some n ↔ _
    exact WithTop.coe_le_coe.trans (Nat.find_le_iff h n)
  · have hn : ¬ ∃ k ≤ n, P k := fun ⟨k, _, hk⟩ => h ⟨k, hk⟩
    simp [firstTime, h, hn]

private theorem holes_above_of_same {A : PeelingAlgorithm} (hA : A.IsLayers)
    {T U : Triangulation} {n r : ℕ} (h : (A.explore T n).Same (A.explore U n))
    (hT : ∀ c ∈ (A.explore T n).holes, ∀ d ∈ c, r ≤ T.height (T.origin d)) :
    ∀ c ∈ (A.explore U n).holes, ∀ d ∈ c, r ≤ U.height (U.origin d) := by
  obtain ⟨f, hf⟩ := h
  have ht := explore_reachable A T n
  have hu := explore_reachable A U n
  have hv := valid_of_reachable ht
  have hv' := valid_of_reachable hu
  obtain ⟨R, hR⟩ := reachableRegions T _ ht
  obtain ⟨R', hR'⟩ := reachableRegions U _ hu
  intro c hc d hd
  rw [hf.holes] at hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hd
  have hs := hv.right_side _ hc₀ _ hd₀
  have hs' := hv'.right_side _ (mapped_hole_mem hf hc₀) _ (List.mem_map_of_mem hd₀)
  rw [← (layersState_explore reachableRegions hA U n).originLevel_eq hs',
    (levels_across T.perimeter_pos U.perimeter_pos hf hv hv' hR hR' hs).1,
    (layersState_explore reachableRegions hA T n).originLevel_eq hs]
  exact hT c₀ hc₀ d₀ hd₀

/-- The layer time is a stopping time because hole heights are intrinsic to the revealed state. -/
theorem isStoppingTime_theta
    (hmeas : ∀ (A : PeelingAlgorithm) (T₀ : Triangulation) (n : ℕ),
      MeasurableSet {T : Triangulation | (A.explore T₀ n).Same (A.explore T n)})
    (A : PeelingAlgorithm) (hA : A.IsLayers) (r : ℕ) :
    IsStoppingTime A.filtration (A.theta r) := by
  intro n
  let S := {T | A.theta r T ≤ (n : WithTop ℕ)}
  have hS (T U : Triangulation) (h : (A.explore T n).Same (A.explore U n)) :
      T ∈ S ↔ U ∈ S := by
    change firstTime _ ≤ (n : WithTop ℕ) ↔ firstTime _ ≤ (n : WithTop ℕ)
    rw [firstTime_le_iff, firstTime_le_iff]
    constructor
    · rintro ⟨k, hk, hT⟩
      exact ⟨k, hk, holes_above_of_same hA (explore_same_of_le reachableRegions A h k hk) hT⟩
    · rintro ⟨k, hk, hU⟩
      have h' := same_symm (valid_of_reachable (explore_reachable A T n))
        (valid_of_reachable (explore_reachable A U n)) h
      exact ⟨k, hk, holes_above_of_same hA (explore_same_of_le reachableRegions A h' k hk) hU⟩
  obtain ⟨I, hI, U, he⟩ := eq_iUnion_history A n S hS
  have hm : MeasurableSet[A.filtration n] S := by
    rw [he]
    exact MeasurableSet.iUnion fun i => measurableSet_filtration_history hmeas A n (U i)
  exact hm

/-- The layer stopping times are nondecreasing in the layer radius. -/
theorem theta_monotone (A : PeelingAlgorithm) (hA : A.IsLayers) : Monotone A.theta := by
  intro r s hrs T
  have hf := (ballEqLayers_of reachableRegions A hA T s).1
  lift A.theta s T to ℕ using hf with n hn
  have h : firstTime (fun k => ∀ c ∈ (A.explore T k).holes, ∀ d ∈ c,
      s ≤ T.height (T.origin d)) ≤ (n : WithTop ℕ) := le_of_eq hn.symm
  obtain ⟨k, hk, hs⟩ := firstTime_le_iff.mp h
  exact firstTime_le_iff.mpr ⟨k, hk, fun c hc d hd => hrs.trans (hs c hc d hd)⟩

/-- Proposition 11 given history measurability and the UIPT history law. -/
theorem proposition11_of_uipt_history
    (hmeas : ∀ (A : PeelingAlgorithm) (T₀ : Triangulation) (n : ℕ),
      MeasurableSet {T : Triangulation | (A.explore T₀ n).Same (A.explore T n)})
    (huipt : ∀ (A : PeelingAlgorithm) (μ : Measure Triangulation) (T : Triangulation)
        (n : ℕ), IsUIPT T.perimeter μ →
      μ {U | (A.explore T n).Same (A.explore U n)} =
        ENNReal.ofReal (uiptWeight T.perimeter (A.explore T n)))
    (hpos : ∀ m, 1 ≤ m → 0 < cycleWeight m) : Proposition11 := by
  intro A hA p hp
  obtain ⟨μ, hμ⟩ := uiptExists p hp
  let hθ := isStoppingTime_theta hmeas A hA
  let hm := theta_monotone A hA
  have hf (r : ℕ) (T : Triangulation) := (ballEqLayers_of reachableRegions A hA T r).1
  exact ⟨hθ, hm, corollary8_of_uipt_history hmeas huipt hpos A p μ hp hμ A.theta hθ hm
    (fun r => Filter.Eventually.of_forall (hf r)) (fun r => Filter.Eventually.of_forall (hf r))⟩

end MartingaleNode
end PlanarMapsGrowthFragmentations
