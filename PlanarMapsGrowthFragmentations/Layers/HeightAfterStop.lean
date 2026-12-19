/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.Intrinsic
public import PlanarMapsGrowthFragmentations.Layers.Theta
public import PlanarMapsGrowthFragmentations.Proofs.MartingaleStopping

/-!
# Peeling stopped at one layer
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations
namespace Corollary27Proof

open PeelingD2 WithHoles PeelingAlgorithm MartingaleNode

/-- Follow the original peeling rule until all intrinsic hole heights reach `r`. -/
noncomputable def stopAtLayer (A : PeelingAlgorithm) (r : ℕ) : PeelingAlgorithm := by
  classical
  refine ⟨fun T h => if ∀ c ∈ h.holes, ∀ d ∈ c, r ≤ originLevel h d then none
    else A.next T h, ?_, ?_⟩
  · intro T h d hd
    split at hd
    · contradiction
    · exact A.mem_hole T h d hd
  · intro T U h j f hh hj hf
    obtain ⟨R, hr⟩ := reachableRegions T h hh
    obtain ⟨S, hs⟩ := reachableRegions U j hj
    have hv := valid_of_reachable hh
    have hw := valid_of_reachable hj
    have he : (∀ c ∈ j.holes, ∀ d ∈ c, r ≤ originLevel j d) ↔
        (∀ c ∈ h.holes, ∀ d ∈ c, r ≤ originLevel h d) := by
      rw [hf.holes]
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      constructor <;> intro H c hc d hd
      · rw [← (levels_across T.perimeter_pos U.perimeter_pos hf hv hw hr hs
          (hv.right_side _ hc _ hd)).1]
        exact H c hc d hd
      · rw [(levels_across T.perimeter_pos U.perimeter_pos hf hv hw hr hs
          (hv.right_side _ hc _ hd)).1]
        exact H c hc d hd
    by_cases H : ∀ c ∈ h.holes, ∀ d ∈ c, r ≤ originLevel h d
    · rw [ite_eq_left H, ite_eq_left (he.mpr H)]
      rfl
    · rw [ite_eq_right H, ite_eq_right (he.not.mpr H)]
      exact A.next_eq T U h j f hh hj hf

private theorem next_stopAtLayer {A : PeelingAlgorithm} (hA : A.IsLayers)
    (T : Triangulation) (r n : ℕ) :
    (stopAtLayer A r).next T (A.explore T n) =
      if ∀ c ∈ (A.explore T n).holes, ∀ d ∈ c, r ≤ T.height (T.origin d) then none
      else A.next T (A.explore T n) := by
  classical
  change (if ∀ c ∈ (A.explore T n).holes, ∀ d ∈ c, r ≤ originLevel (A.explore T n) d then none
    else A.next T (A.explore T n)) = _
  congr 1
  apply propext
  have he (c) (hc : c ∈ (A.explore T n).holes) (d) (hd : d ∈ c) :
      originLevel (A.explore T n) d = T.height (T.origin d) :=
    (layersState_explore reachableRegions hA T n).originLevel_eq
      ((valid_of_reachable (explore_reachable A T n)).right_side _ hc _ hd)
  exact ⟨fun h c hc d hd => he c hc d hd ▸ h c hc d hd,
    fun h c hc d hd => (he c hc d hd).symm ▸ h c hc d hd⟩

/-- The layer time is precisely when the restricted rule stops, with the same explored state. -/
theorem final_stopAtLayer {A : PeelingAlgorithm} (hA : A.IsLayers) (T : Triangulation) (r : ℕ) :
    (stopAtLayer A r).final T = A.exploreAt T (A.theta r T) := by
  classical
  let P (n : ℕ) := ∀ c ∈ (A.explore T n).holes, ∀ d ∈ c, r ≤ T.height (T.origin d)
  have ex : ∃ n, P n := exists_holes_above reachableRegions hA T r
  let n := @Nat.find P (fun _ => Classical.propDecidable _) ex
  have hn : A.theta r T = (n : WithTop ℕ) := by
    unfold theta firstTime
    rw [dite_eq_left ex]
  let B := stopAtLayer A r
  have he (k : ℕ) (hk : k ≤ n) : B.explore T k = A.explore T k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hkn : k < n := hk
      have hkP : ¬ P k := @Nat.find_min P (fun _ => Classical.propDecidable _) ex k hkn
      change ¬ (∀ c ∈ (A.explore T k).holes, ∀ d ∈ c, r ≤ T.height (T.origin d)) at hkP
      simp only [explore, ih hkn.le, B, next_stopAtLayer hA, ite_eq_right hkP]
  have hstop : B.next T (B.explore T n) = none := by
    rw [he n le_rfl]
    change (stopAtLayer A r).next T (A.explore T n) = none
    rw [next_stopAtLayer hA, ite_eq_left
      (@Nat.find_spec P (fun _ => Classical.propDecidable _) ex)]
  have hcontinue (k : ℕ) (hk : k < n) : B.next T (B.explore T k) ≠ none := by
    rw [he k hk.le]
    change (stopAtLayer A r).next T (A.explore T k) ≠ none
    rw [next_stopAtLayer hA, ite_eq_right
      (@Nat.find_min P (fun _ => Classical.propDecidable _) ex k hk)]
    intro hno
    have hl := hA T k
    dsimp only at hl
    rw [hno] at hl
    have hnil : (A.explore T k).holes = [] := by simpa using hl
    exact @Nat.find_min P (fun _ => Classical.propDecidable _) ex k hk (by simp [P, hnil])
  have hex : ∃ k, B.next T (B.explore T k) = none := ⟨n, hstop⟩
  have htime : B.stopTime T = (n : WithTop ℕ) := by
    unfold stopTime firstTime
    rw [dite_eq_left hex]
    let Q (k : ℕ) := B.next T (B.explore T k) = none
    let : DecidablePred Q := fun _ => Classical.propDecidable _
    congr 1
    exact le_antisymm (@Nat.find_min' Q _ hex n hstop)
        (le_of_not_gt fun h => hcontinue _ h (@Nat.find_spec Q _ hex))
  rw [show (stopAtLayer A r).final T = B.exploreAt T (B.stopTime T) by rfl, htime, hn]
  exact he n le_rfl

end Corollary27Proof
end PlanarMapsGrowthFragmentations
