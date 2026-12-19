/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.Resume
public import PlanarMapsGrowthFragmentations.Layers.Ball
public import PlanarMapsGrowthFragmentations.Twigs.Basic
public import PlanarMapsGrowthFragmentations.Proofs.MartingaleStopping

/-!
# The exploration after the cut and up to a prescribed level
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace Proposition15Node

open WithHoles PeelingD2 Twigs

variable {A : PeelingAlgorithm} {b : ℝ} {T : Triangulation}

/-- An active hole with a vertex below the level certifies that all faces revealed so far
are in the ball. Any hole with a vertex below the level has its right faces in the ball. -/
theorem frozen_faces (hA : A.IsLayersFrozenBelow b) (T : Triangulation) (r n : ℕ) :
    let H := A.explore T n
    ((∃ c ∈ H.holes, b ≤ c.length ∧ ∃ e ∈ c, T.height (T.origin e) < r) →
      H.faces ⊆ T.ballFaces r) ∧
    ∀ c ∈ H.holes, (∃ e ∈ c, T.height (T.origin e) < r) →
      ∀ e ∈ c, T.leftFace (T.edge e) ∈ T.ballFaces r := by
  induction n with
  | zero =>
    have h : (start T.toRootedMap).faces ⊆ T.ballFaces r := (BelowLevel.start T r).faces
    refine ⟨fun _ => h, ?_⟩
    intro c hc _ e he
    exact h ((valid_of_reachable (explore_reachable A T 0)).right_side c hc e he)
  | succ n ih =>
    cases hnext : A.next T (A.explore T n) with
    | none => simpa only [explore_succ_of_none hnext] using ih
    | some d =>
      obtain ⟨c, hc, hd⟩ := A.mem_hole _ _ _ hnext
      obtain ⟨R, hr⟩ := reachableRegions T _ (explore_reachable A T n)
      let hv := valid_of_reachable (explore_reachable A T n)
      have hs := IsLayersFrozenBelow.next_spec hA reachableRegions hnext hc hd
      have hmin := hs.2 c hc hs.1
      have hfaces (hlt : T.height (T.origin d) < r) : ((A.explore T n).peel d).faces ⊆
          T.ballFaces r :=
        Set.insert_subset (Or.inr ⟨d, rfl, hlt⟩) (ih.1 ⟨c, hc, hs.1, d, hd, hlt⟩)
      have childLow {q : List T.Dart} (hq : q ∈ ((A.explore T n).peel d).holes)
          (hq' : q ∉ (A.explore T n).holes) (hl : ∃ e ∈ q, T.height (T.origin e) < r) :
          T.height (T.origin d) < r := by
        obtain ⟨e, he, hlt⟩ := hl
        rcases (height_holes_peel hr hv hc hd hmin hq).resolve_left hq' e he with
          ⟨a, ha, ho⟩ | he'
        · exact (hmin a ha).trans_lt (ho ▸ hlt)
        · omega
      change ((∃ q ∈ (A.explore T (n + 1)).holes, b ≤ q.length ∧
        ∃ e ∈ q, T.height (T.origin e) < r) → (A.explore T (n + 1)).faces ⊆ T.ballFaces r) ∧
        ∀ q ∈ (A.explore T (n + 1)).holes, (∃ e ∈ q, T.height (T.origin e) < r) →
          ∀ e ∈ q, T.leftFace (T.edge e) ∈ T.ballFaces r
      rw [explore_succ_of_some hnext]
      constructor
      · rintro ⟨q, hq, hb, e, he, hlt⟩
        by_cases hq' : q ∈ (A.explore T n).holes
        · exact hfaces ((hs.2 q hq' hb e he).trans_lt hlt)
        · exact hfaces (childLow hq hq' ⟨e, he, hlt⟩)
      · intro q hq hl e he
        by_cases hq' : q ∈ (A.explore T n).holes
        · exact ih.2 q hq' hl e he
        · have hv' := valid_of_reachable (explore_reachable A T (n + 1))
          rw [explore_succ_of_some hnext] at hv'
          exact hfaces (childLow hq hq' hl) (hv'.right_side q hq e he)

private theorem resume_layersState (hA : A.IsLayersFrozenBelow b) (T : Triangulation)
    {k : ℕ} (hk : ∀ i < k, A.next T (A.explore T i) ≠ none) (n : ℕ) :
    LayersState ((resume A k).explore T n) := by
  apply layersState_explore_of reachableRegions
  intro i hi d hd c hc hdc
  by_cases hik : i < k
  · rw [resume_prefix A T k hik.le] at hc
    rw [resume_next_before A T hik] at hd
    have h := IsLayersFrozenBelow.next_spec hA reachableRegions hd hc hdc
    exact h.2 c hc h.1
  · have hh := explore_reachable (resume A k) T i
    obtain ⟨R, hr⟩ := reachableRegions T _ hh
    have hspec := hi.candidates_spec (b := 0) (valid_of_reachable hh) hr
    rw [resume_next A T hk (Nat.le_of_not_gt hik)] at hd
    change (layersCandidates 0 ((resume A k).explore T i)).head? = some d at hd
    rw [hd] at hspec
    exact fun e he => hspec.2.1 e (mem_activeDarts.mpr ⟨c, hc, Nat.cast_nonneg _, he⟩)

private theorem exists_resume_next (hA : A.IsLayersFrozenBelow b) {k n r : ℕ}
    (hk : ∀ i < k, A.next T (A.explore T i) ≠ none) (hn : k ≤ n)
    (hl : ¬ ∀ c ∈ ((resume A k).explore T n).holes, ∀ e ∈ c, r ≤ T.height (T.origin e)) :
    ∃ d, (resume A k).next T ((resume A k).explore T n) = some d ∧
      T.height (T.origin d) < r := by
  push Not at hl
  obtain ⟨c, hc, e, he, hlt⟩ := hl
  let B := resume A k
  have hh := explore_reachable B T n
  obtain ⟨R, hr⟩ := reachableRegions T _ hh
  have hs := (resume_layersState hA T hk n).candidates_spec (b := 0) (valid_of_reachable hh) hr
  rw [resume_next A T hk hn]
  cases hd : (layersCandidates 0 (B.explore T n)).head? with
  | none =>
    rw [hd] at hs
    have hc' : c ∈ (B.explore T n).holes.filter (fun c => (0 : ℝ) ≤ c.length) :=
      List.mem_filter.mpr ⟨hc, by simp⟩
    rw [hs] at hc'
    exact (List.not_mem_nil hc').elim
  | some d =>
    rw [hd] at hs
    exact ⟨d, hd, (hs.2.1 e (mem_activeDarts.mpr ⟨c, hc, Nat.cast_nonneg _, he⟩)).trans_lt hlt⟩

private theorem resume_exhausts (hA : A.IsLayersFrozenBelow b) {k : ℕ}
    (hk : ∀ i < k, A.next T (A.explore T i) ≠ none) [Finite T.Dart] :
    ∃ n ≥ k, ((resume A k).explore T n).holes = [] := by
  let B := resume A k
  obtain ⟨n, hn⟩ : ∃ n, B.next T (B.explore T n) = none := by
    by_contra! h
    simpa [PeelingAlgorithm.stopTime, firstTime, h] using stopTime_lt_top B T
  have he := MartingaleNode.explore_eq_of_next_none B hn (le_max_left n k)
  have hk' : k ≤ max n k := le_max_right _ _
  have hn' : B.next T (B.explore T (max n k)) = none := he.symm ▸ hn
  by_contra! hh
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (hh (max n k) hk')
  have hc' := (valid_of_reachable (explore_reachable B T (max n k))).nonempty c hc
  obtain ⟨e, he'⟩ := List.exists_mem_of_ne_nil _ hc'
  obtain ⟨d, hd, -⟩ := exists_resume_next (r := T.height (T.origin e) + 1) hA hk hk'
    (fun h => by have := h c hc e he'; omega)
  rw [hn'] at hd
  cases hd

/-- At the first level crossing after the switch, the ball faces have all been revealed.
Newly revealed faces lie in the ball, newly glued edges have a lower endpoint, and cut
holes above the level are still present. -/
theorem resume_level (hA : A.IsLayersFrozenBelow b) {k : ℕ}
    (hk : ∀ i < k, A.next T (A.explore T i) ≠ none) [Finite T.Dart] (r : ℕ) :
    let H := A.explore T k
    ∃ n ≥ k, let J := (resume A k).explore T n
      T.ballFaces r ⊆ J.faces ∧ J.faces ⊆ H.faces ∪ T.ballFaces r ∧
      (∀ d, Glued J d → Glued H d ∨
        T.height (T.origin d) < r ∨ T.height (T.target d) < r) ∧
      ∀ c ∈ H.holes, (∀ e ∈ c, r ≤ T.height (T.origin e)) → c ∈ J.holes := by
  let B := resume A k
  let H := A.explore T k
  obtain ⟨l, hl, hh⟩ := resume_exhausts hA hk
  let P (m : ℕ) := ∀ c ∈ (B.explore T (k + m)).holes, ∀ e ∈ c, r ≤ T.height (T.origin e)
  have hex : ∃ m, P m := by
    refine ⟨l - k, ?_⟩
    change ∀ c ∈ ((resume A k).explore T (k + (l - k))).holes, _
    simp [Nat.add_sub_of_le hl, hh]
  let m := Nat.find hex
  have hP : P m := Nat.find_spec hex
  have hmin (i : ℕ) (hi : i < m) : ¬ P i := Nat.find_min hex hi
  refine ⟨k + m, Nat.le_add_right _ _, ?_, ?_⟩
  · have hr' := explore_reachable B T (k + m)
    obtain ⟨R, hr⟩ := reachableRegions T _ hr'
    exact ballFaces_subset hr (valid_of_reachable hr') hP
  · clear hP
    clear_value m
    revert hmin
    induction m with
    | zero =>
      intro _
      rw [Nat.add_zero, resume_prefix A T k le_rfl]
      exact ⟨Set.subset_union_left, fun _ hg => Or.inl hg, fun _ hc _ => hc⟩
    | succ m ih =>
      intro hmin
      have hi := ih (fun i hi => hmin i (hi.trans (Nat.lt_succ_self _)))
      have hn : k ≤ k + m := Nat.le_add_right _ _
      obtain ⟨d, hd, hlt⟩ := exists_resume_next hA hk hn (hmin m (Nat.lt_succ_self _))
      obtain ⟨c, hc, hdc⟩ := B.mem_hole _ _ _ hd
      have hh' := explore_reachable B T (k + m)
      obtain ⟨R, hr⟩ := reachableRegions T _ hh'
      rw [← Nat.add_assoc, explore_succ_of_some hd]
      refine ⟨Set.insert_subset (Or.inr (Or.inr ⟨d, rfl, hlt⟩)) hi.1, ?_, ?_⟩
      · intro e he
        rcases glued_of_glued_peel hr (valid_of_reachable hh') hc hdc he with rfl | rfl | hg
        · exact Or.inr (Or.inl hlt)
        · exact Or.inr (Or.inr (by simpa only [RootedMap.target, T.edge_edge] using hlt))
        · exact hi.2.1 e hg
      · intro q hq hq'
        exact mem_holes_peel_of_notMem (hi.2.2 q hq hq')
          (fun hdq => (Nat.not_lt_of_ge (hq' d hdq)) hlt)

end Proposition15Node
end PlanarMapsGrowthFragmentations
