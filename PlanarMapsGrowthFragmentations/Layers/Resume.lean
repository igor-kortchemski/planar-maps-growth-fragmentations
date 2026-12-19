/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.Algorithm
public import PlanarMapsGrowthFragmentations.Layers.Theta
public import PlanarMapsGrowthFragmentations.Peeling.ReachableRegions

/-!
# Switching from a frozen peeling to ordinary peeling by layers
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace Proposition15Node

open WithHoles PeelingD2

private theorem finite_sides {T : Triangulation} {H : WithHoles T.toRootedMap}
    (hH : H.Reachable) : H.sides.Finite := by
  induction hH with
  | start => exact Set.finite_of_ncard_ne_zero T.perimeter_pos.ne'
  | peel H d hH _ ih =>
    by_cases hd : d ∈ H.sides
    · rwa [sides_peel_of_side hd]
    · rw [sides_peel_of_not_side (valid_of_reachable hH) hd]
      exact ih.union (by simp)

/-- The number of oriented darts of glued edges in a peeling state. -/
noncomputable def gluedDarts {T : RootedMap} (H : WithHoles T) : ℕ :=
  {d | Glued H d}.ncard

private theorem glued_symm {T : RootedMap} {H : WithHoles T} {d : T.Dart} (h : Glued H d) :
    Glued H (T.edge d) := by
  simpa only [Glued, T.edge_edge] using And.intro h.2.1
    (And.intro h.1 (And.intro h.2.2.2 h.2.2.1))

private theorem gluedDarts_iso {T U : RootedMap} {H : WithHoles T} {J : WithHoles U}
    (hv : Valid H) {f : T.Dart → U.Dart} (hf : IsIso f H J) :
    gluedDarts H = gluedDarts J := by
  have he {d : T.Dart} (hd : d ∈ H.sides) : Glued J (f d) ↔ Glued H d := by
    have hedge : across f (T.edge d) = U.edge (f d) := by simp [across, T.edge_edge]
    have hn' : ¬ OnHole J (U.edge (f d)) ↔ ¬ OnHole H (T.edge d) := by
      rw [← hedge, onHole_across_iff hf hv (by simpa only [T.edge_edge] using hd)]
    have hedge' (hn : ¬ OnHole H (T.edge d)) : f (T.edge d) = U.edge (f d) :=
      hf.edge _ hd fun c hc he => hn ⟨c, hc, he⟩
    constructor
    · intro hg
      have hn := hn'.mp hg.2.2.2
      have hs : T.edge d ∈ H.sides := by
        by_contra hns
        obtain ⟨c, hc, he⟩ := hv.frontier (T.edge d) (by rwa [T.edge_edge]) hns
        exact hn ⟨c, hc, he⟩
      have ha : across f d = f d := by rw [across, hedge' hn, U.edge_edge]
      exact ⟨hd, hs, fun h => hg.2.2.1 (ha ▸ (onHole_across_iff hf hv hs).mpr h), hn⟩
    · intro hg
      have ha : across f d = f d := by
        rw [across, hedge' hg.2.2.2, U.edge_edge]
      refine ⟨hf.bijOn.mapsTo hd, ?_, ?_, hn'.mpr hg.2.2.2⟩
      · rw [← hedge' hg.2.2.2]
        exact hf.bijOn.mapsTo hg.2.1
      · rw [← ha, onHole_across_iff hf hv hg.2.1]
        exact hg.2.2.1
  apply Set.BijOn.ncard_eq (f := f)
  refine ⟨fun d hd => (he hd.1).mpr hd, hf.bijOn.injOn.mono (fun _ hd => hd.1), ?_⟩
  intro d hd
  obtain ⟨e, he', rfl⟩ := hf.bijOn.surjOn hd.1
  exact ⟨e, (he he').mp hd, rfl⟩

private theorem gluedDarts_start (T : Triangulation) : gluedDarts (start T.toRootedMap) = 0 := by
  have he : {d | Glued (start T.toRootedMap) d} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (not_glued_start T)
  simp [gluedDarts, he]

private theorem gluedDarts_peel {T : Triangulation} {H : WithHoles T.toRootedMap}
    (hH : H.Reachable) {c : List T.Dart} (hc : c ∈ H.holes) {d : T.Dart} (hd : d ∈ c) :
    gluedDarts (H.peel d) = gluedDarts H + 2 := by
  obtain ⟨R, hr⟩ := reachableRegions T _ hH
  let hv := valid_of_reachable hH
  have he : {e | Glued (H.peel d) e} = {e | Glued H e} ∪ {d, T.edge d} := by
    ext e
    change Glued (H.peel d) e ↔ Glued H e ∨ e = d ∨ e = T.edge d
    constructor
    · intro hg
      rcases glued_of_glued_peel hr hv hc hd hg with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
    · rintro (hg | rfl | rfl)
      · exact hg.peel hr hv
      · exact glued_peeled hr hv hc hd
      · exact glued_symm (glued_peeled hr hv hc hd)
  have hdis : Disjoint {e | Glued H e} ({d, T.edge d} : Set T.Dart) := by
    apply Set.disjoint_left.mpr
    intro e hg he'
    rcases (show e = d ∨ e = T.edge d from he') with rfl | rfl
    · exact hg.2.2.1 ⟨c, hc, hd⟩
    · exact (glued_symm hg).2.2.1 ⟨c, hc, by simpa only [T.edge_edge] using hd⟩
  unfold gluedDarts
  rw [he, Set.ncard_union_eq hdis ((finite_sides hH).subset (fun _ hg => hg.1)) (by simp)]
  have hne : d ≠ T.edge d := (T.edge_ne d).symm
  simp [Set.ncard_insert_of_notMem, hne]

/-- At the given peeling count, switch to ordinary peeling by layers. -/
noncomputable def resume (A : PeelingAlgorithm) (k : ℕ) : PeelingAlgorithm where
  next T h := if gluedDarts h < 2 * k then A.next T h
    else (layersAlgorithm reachableRegions 0).next T h
  mem_hole T h d hd := by
    split at hd
    · exact A.mem_hole T h d hd
    · exact (layersAlgorithm reachableRegions 0).mem_hole T h d hd
  next_eq T U h j f hh hj hf := by
    rw [← gluedDarts_iso (valid_of_reachable hh) hf]
    split_ifs
    · exact A.next_eq T U h j f hh hj hf
    · exact (layersAlgorithm reachableRegions 0).next_eq T U h j f hh hj hf

private theorem gluedDarts_explore_le (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ) :
    gluedDarts (A.explore T n) ≤ 2 * n := by
  induction n with
  | zero => simp [PeelingAlgorithm.explore, gluedDarts_start]
  | succ n ih =>
    cases h : A.next T (A.explore T n) with
    | none => rw [explore_succ_of_none h]; omega
    | some d =>
      obtain ⟨c, hc, hd⟩ := A.mem_hole _ _ _ h
      rw [explore_succ_of_some h, gluedDarts_peel (explore_reachable A T n) hc hd]
      omega

/-- Switching at peeling count k preserves the history through time k. -/
theorem resume_prefix (A : PeelingAlgorithm) (T : Triangulation) (k : ℕ) {n : ℕ}
    (hn : n ≤ k) : (resume A k).explore T n = A.explore T n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [PeelingAlgorithm.explore, PeelingAlgorithm.explore, ih (by omega)]
    have h := gluedDarts_explore_le A T n
    have hlt : gluedDarts (A.explore T n) < 2 * k := by omega
    simp [resume, hlt]

/-- Before the switching count, the next dart is the original algorithm's choice. -/
theorem resume_next_before (A : PeelingAlgorithm) (T : Triangulation) {k n : ℕ} (hn : n < k) :
    (resume A k).next T ((resume A k).explore T n) = A.next T (A.explore T n) := by
  rw [resume_prefix A T k hn.le]
  have h := gluedDarts_explore_le A T n
  have hlt : gluedDarts (A.explore T n) < 2 * k := by omega
  simp [resume, hlt]

private theorem gluedDarts_explore_ge (A : PeelingAlgorithm) (T : Triangulation) {k : ℕ}
    (hk : ∀ i < k, A.next T (A.explore T i) ≠ none) :
    2 * k ≤ gluedDarts (A.explore T k) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp (hk k (Nat.lt_succ_self _))
    obtain ⟨c, hc, hdc⟩ := A.mem_hole _ _ _ hd
    rw [explore_succ_of_some hd, gluedDarts_peel (explore_reachable A T k) hc hdc]
    have h := ih (fun i hi => hk i (by omega))
    omega

private theorem gluedDarts_explore_mono (A : PeelingAlgorithm) (T : Triangulation) :
    Monotone (fun n => gluedDarts (A.explore T n)) := by
  apply monotone_nat_of_le_succ
  intro n
  cases h : A.next T (A.explore T n) with
  | none => rw [explore_succ_of_none h]
  | some d =>
    obtain ⟨c, hc, hd⟩ := A.mem_hole _ _ _ h
    rw [explore_succ_of_some h, gluedDarts_peel (explore_reachable A T n) hc hd]
    omega

/-- Once the frozen peeling reaches count k, every later choice is by ordinary layers. -/
theorem resume_next (A : PeelingAlgorithm) (T : Triangulation) {k n : ℕ}
    (hk : ∀ i < k, A.next T (A.explore T i) ≠ none) (hn : k ≤ n) :
    let B := resume A k
    B.next T (B.explore T n) = (layersAlgorithm reachableRegions 0).next T (B.explore T n) := by
  have h₀ := gluedDarts_explore_ge A T hk
  have h₁ := gluedDarts_explore_mono (resume A k) T hn
  change gluedDarts ((resume A k).explore T k) ≤ gluedDarts ((resume A k).explore T n) at h₁
  rw [resume_prefix A T k le_rfl] at h₁
  have h₂ := h₀.trans h₁
  change (if gluedDarts ((resume A k).explore T n) < 2 * k then _ else _) = _
  rw [ite_eq_right (not_lt_of_ge h₂)]

end Proposition15Node
end PlanarMapsGrowthFragmentations
