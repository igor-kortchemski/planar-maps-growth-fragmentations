/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.MartingaleAdapted

/-!
# Rigidity of stopped peeling histories
-/

@[expose] public section

open Set MeasureTheory
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace MartingaleNode

open PeelingD2 WithHoles Proposition3Finite

private theorem finite_sides {T : Triangulation} {H : WithHoles T.toRootedMap}
    (hH : H.Reachable) : H.sides.Finite := by
  induction hH with
  | start => exact Set.finite_of_ncard_ne_zero T.perimeter_pos.ne'
  | peel H d hH _ ih =>
    by_cases hd : d ∈ H.sides
    · rwa [sides_peel_of_side hd]
    · rw [sides_peel_of_not_side (valid_of_reachable hH) hd]
      exact ih.union (by simp)

private noncomputable def gluedCount {T : RootedMap} (H : WithHoles T) : ℤ :=
  (H.sides.ncard : ℤ) - ((H.holes.map List.length).sum : ℤ)

private theorem gluedCount_same {T U : RootedMap} {H : WithHoles T} {J : WithHoles U}
    (h : H.Same J) : gluedCount H = gluedCount J := by
  unfold gluedCount
  rw [same_perimeters h, h.choose_spec.bijOn.ncard_eq]

private theorem gluedCount_start (T : RootedMap) : gluedCount (start T) = 0 := by
  change (T.perimeter : ℤ) - ((([T.boundary].map List.length).sum : ℕ) : ℤ) = 0
  simp [length_boundary]

private theorem gluedCount_peel {T : Triangulation} {H : WithHoles T.toRootedMap}
    (hH : H.Reachable) {c : List T.Dart} (hc : c ∈ H.holes) {d : T.Dart} (hd : d ∈ c) :
    gluedCount (H.peel d) = gluedCount H + 2 := by
  obtain ⟨R, hR⟩ := reachableRegions T H hH
  obtain ⟨l, r, hholes⟩ := List.append_of_mem hc
  have hp := peel_holes_append hR hholes hd
  have hlen : (d :: after d c).length = c.length := by
    rw [cons_after hd, List.length_rotate]
  have hper := peelHole_perimeters d (after d c)
  rw [hlen] at hper
  have had := event_admissible hd
  have hclose := (event_close_iff (a := d) (l := after d c)).trans
    (after_eq_iff_mem_sides hH hc hd)
  have hs (h : d ∉ H.sides) : (H.peel d).sides.ncard = H.sides.ncard + 3 := by
    have hf : T.leftFace d ≠ T.externalFace := by
      intro he
      exact h (show T.leftFace d ∈ H.faces from he ▸ (valid_of_reachable hH).external)
    have hne := triangle_darts_ne T hf
    let s : Set T.Dart := {d, T.face d, T.face (T.face d)}
    have hcard : s.ncard = 3 := by
      simp [s, Set.ncard_insert_of_notMem, hne.1.symm, hne.2.1.symm, hne.2.2.symm]
    have hdis : Disjoint H.sides s := by
      refine Set.disjoint_left.mpr fun x hx hxs => h ?_
      change T.leftFace x ∈ H.faces at hx
      simp only [s, Set.mem_insert_iff, Set.mem_singleton_iff] at hxs
      rcases hxs with rfl | rfl | rfl
      · exact hx
      · change T.leftFace d ∈ H.faces
        simpa only [leftFace_face] using hx
      · change T.leftFace d ∈ H.faces
        simpa only [leftFace_face] using hx
    rw [sides_peel_of_not_side (valid_of_reachable hH) h,
      Set.ncard_union_eq hdis (finite_sides hH) (by simp [s]), hcard]
  unfold gluedCount
  rw [hp, hholes]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  rw [hper]
  cases he : event d (after d c) with
  | close =>
    rw [he] at had
    rw [sides_peel_of_side (hclose.mp he), had]
    simp
    omega
  | grow =>
    rw [hs (fun h => by have := hclose.mpr h; exact Event.noConfusion (he.symm.trans this))]
    simp
    omega
  | split k =>
    rw [he] at had
    rw [hs (fun h => by have := hclose.mpr h; exact Event.noConfusion (he.symm.trans this))]
    simp
    omega

/-- The exploration is constant after the algorithm returns no dart. -/
theorem explore_eq_of_next_none (A : PeelingAlgorithm) {T : Triangulation} {n m : ℕ}
    (h : A.next T (A.explore T n) = none) (hnm : n ≤ m) :
    A.explore T m = A.explore T n := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
    rw [explore_succ_of_stop A T k (ih.symm ▸ h), ih]

private theorem gluedCount_explore (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ) :
    gluedCount (A.explore T n) =
      2 * (((min (n : WithTop ℕ) (A.stopTime T)).untopD 0 : ℕ) : ℤ) := by
  classical
  by_cases h : ∃ k, A.next T (A.explore T k) = none
  · have hstop : A.stopTime T = (Nat.find h : WithTop ℕ) := by
      unfold PeelingAlgorithm.stopTime firstTime
      rw [dite_eq_left h]
      congr 2
    rw [hstop]
    change gluedCount (A.explore T n) = 2 * (min n (Nat.find h) : ℕ)
    induction n with
    | zero => simpa [PeelingAlgorithm.explore] using gluedCount_start T.toRootedMap
    | succ n ih =>
      by_cases hn : Nat.find h ≤ n
      · have he := explore_eq_of_next_none A (Nat.find_spec h) hn
        rw [explore_succ_of_stop A T n (he.symm ▸ Nat.find_spec h), ih,
          min_eq_right hn, min_eq_right (hn.trans (Nat.le_succ n))]
      · have hlt : n < Nat.find h := Nat.lt_of_not_ge hn
        have hnone := Nat.find_min h hlt
        obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp hnone
        obtain ⟨c, hc, hdc⟩ := A.mem_hole T _ _ hd
        rw [explore_succ_of_next A T n hd, gluedCount_peel (explore_reachable A T n) hc hdc,
          ih, min_eq_left hlt.le, min_eq_left hlt]
        omega
  · have hstop : A.stopTime T = ⊤ := by simp [PeelingAlgorithm.stopTime, firstTime, h]
    rw [hstop, min_eq_left le_top]
    change gluedCount (A.explore T n) = 2 * (n : ℤ)
    induction n with
    | zero => simpa [PeelingAlgorithm.explore] using gluedCount_start T.toRootedMap
    | succ n ih =>
      obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp (fun he => h ⟨n, he⟩)
      obtain ⟨c, hc, hdc⟩ := A.mem_hole T _ _ hd
      rw [explore_succ_of_next A T n hd, gluedCount_peel (explore_reachable A T n) hc hdc, ih]
      omega

/-- A state determines the number of actual peels even across explorations at different times. -/
theorem effective_time_eq (A : PeelingAlgorithm) {T U : Triangulation} {n m : ℕ}
    (h : (A.explore T n).Same (A.explore U m)) :
    min (n : WithTop ℕ) (A.stopTime T) = min (m : WithTop ℕ) (A.stopTime U) := by
  have he := gluedCount_same h
  rw [gluedCount_explore A T n, gluedCount_explore A U m] at he
  have hn : min (n : WithTop ℕ) (A.stopTime T) ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
  have hm : min (m : WithTop ℕ) (A.stopTime U) ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
  generalize min (n : WithTop ℕ) (A.stopTime T) = a at he hn ⊢
  generalize min (m : WithTop ℕ) (A.stopTime U) = b at he hm ⊢
  lift a to ℕ using hn
  lift b to ℕ using hm
  change 2 * (a : ℤ) = 2 * (b : ℤ) at he
  have hab : a = b := by omega
  exact congrArg WithTop.some hab

private theorem explore_eq_of_stopTime_le (A : PeelingAlgorithm) {T : Triangulation} {n m : ℕ}
    (hstop : A.stopTime T ≤ n) (hnm : n ≤ m) : A.explore T m = A.explore T n := by
  by_cases h : ∃ k, A.next T (A.explore T k) = none
  · have ht : A.stopTime T = (Nat.find h : WithTop ℕ) := by
      unfold PeelingAlgorithm.stopTime firstTime
      rw [dite_eq_left h]
      congr 2
    rw [ht] at hstop
    have hle : Nat.find h ≤ n := WithTop.coe_le_coe.mp
      (show WithTop.some (Nat.find h) ≤ WithTop.some n from hstop)
    rw [explore_eq_of_next_none A (Nat.find_spec h) (hle.trans hnm),
      explore_eq_of_next_none A (Nat.find_spec h) hle]
  · simp [PeelingAlgorithm.stopTime, firstTime, h] at hstop

/-- If two explorations reach the same state, the later one already has it at the earlier time. -/
theorem explore_eq_of_later_same (A : PeelingAlgorithm) {T U : Triangulation} {n m : ℕ}
    (hnm : n ≤ m) (h : (A.explore T n).Same (A.explore U m)) :
    A.explore U m = A.explore U n := by
  rcases hnm.eq_or_lt with rfl | hlt
  · rfl
  apply explore_eq_of_stopTime_le A ?_ hnm
  have he := (effective_time_eq A h).symm.trans_le (min_le_left _ _)
  exact (min_le_iff.mp he).resolve_left (not_le_of_gt (WithTop.coe_lt_coe.mpr hlt))

/-- A realized stopped history is exactly a deterministic-time class, with constant stopping time
throughout that class. -/
theorem stopped_history_eq (A : PeelingAlgorithm) {τ : Triangulation → WithTop ℕ}
    (hτ : IsStoppingTime A.filtration τ) {T₀ T : Triangulation} {k n : ℕ}
    (hT : τ T = n) (hh : (A.explore T₀ k).Same (A.explore T n)) :
    {U | τ U ≠ ⊤ ∧ (A.explore T₀ k).Same (A.exploreAt U (τ U))} =
      {U | (A.explore T n).Same (A.explore U n)} ∧
    ∀ U, (A.explore T n).Same (A.explore U n) → τ U = n := by
  have hτeq (U : Triangulation) (h : (A.explore T n).Same (A.explore U n)) : τ U = n :=
    (mem_of_history A (hτ.measurableSet_eq_of_countable n) h).mp hT
  refine ⟨?_, hτeq⟩
  ext U
  constructor
  · rintro ⟨hU, hs⟩
    lift τ U to ℕ using hU with m hm
    change (A.explore T₀ k).Same (A.explore U m) at hs
    have hTU := same_trans (valid_of_reachable (explore_reachable A T n))
      (same_symm (valid_of_reachable (explore_reachable A T₀ k))
        (valid_of_reachable (explore_reachable A T n)) hh) hs
    rcases le_total n m with hnm | hmn
    · change (A.explore T n).Same (A.explore U n)
      exact explore_eq_of_later_same A hnm hTU ▸ hTU
    have hvT := valid_of_reachable (explore_reachable A T n)
    have hvU := valid_of_reachable (explore_reachable A U m)
    have he := explore_eq_of_later_same A hmn (same_symm hvT hvU hTU)
    have hTU' : (A.explore U m).Same (A.explore T m) := he ▸ same_symm hvT hvU hTU
    have ht : τ T = m :=
      (mem_of_history A (hτ.measurableSet_eq_of_countable m) hTU').mp hm.symm
    have hnm : n = m := WithTop.coe_inj.mp (hT.symm.trans ht)
    subst m
    exact hTU
  · intro h
    change (A.explore T n).Same (A.explore U n) at h
    have he := hτeq U h
    exact ⟨he.trans_ne WithTop.coe_ne_top, by
      rw [he]
      change (A.explore T₀ k).Same (A.explore U n)
      exact same_trans (valid_of_reachable (explore_reachable A T₀ k)) hh h⟩

end MartingaleNode
end PlanarMapsGrowthFragmentations
