/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.CostHeight
public import PlanarMapsGrowthFragmentations.Layers.HeightDriftArithmetic
public import PlanarMapsGrowthFragmentations.Layers.HeightDriftWords
public import PlanarMapsGrowthFragmentations.Peeling.ReachableRegions
public import PlanarMapsGrowthFragmentations.Twigs.Minima

/-!
# Boundary heights after a peel

We retain the cyclic order of the heights to distinguish the two orientations of a split
in Lemma 13.
-/

@[expose] public section

open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace Lemma13Geometry

open WithHoles PeelingD2 Twigs

/-- The vertex heights in the order of the darts of the boundary. -/
noncomputable def heights {T : RootedMap} (c : List T.Dart) : List ℕ :=
  c.map fun e => T.height (T.origin e)

variable {T : Triangulation} {c q : List T.Dart} {d : T.Dart}

/-- The heights read from a chosen dart form a cyclic rotation of the original word. -/
theorem rotated_heights (hd : d ∈ c) :
    List.IsRotated (heights c) (heights (d :: after d c)) := by
  refine ⟨c.idxOf d, ?_⟩
  rw [cons_after hd, heights, heights, List.map_rotate]

/-- At a creation, the original cyclic word of heights gains a single vertex of height `h+1`,
where `h` is the minimum on the peeled cycle. -/
theorem grow_heights {s : WithHoles T.toRootedMap} (hs : s.Reachable) (hc : c ∈ s.holes)
    (hd : d ∈ c) (hm : ∀ e ∈ c, T.height (T.origin d) ≤ T.height (T.origin e))
    (hg : event d (after d c) = .grow) (hq : q ∈ peelHole d (after d c)) :
    heights q = T.height (T.origin d) :: (T.height (T.origin d) + 1) :: heights (after d c) := by
  have hn : after d c ≠ [T.edge d] := by
    intro he
    simp [event, he] at hg
  have hnew : ¬∃ e ∈ d :: after d c, T.origin e = T.origin (T.face (T.face d)) := by
    intro he
    rw [event, ite_eq_right hn, ite_eq_left he] at hg
    cases hg
  have hside : d ∉ s.sides := fun he => hn ((after_eq_iff_mem_sides hs hc hd).mpr he)
  obtain ⟨R, hR⟩ := reachableRegions T s hs
  have hv := valid_of_reachable hs
  have hf := leftFace_ne_external_of_not_side hv hside
  have ht : T.height (T.origin (T.face (T.face d))) = T.height (T.origin d) + 1 := by
    rcases third_vertex_height hR hv hc hd hside hm with ⟨e, he, ho⟩ | he
    · exact (hnew ⟨e, (mem_cons_after_iff hd).mpr he, ho⟩).elim
    · exact he
  have he : T.origin (T.edge (T.face d)) = T.origin (T.face (T.face d)) :=
    (origin_face_eq_target (T.face d)).symm
  have hb : T.origin (T.edge (T.face (T.face d))) = T.origin d := target_third hf
  obtain rfl : q = T.edge (T.face (T.face d)) :: T.edge (T.face d) :: after d c := by
    rw [peelHole, ite_eq_right hn, ite_eq_right hnew] at hq
    exact List.mem_singleton.mp hq
  simp [heights, he, hb, ht]

private def vertexWord {α : Type*} (label : T.Vertex → α) (c : List T.Dart) : List α :=
  c.map fun d => label (T.origin d)

private theorem split_labels {α : Type*} (label : T.Vertex → α) {s : WithHoles T.toRootedMap}
    (hs : s.Reachable) (hc : c ∈ s.holes) (hd : d ∈ c) {k : ℕ}
    (hk : event d (after d c) = .split k) :
    ∃ q₁ q₂, peelHole d (after d c) = [q₁, q₂] ∧
      List.IsRotated (((vertexWord label (after d c)) ++ [label (T.origin d)]).take (k + 1))
        (vertexWord label q₁) ∧
      vertexWord label q₂ = label (T.origin d) :: (vertexWord label (after d c)).drop k := by
  have hn : after d c ≠ [T.edge d] := by
    intro he
    simp [event, he] at hk
  let v := T.origin (T.face (T.face d))
  let P : T.Dart → Bool := fun e => decide (T.origin e ≠ v)
  let l := after d c
  have hex : ∃ e ∈ d :: l, T.origin e = v := by
    by_contra he
    rw [event, ite_eq_right hn, ite_eq_right he] at hk
    cases hk
  have hlen : (l.takeWhile P).length = k := by
    rw [event, ite_eq_right hn, ite_eq_left hex] at hk
    exact Event.split.inj hk
  have hside : d ∉ s.sides := fun he => hn ((after_eq_iff_mem_sides hs hc hd).mpr he)
  have hf := leftFace_ne_external_of_not_side (valid_of_reachable hs) hside
  have ha : T.origin (T.edge (T.face d)) = v := (origin_face_eq_target (T.face d)).symm
  have hb : T.origin (T.edge (T.face (T.face d))) = T.origin d := target_third hf
  refine ⟨T.edge (T.face d) :: l.takeWhile P, T.edge (T.face (T.face d)) :: l.dropWhile P,
    ?_, ?_, ?_⟩
  · rw [peelHole, ite_eq_right hn, ite_eq_left hex]
  · have hp : l.takeWhile P ++ l.dropWhile P = l := List.takeWhile_append_dropWhile
    cases ht : l.dropWhile P with
    | nil =>
      have hv : T.origin d = v := by
        obtain ⟨e, he, he'⟩ := hex
        rcases List.mem_cons.mp he with rfl | he
        · exact he'
        · have := List.dropWhile_eq_nil_iff.mp ht e he
          simp [P, he'] at this
      have hl : l.takeWhile P = l := by simpa [ht] using hp
      have hlen' : l.length = k := hl ▸ hlen
      have hsize : (vertexWord label l ++ [label (T.origin d)]).length = k + 1 := by
        simp [vertexWord, hlen']
      change List.IsRotated ((vertexWord label l ++ [_]).take (k + 1)) _
      rw [← hsize, List.take_length]
      simpa [vertexWord, hl, ha, hv] using
        (List.isRotated_concat (label (T.origin d)) (vertexWord label l))
    | cons x xs =>
      have hx : T.origin x = v := by
        have hpos : 0 < (l.dropWhile P).length := by simp [ht]
        have hfail := List.dropWhile_get_zero_not (p := P) l hpos
        have hget : (l.dropWhile P)[0] = x := List.getElem_of_eq ht hpos
        simp only [List.get_eq_getElem, hget] at hfail
        simpa [P] using hfail
      have hword : vertexWord label l =
          vertexWord label (l.takeWhile P) ++ label (T.origin x) :: vertexWord label xs := by
        simpa only [vertexWord, ht, List.map_append, List.map_cons] using
          congrArg (fun w => vertexWord label w) hp.symm
      have hpre : (vertexWord label (l.takeWhile P)).length = k := by simpa [vertexWord] using hlen
      change List.IsRotated ((vertexWord label l ++ [_]).take (k + 1)) _
      rw [hword, List.append_assoc, ← hpre, List.take_append, Nat.add_sub_cancel_left]
      rw [List.take_of_length_le (by omega)]
      simp only [List.cons_append, List.take_succ_cons, List.take_zero]
      simpa [vertexWord, ha, hx] using
        List.isRotated_concat (label (T.origin x)) (vertexWord label (l.takeWhile P))
  · have hdrop : l.dropWhile P = l.drop k := by
      have hp : l.takeWhile P ++ l.dropWhile P = l := List.takeWhile_append_dropWhile
      calc
        l.dropWhile P = (l.takeWhile P ++ l.dropWhile P).drop k := by
          rw [← hlen, List.drop_append_length]
        _ = l.drop k := congrArg (List.drop k) hp
    simp [vertexWord, hb, hdrop, l]

/-- The two children of an ordered split retain arcs of old boundary vertices. The first is a
cyclic rotation of the prefix after the peeled dart, with wraparound. The second keeps the
peeled origin and the complementary suffix. -/
theorem split_origins {s : WithHoles T.toRootedMap} (hs : s.Reachable)
    (hc : c ∈ s.holes) (hd : d ∈ c) {k : ℕ}
    (hk : event d (after d c) = .split k) :
    ∃ q₁ q₂, peelHole d (after d c) = [q₁, q₂] ∧
      List.IsRotated ((((after d c).map T.origin) ++ [T.origin d]).take (k + 1))
        (q₁.map T.origin) ∧
      q₂.map T.origin = T.origin d :: ((after d c).map T.origin).drop k := by
  simpa only [vertexWord, id_eq] using split_labels id hs hc hd hk

/-- At a split, the first child has the cyclic word of the first `k+1` heights after the peeled
dart, with wraparound. The second keeps the peeled origin followed by the remaining suffix. -/
theorem split_heights {s : WithHoles T.toRootedMap} (hs : s.Reachable)
    (hc : c ∈ s.holes) (hd : d ∈ c) {k : ℕ}
    (hk : event d (after d c) = .split k) :
    ∃ q₁ q₂, peelHole d (after d c) = [q₁, q₂] ∧
      List.IsRotated (((heights (after d c)) ++ [T.height (T.origin d)]).take (k + 1))
        (heights q₁) ∧
      heights q₂ = T.height (T.origin d) :: (heights (after d c)).drop k := by
  simpa only [vertexWord, heights] using split_labels T.height hs hc hd hk

private theorem walk_nil_eq {u v : T.Vertex} (hw : Walk u [] v) : u = v := by
  cases hw
  rfl

private theorem heights_walk_eq_replicate {u v : T.Vertex} {l : List T.Dart} {h : ℕ}
    (hw : Walk u l v) (hu : T.height u = h)
    (hstep : ∀ e ∈ l, T.height (T.origin e) = h → T.height (T.target e) = h) :
    heights l = List.replicate l.length h := by
  induction hw with
  | nil => rfl
  | cons e hw ih =>
    have ht := hstep e (by simp) hu
    change T.height (T.origin e) :: heights _ = _
    rw [hu, List.length_cons, List.replicate_succ, ih ht]
    exact fun a ha => hstep a (List.mem_cons_of_mem _ ha)

/-- At the peeled dart of a two-arc boundary, the remaining word starts with all the high vertices
and ends with the remaining low vertices. In the homogeneous case the high arc is empty. -/
theorem after_heights {A : PeelingAlgorithm} (hA : A.IsLayers) {n : ℕ}
    (hc : c ∈ (A.explore T n).holes) (hd : d ∈ c)
    (hn : A.next T (A.explore T n) = some d) (hw : TwoArcs (heights c)) :
    ∃ j r : ℕ, heights (after d c) =
      List.replicate j (T.height (T.origin d) + 1) ++ List.replicate r (T.height (T.origin d)) := by
  have hh := explore_reachable A T n
  obtain ⟨R, hR⟩ := reachableRegions T _ hh
  have hs := hR.simple c hc
  have hwalk := hs.walk_after hd
  have hrule := hA T n
  simp only [hn] at hrule
  rcases hrule.2.2 with ht | ⟨ht, hno⟩
  · have hrot := hw.rotate (rotated_heights hd)
    cases hl : after d c with
    | nil =>
      rw [hl] at hwalk
      rw [walk_nil_eq hwalk] at ht
      omega
    | cons e l =>
      rw [hl] at hwalk
      obtain ⟨he, -⟩ := walk_cons_parts hwalk
      rw [he] at ht
      rw [hl] at hrot
      change TwoArcs (T.height (T.origin d) :: T.height (T.origin e) :: heights l) at hrot
      rw [ht] at hrot
      obtain ⟨j, r, hr⟩ := hrot.align
      refine ⟨j + 1, r, ?_⟩
      change T.height (T.origin e) :: heights l = _
      rw [ht, hr, List.replicate_succ, List.cons_append]
  · have hmin (e : T.Dart) (he : e ∈ c) := lowest_of_next reachableRegions hA hn hc he
    have hstep : ∀ e ∈ after d c, T.height (T.origin e) = T.height (T.origin d) →
        T.height (T.target e) = T.height (T.origin d) := by
      intro e he heh
      have hec := (mem_cons_after_iff hd).mp (List.mem_cons_of_mem _ he)
      have hnext : T.origin (c.formPerm e) = T.target e := hs.origin_formPerm hec
      have hnextMem := List.formPerm_apply_mem_of_mem hec
      have hl := (layersState_explore reachableRegions hA T n).height_hole hc hd
        hmin hnextMem
      have han : e ∈ ((A.explore T n).holes.filter fun a => (0 : ℝ) ≤ a.length).flatten :=
        List.mem_flatten.mpr ⟨c, List.mem_filter.mpr ⟨hc, by simp⟩, hec⟩
      rw [hnext] at hl
      exact hl.resolve_right (hno e han heh)
    exact ⟨0, (after d c).length, by simpa using heights_walk_eq_replicate hwalk ht hstep⟩

/-- All boundary height words in a peeling by layers have one arc at each level. -/
theorem twoArcs_explore {A : PeelingAlgorithm} (hA : A.IsLayers) (T : Triangulation) (n : ℕ)
    {c : List T.Dart} (hc : c ∈ (A.explore T n).holes) : TwoArcs (heights c) := by
  induction n generalizing c with
  | zero =>
    have he : c = T.boundary := List.mem_singleton.mp hc
    subst c
    refine ⟨0, 0, T.boundary.length, ?_⟩
    simp only [List.replicate_zero, List.nil_append]
    refine ⟨0, ?_⟩
    rw [List.rotate_zero, eq_comm, List.eq_replicate_iff]
    exact ⟨by simp [heights], by
      simpa only [heights, List.forall_mem_map] using fun e he =>
        height_boundary T.perimeter_pos (d := e) he⟩
  | succ n ih =>
    cases hn : A.next T (A.explore T n) with
    | none => exact ih (by rwa [explore_succ_of_none hn] at hc)
    | some d =>
      rw [explore_succ_of_some hn] at hc
      rcases mem_holes_peel_cases hc with ⟨hc, -⟩ | ⟨p, hp, hd, hc⟩
      · exact ih hc
      obtain ⟨j, r, hw⟩ := after_heights hA hp hd hn (ih hp)
      have hh := explore_reachable A T n
      cases he : event d (after d p) with
      | close =>
        have hclose : after d p = [T.edge d] := by
          unfold event at he
          split at he
          · assumption
          · split at he <;> cases he
        simp [peelHole, hclose] at hc
      | grow =>
        rw [grow_heights hh hp hd (fun _ ha => lowest_of_next reachableRegions hA hn hp ha)
          he hc, hw]
        exact twoArcs_grow _ _ _
      | split k =>
        obtain ⟨q₁, q₂, hq, h₁, h₂⟩ := split_heights hh hp hd he
        rw [hq] at hc
        rcases List.mem_cons.mp hc with rfl | hc
        · apply TwoArcs.rotate _ h₁
          rw [hw, List.append_assoc, ← List.replicate_succ']
          exact twoArcs_take _ _ _ _
        · obtain rfl := List.mem_singleton.mp hc
          rw [h₂, hw]
          exact twoArcs_cons_drop _ _ _ _

/-- The two-arc description at a peeled dart holds throughout the exploration. -/
theorem after_heights_of_isLayers {A : PeelingAlgorithm} (hA : A.IsLayers) {n : ℕ}
    (hc : c ∈ (A.explore T n).holes) (hd : d ∈ c)
    (hn : A.next T (A.explore T n) = some d) :
    ∃ j r : ℕ, heights (after d c) =
      List.replicate j (T.height (T.origin d) + 1) ++ List.replicate r (T.height (T.origin d)) :=
  after_heights hA hc hd hn (twoArcs_explore hA T n hc)

end Lemma13Geometry
end PlanarMapsGrowthFragmentations
