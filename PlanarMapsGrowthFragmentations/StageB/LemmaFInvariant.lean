/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFPolicy

/-!
# Invariants for the continuing-hole policy
-/

@[expose] public section

open scoped Classical List

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open WithHoles StatefulPeeling PeelingD2

/-- Each active label certifies an exposed path within its budget. -/
def Label.Certified {T : RootedMap} (H : WithHoles T) (x : T.Vertex) (depth : ℕ)
    (v : T.Vertex) : Label → Prop
  | .inactive => True
  | .low => ∃ n ≤ depth, RevealedPath H x n v
  | .high => ∃ n ≤ depth + 1, RevealedPath H x n v

/-- The policy records the labels of its continuing contour, with at least one low
vertex at the start of every step. Active labels form a cyclic arc. -/
def IntervalState.ValidAt {T : RootedMap} (s : IntervalState) (H : WithHoles T)
    (x : T.Vertex) : Prop :=
  ∃ (c : List T.Dart) (label : T.Vertex → Label),
    H.holes[s.hole]? = some c ∧ s.labels = (c.map T.origin).map label ∧
    Label.low ∈ s.labels ∧ IsActiveArc (Label.active ∘ label) (c.map T.origin) ∧
    ∀ v, Label.Certified H x s.depth v (label v)

private theorem map_update_eq_set {α β : Type*} {l : List α} (hn : l.Nodup)
    {i : ℕ} (hi : i < l.length) (f : α → β) (y : β) :
    (l.map fun v => if v = l[i] then y else f v) = (l.map f).set i y := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    rw [List.getElem_map, List.getElem_set]
    by_cases h : i = j
    · subst j
      simp
    · have hne : l[j]'(by simpa using hj) ≠ l[i] := by
        intro he
        exact h ((List.Nodup.getElem_inj_iff hn).mp he).symm
      simp [h, hne]

private theorem singleton_active_arc {α : Type*} {l : List α} (hn : l.Nodup)
    {w : α} (hw : w ∈ l) {active : α → Bool}
    (ha : ∀ v ∈ l, active v = decide (v = w)) : IsActiveArc active l := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem hw
  refine ⟨[w], after ++ before, ?_, ?_, ?_⟩
  · simpa using (List.isRotated_append (l := before) (l' := w :: after))
  · intro v hv
    have he : v = w := by simpa using hv
    subst v
    exact (ha _ (by simp)).trans (by simp)
  · intro v hv
    have hm : v ∈ before ++ w :: after := by
      rcases List.mem_append.mp hv with h | h <;> simp [h]
    have hne : v ≠ w := by
      rintro rfl
      have hh := List.nodup_append.mp hn
      rcases List.mem_append.mp hv with h | h
      · exact (List.nodup_cons.mp hh.2.1).1 h
      · exact hh.2.2 _ h _ (by simp) rfl
    simp [ha v hm, hne]

private theorem label_peel {T : RootedMap} {H : WithHoles T} {x v : T.Vertex}
    {depth : ℕ} {l : Label} (h : l.Certified H x depth v) (d : T.Dart) :
    l.Certified (H.peel d) x depth v := by
  cases l with
  | inactive => trivial
  | low =>
    obtain ⟨n, hn, hp⟩ := h
    exact ⟨n, hn, hp.peel d⟩
  | high =>
    obtain ⟨n, hn, hp⟩ := h
    exact ⟨n, hn, hp.peel d⟩

private theorem finishLayer_valid {T : RootedMap} {H : WithHoles T} {x : T.Vertex}
    {s : IntervalState} {c : List T.Dart} {f : T.Vertex → Label}
    (hc : H.holes[s.hole]? = some c) (hs : s.labels = (c.map T.origin).map f)
    (ha : IsActiveArc (Label.active ∘ f) (c.map T.origin))
    (hactive : ∃ v ∈ c.map T.origin, f v ≠ .inactive)
    (hpath : ∀ v, (f v).Certified H x s.depth v) :
    (finishLayer s).ValidAt H x := by
  by_cases hlo : Label.low ∈ s.labels
  · simpa [finishLayer, hlo] using
      (show s.ValidAt H x from ⟨c, f, hc, hs, hlo, ha, hpath⟩)
  · let f' (v : T.Vertex) := if f v = .high then Label.low else f v
    have hf' : Label.active ∘ f' = Label.active ∘ f := by
      funext v
      change (f' v).active = (f v).active
      cases h : f v <;> simp [f', h, Label.active]
      rfl
    have hlow : Label.low ∈ (c.map T.origin).map f' := by
      obtain ⟨v, hv, hl⟩ := hactive
      have hn : f v ≠ .low :=
        fun he => hlo (by rw [hs]; exact List.mem_map.mpr ⟨v, hv, he⟩)
      have hh : f v = .high := by cases h : f v <;> simp_all
      exact List.mem_map.mpr ⟨v, hv, by simp [f', hh]⟩
    rw [finishLayer, ite_eq_right hlo]
    refine ⟨c, f', hc, ?_, ?_, hf' ▸ ha, ?_⟩
    · rw [hs, List.map_map]
      rfl
    · change Label.low ∈ s.labels.map (fun x => if x = .high then .low else x)
      rw [hs, List.map_map]
      exact hlow
    · intro v
      have h := hpath v
      cases he : f v <;> simp only [f', he, Label.Certified, reduceCtorEq, ↓reduceIte] at h ⊢
      · obtain ⟨n, hn, hp⟩ := h
        exact ⟨n, by omega, hp⟩
      · exact h

private theorem retain_valid {T : Triangulation} {H : WithHoles T.toRootedMap} {x : T.Vertex}
    (hH : H.Reachable) {s : IntervalState} {c : List T.Dart} {f : T.Vertex → Label}
    (hc : H.holes[s.hole]? = some c) {w : T.Vertex} {i : ℕ}
    (hi : (c.map T.origin)[i]? = some w)
    (ha : IsActiveArc (Label.active ∘ f) (c.map T.origin))
    (hpath : ∀ v, (f v).Certified H x s.depth v)
    (hw : Label.high.Certified H x s.depth w) :
    (finishLayer {s with labels := retainOrActivate ((c.map T.origin).map f) i}).ValidAt H x := by
  unfold retainOrActivate
  split
  · rename_i h
    obtain ⟨l, hl, hla⟩ := List.any_eq_true.mp h
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
    have ha' : f v ≠ .inactive := by
      intro he
      simp [he, Label.active] at hla
    exact finishLayer_valid hc rfl ha ⟨v, hv, ha'⟩ hpath
  · rename_i h
    have hz : ((c.map T.origin).map f).any Label.active = false := Bool.eq_false_of_not_eq_true h
    have hzero (v : T.Vertex) (hv : v ∈ c.map T.origin) : f v = .inactive := by
      have hh := List.any_eq_false.mp hz (f v) (List.mem_map.mpr ⟨v, hv, rfl⟩)
      simpa [Label.active] using hh
    obtain ⟨hi', he⟩ := List.getElem?_eq_some_iff.mp hi
    let f' (v : T.Vertex) := if v = w then Label.high else f v
    obtain ⟨R, hR⟩ := reachableRegions T H hH
    have hcm := List.mem_iff_getElem?.mpr ⟨_, hc⟩
    have hn := (hR.simple c hcm).distinct_origins
    have hmap : ((c.map T.origin).map f).set i .high = (c.map T.origin).map f' := by
      rw [← map_update_eq_set hn hi', he]
    have hwm : w ∈ c.map T.origin := List.mem_iff_getElem?.mpr ⟨_, hi⟩
    refine finishLayer_valid hc hmap (singleton_active_arc hn hwm ?_) ⟨w, hwm, ?_⟩ ?_
    · intro v hv
      by_cases he' : v = w <;> simp [f', he', Label.active, hzero v hv]
    · simp [f']
    · intro v
      by_cases he' : v = w
      · subst v
        simpa [f'] using hw
      · simpa [f', he'] using hpath v

/-- Rotating the labels to the peeled dart gives the head and the ordered remainder. -/
theorem rotate_labels {T : RootedMap} {c : List T.Dart} (hs : SimpleCycle c)
    {d : T.Dart} {j : ℕ} (hj : c[j]? = some d) (f : T.Vertex → Label) :
    ((c.map T.origin).map f).rotate j =
      f (T.origin d) :: ((after d c).map T.origin).map f := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hj
  have hd := List.mem_iff_getElem?.mpr ⟨_, hj⟩
  have hidx : c.idxOf d = j := by rw [← he, hs.nodup.idxOf_getElem]
  rw [← List.map_rotate, ← List.map_rotate, ← hidx, ← cons_after hd]
  rfl

private theorem low_endpoint {T : RootedMap} {c : List T.Dart} (hs : SimpleCycle c)
    {d : T.Dart} {j : ℕ} (hj : c[j]? = some d) (f : T.Vertex → Label)
    (h : j ∈ lowEdges ((c.map T.origin).map f)) :
    f (T.origin d) = .low ∨ f (T.target d) = .low := by
  let l := (c.map T.origin).map f
  change j ∈ lowEdges l at h
  have hr : l.rotate j = f (T.origin d) :: ((after d c).map T.origin).map f :=
    rotate_labels hs hj f
  obtain ⟨hb, ha | ha⟩ := Finset.mem_filter.mp h
  · left
    have hh := congrArg List.head? hr
    rw [List.head?_rotate (Finset.mem_range.mp hb), ha] at hh
    exact (Option.some.inj hh).symm
  · right
    have hi : 0 < l.length := (Finset.mem_range.mp hb).pos
    have hh : (l.rotate (j + 1))[0]? = some (f (T.target d)) := by
      rw [← List.rotate_rotate, hr]
      simp only [List.rotate_cons_succ, List.rotate_zero]
      have ht := target_after_head hs (List.mem_iff_getElem?.mpr ⟨_, hj⟩)
      rw [← ht, ← List.headD_map (f := f)]
      cases ((after d c).map T.origin).map f <;> rfl
    rw [List.getElem?_rotate hi, Nat.zero_add, ha] at hh
    exact (Option.some.inj hh).symm

private theorem peel_at_hole {T : Triangulation} {H : WithHoles T.toRootedMap}
    (hH : H.Reachable) {i : ℕ} {c : List T.Dart} (hc : H.holes[i]? = some c)
    {d : T.Dart} (hd : d ∈ c) (cs : List (List T.Dart))
    (hcs : peelHole d (after d c) = cs) {j : ℕ} {q : List T.Dart}
    (hj : cs[j]? = some q) : (H.peel d).holes[i + j]? = some q := by
  obtain ⟨hi, hc'⟩ := List.getElem?_eq_some_iff.mp hc
  obtain ⟨R, hR⟩ := reachableRegions T H hH
  have hs : H.holes = H.holes.take i ++ c :: H.holes.drop (i + 1) := by
    rw [← hc', List.getElem_cons_drop hi, List.take_append_drop]
  rw [peel_holes_append hR hs hd, hcs, List.append_assoc]
  have htake : (H.holes.take i).length = i := by simp [hi.le]
  rw [List.getElem?_append_right (by rw [htake]; omega), htake, Nat.add_sub_cancel_left,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]
  exact hj

private theorem event_triangle {T : Triangulation} {H : WithHoles T.toRootedMap}
    (hH : H.Reachable) {c : List T.Dart} (hc : c ∈ H.holes)
    {d : T.Dart} (hd : d ∈ c) (he : event d (after d c) ≠ .close) :
    T.leftFace d ≠ T.externalFace := by
  obtain ⟨R, hR⟩ := reachableRegions T H hH
  intro h
  apply he
  have hside : d ∈ H.sides := by
    change T.leftFace d ∈ H.faces
    rw [h]
    exact (valid_of_reachable hH).external
  rw [event, ite_eq_left ((hR.close_iff_side (valid_of_reachable hH) hc hd).mpr hside)]


/-- Any low-edge choice preserves the certified contour unless the hole closes. -/
theorem advance_valid {T : Triangulation} {H : WithHoles T.toRootedMap}
    (hH : H.Reachable) {s : IntervalState} {x : T.Vertex} (hs : s.ValidAt H x)
    {c : List T.Dart} {d : T.Dart} {j : ℕ}
    (hc : H.holes[s.hole]? = some c) (hj : c[j]? = some d) (he : j ∈ lowEdges s.labels) :
    let s' := s.advance (s.hole, j) (event d (after d c))
    s'.labels = [] ∨ s'.ValidAt (H.peel d) x := by
  obtain ⟨c', f, hc', hl, hlo, ha, hp⟩ := hs
  rw [hc, Option.some_inj] at hc'
  subst c'
  have hcm := List.mem_iff_getElem?.mpr ⟨_, hc⟩
  have hd := List.mem_iff_getElem?.mpr ⟨_, hj⟩
  obtain ⟨R, hR⟩ := reachableRegions T H hH
  have hs := hR.simple c hcm
  have hrot' := hl ▸ (show ((c.map T.origin).map f).rotate j =
      f (T.origin d) :: ((after d c).map T.origin).map f from rotate_labels hs hj f)
  have he' := low_endpoint hs hj f (hl ▸ he)
  let w := T.origin (T.face (T.face d))
  let zs := (after d c).map T.origin
  let tail := zs.map f
  have hthird (hne : event d (after d c) ≠ .close) :
      Label.high.Certified (H.peel d) x s.depth w := by
    have H (v : T.Vertex) (hv : f v = .low) : ∃ n ≤ s.depth, RevealedPath H x n v := by
      simpa only [hv, Label.Certified] using hp v
    rcases he' with he' | he'
    · obtain ⟨n, hn, hpath⟩ := H _ he'
      exact ⟨n + 1, by omega, revealedPath_third_vertex (event_triangle hH hcm hd hne)
        (Or.inl hpath)⟩
    · obtain ⟨n, hn, hpath⟩ := H _ he'
      exact ⟨n + 1, by omega, revealedPath_third_vertex (event_triangle hH hcm hd hne)
        (Or.inr hpath)⟩
  have hpeel (v : T.Vertex) := label_peel (hp v) d
  dsimp only
  unfold IntervalState.advance
  change s.labels.rotate j = f (T.origin d) :: tail at hrot'
  rw [hrot']
  cases hevent : event d (after d c) with
  | close => exact Or.inl rfl
  | grow =>
    right
    obtain ⟨q, hq, hv⟩ := grow_contour hH hcm hd hevent
    have hq' := peel_at_hole hH hc hd [q] hq (j := 0) rfl
    simp only [Nat.add_zero] at hq'
    let f' (v : T.Vertex) := if v = w then Label.high else f v
    have hn : w ∉ c.map T.origin := by
      intro hw
      obtain ⟨e, he, hew⟩ := List.mem_map.mp hw
      have hnclose : after d c ≠ [T.edge d] := fun h => by simp [event, h] at hevent
      have hfresh : ¬ ∃ e ∈ d :: after d c, T.origin e = w := by
        intro h
        rw [event, ite_eq_right hnclose, ite_eq_left h] at hevent
        cases hevent
      have hx : w ∈ H.vertices :=
        hew ▸ (valid_of_reachable hH).origin_mem_vertices hcm he
      exact third_vertex_notMem_vertices hH hcm hd hnclose hfresh hx
    have hkeep (v : T.Vertex) (hv : v ∈ c.map T.origin) : f' v = f v := by
      have hn' : v ≠ w := fun hh => hn (hh ▸ hv)
      simp [f', hn']
    have hv₀ := List.mem_map_of_mem (f := T.origin) hd
    have hv₁ : T.target d ∈ c.map T.origin := by
      rw [← target_after_head hs hd]
      have he : (c.map T.origin).rotate (c.idxOf d) = T.origin d :: zs := by
        rw [← List.map_rotate, ← cons_after hd]
        rfl
      apply (List.mem_rotate (n := c.idxOf d)).mp
      change zs.headD (T.origin d) ∈ (c.map T.origin).rotate (c.idxOf d)
      rw [he]
      cases zs <;> simp
    have ha' : IsActiveArc (Label.active ∘ f') (c.map T.origin) := by
      obtain ⟨a, b, hr, h₁, h₂⟩ := ha
      refine ⟨a, b, hr, ?_, ?_⟩
      · intro v hv
        simpa [Function.comp_def, hkeep v (hr.perm.mem_iff.mpr (List.mem_append_left _ hv))]
          using h₁ v hv
      · intro v hv
        simpa [Function.comp_def, hkeep v (hr.perm.mem_iff.mpr (List.mem_append_right _ hv))]
          using h₂ v hv
    have hend : (Label.active ∘ f') (T.origin d) = true ∨
        (Label.active ∘ f') (T.target d) = true := by
      change (f' (T.origin d)).active = true ∨ (f' (T.target d)).active = true
      rw [hkeep _ hv₀, hkeep _ hv₁]
      exact he'.imp (fun h => by rw [h]; rfl) (fun h => by rw [h]; rfl)
    have hnw : (Label.active ∘ f') w = true := by simp [f', Label.active]
    have hqa := (grow_active_arc hH hcm hd hevent ha' hend hnw (hq ▸ List.mem_cons_self)).1
    have htail : zs.map f' = tail := by
      apply List.map_congr_left
      intro v hv
      apply hkeep
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
      exact List.mem_map_of_mem ((mem_cons_after_iff hd).mp (List.mem_cons_of_mem _ he))
    have hv' : q.map T.origin = T.origin d :: w :: zs := hv
    refine finishLayer_valid hq' ?_ hqa ⟨w, by rw [hv']; simp, by simp [f']⟩ ?_
    · change f (T.origin d) :: Label.high :: tail = (q.map T.origin).map f'
      rw [hv', List.map_cons, List.map_cons, htail, hkeep _ hv₀]
      simp [f']
    · intro v
      by_cases hh : v = w
      · subst v
        simpa [f'] using hthird (hevent.trans_ne (by simp))
      · simpa [f', hh] using hpeel v
  | split k =>
    right
    have hw := hthird (hevent.trans_ne (by simp))
    obtain ⟨hhead, hqs⟩ := split_ordered_vertex_lists_with_head hH hcm hd hevent
    change (zs.drop k).headD (T.origin d) = w at hhead
    change (peelHole d (after d c)).map (List.map T.origin) =
      [(zs.drop k).headD (T.origin d) :: zs.take k, T.origin d :: zs.drop k] at hqs
    rw [hhead] at hqs
    have hlen : (peelHole d (after d c)).length = 2 := by
      simpa using congrArg List.length hqs
    obtain ⟨ql, qr, hq⟩ := List.length_eq_two.mp hlen
    rw [hq] at hqs
    have hvl : ql.map T.origin = w :: zs.take k := by simpa using (List.cons.inj hqs).1
    have hvr : qr.map T.origin = T.origin d :: zs.drop k := by
      simpa using (List.cons.inj (List.cons.inj hqs).2).1
    have htail : tail.drop k = (zs.drop k).map f := by simp [tail, List.map_drop]
    have hhead' : (tail.drop k).headD (f (T.origin d)) = f w := by
      rw [htail, List.headD_map, hhead]
    change (if (tail.drop k).length ≤ k then
      finishLayer { s with
        labels := retainOrActivate ((tail.drop k).headD (f (T.origin d)) ::
          tail.take k) 0 }
      else finishLayer { s with
        hole := s.hole + 1
        labels := retainOrActivate (f (T.origin d) :: tail.drop k) 1 }).ValidAt (H.peel d) x
    split
    · have hq' := peel_at_hole hH hc hd [ql, qr] hq (j := 0) rfl
      simp only [Nat.add_zero] at hq'
      have hqa := (split_active_arc hH hcm hd hevent (child := ql) (hq ▸ by simp) ha).1
      have hcomm : (ql.map T.origin).map f = (tail.drop k).headD (f (T.origin d)) ::
          tail.take k := by rw [hvl, hhead']; simp [tail, List.map_take]
      rw [← hcomm]
      exact retain_valid (Reachable.peel H d hH ⟨c, hcm, hd⟩)
        hq' (by simp [hvl]) hqa hpeel hw
    · rename_i hne
      have hq' := peel_at_hole hH hc hd [ql, qr] hq (j := 1) rfl
      have hqa := (split_active_arc hH hcm hd hevent (child := qr) (hq ▸ by simp) ha).1
      have hcomm : (qr.map T.origin).map f = f (T.origin d) :: tail.drop k := by
        rw [hvr, htail, List.map_cons]
      have hi : (qr.map T.origin)[1]? = some w := by
        rw [hvr]
        cases hh : zs.drop k with
        | nil => simp [htail, hh] at hne
        | cons a r =>
          rw [hh] at hhead
          simpa using hhead
      rw [← hcomm]
      exact retain_valid (s := {s with hole := s.hole + 1})
        (Reachable.peel H d hH ⟨c, hcm, hd⟩) hq' hi hqa hpeel hw


/-- The starting contour certifies the specified boundary vertex at distance zero. -/
theorem initial_valid {T : Triangulation} {i : ℕ} {d : T.Dart}
    (hi : T.boundary[i]? = some d) :
    ((intervalPolicy i).initial T.perimeter).ValidAt (start T.toRootedMap) (T.origin d) := by
  let l := T.boundary.map T.origin
  let w := T.origin d
  let f (v : T.Vertex) := if v = w then Label.low else Label.inactive
  obtain ⟨R, hR⟩ := reachableRegions T _ Reachable.start
  have hn : l.Nodup := (hR.simple T.boundary (by simp [start])).distinct_origins
  have hi' : l[i]? = some w := by simp [l, hi, w]
  obtain ⟨hidx, he⟩ := List.getElem?_eq_some_iff.mp hi'
  have hmap : (List.replicate T.perimeter Label.inactive).set i .low = l.map f := by
    have hh := (map_update_eq_set hn hidx (fun _ => Label.inactive) Label.low).symm
    rw [he] at hh
    simpa only [List.map_const', List.length_map, l, length_boundary, f] using hh
  have hwm : w ∈ l := List.mem_iff_getElem?.mpr ⟨_, hi'⟩
  refine ⟨T.boundary, f, rfl, hmap, ?_, singleton_active_arc hn hwm ?_, ?_⟩
  · change Label.low ∈ (List.replicate T.perimeter Label.inactive).set i .low
    rw [hmap]
    exact List.mem_map.mpr ⟨w, hwm, by simp [f]⟩
  · intro v hv
    by_cases h : v = w <;> simp [f, h, Label.active]
  · intro v
    by_cases h : v = w
    · subst v
      have hcert : Label.low.Certified (start T.toRootedMap) w 0 w :=
        ⟨0, le_rfl, .start⟩
      simpa [f, w, intervalPolicy] using hcert
    · simp [f, h, Label.Certified]

/-- At each step of the continuing-hole run the policy is either stopped with empty
labels, or records a nonempty cyclic active arc with certified paths and a low vertex. -/
theorem interval_run_valid {T : Triangulation} {i : ℕ} {d : T.Dart}
    (hi : T.boundary[i]? = some d) (n : ℕ) :
    let run := (intervalPolicy i).run T n
    run.2.labels = [] ∨ run.2.ValidAt run.1 (T.origin d) := by
  induction n with
  | zero => exact Or.inr (initial_valid hi)
  | succ n ih =>
    cases hrun : (intervalPolicy i).run T n with
    | mk H s =>
      have hH : H.Reachable := by
        simpa only [hrun] using (intervalPolicy i).run_reachable T n
      simp only [hrun] at ih
      rcases ih with hempty | hs
      · have hnone : (intervalPolicy i).choose s (H.holes.map List.length) = none := by
          change (chooseLowEdge s.labels).map _ = none
          rw [hempty]
          simp [chooseLowEdge, lowEdges]
        rw [Policy.run, hrun]
        simpa only [hnone] using (Or.inl hempty : s.labels = [] ∨ s.ValidAt H (T.origin d))
      · have hs' := hs
        obtain ⟨c, f, hc, hl, hlo, _, _⟩ := hs'
        have hsome := chooseLowEdge_isSome (lowEdges_nonempty hlo)
        cases hsel : chooseLowEdge s.labels with
        | none => simp [hsel] at hsome
        | some j =>
          have he := (chooseLowEdge_spec hsel).1
          have hj : j < c.length := by
            have hh := Finset.mem_range.mp (Finset.mem_filter.mp he).1
            simpa only [hl, List.length_map] using hh
          have hget : atPosition H (s.hole, j) = some (c, c[j]) := by
            simp [atPosition, hc, List.getElem?_eq_getElem hj]
          rw [Policy.run, hrun]
          simpa only [hsel, Option.map_some, hget, intervalPolicy] using
            (advance_valid hH hs hc (List.getElem?_eq_getElem hj) he)


/-- Restart the active arc at one vertex of the continuing contour, using the
current depth as the common distance offset. -/
def IntervalState.restartAt (s : IntervalState) (j : ℕ) : IntervalState :=
  {s with labels := (List.replicate s.labels.length Label.inactive).set j .low}

/-- A low contour vertex can initialize a fresh singleton arc without increasing
the certified radius. -/
theorem IntervalState.ValidAt.restartAt {T : Triangulation} {H : WithHoles T.toRootedMap}
    (hH : H.Reachable) {s : IntervalState} {x : T.Vertex} {j : ℕ}
    (hs : s.ValidAt H x) (hj : s.labels[j]? = some .low) :
    (s.restartAt j).ValidAt H x := by
  obtain ⟨c, f, hc, hl, _, _, hcert⟩ := hs
  let l := c.map T.origin
  have hj' : (l.map f)[j]? = some .low := hl ▸ hj
  rw [List.getElem?_map] at hj'
  obtain ⟨v, hv, hfv⟩ := Option.map_eq_some_iff.mp hj'
  obtain ⟨hi, hvi⟩ := List.getElem?_eq_some_iff.mp hv
  have hvm : v ∈ l := List.mem_iff_getElem?.mpr ⟨j, hv⟩
  let f' (w : T.Vertex) := if w = v then Label.low else Label.inactive
  obtain ⟨A, hA⟩ := reachableRegions T H hH
  have hn : l.Nodup := (hA.simple c (List.mem_iff_getElem?.mpr ⟨_, hc⟩)).distinct_origins
  have hmap : (s.restartAt j).labels = l.map f' := by
    have he := (map_update_eq_set hn hi (fun _ => Label.inactive) Label.low).symm
    rw [hvi] at he
    simpa only [IntervalState.restartAt, hl, List.length_map, List.map_const', l, f'] using he
  refine ⟨c, f', hc, hmap, ?_, singleton_active_arc hn hvm ?_, ?_⟩
  · rw [hmap]
    exact List.mem_map.mpr ⟨v, hvm, by simp [f']⟩
  · intro w hw
    by_cases h : w = v <;> simp [f', h, Label.active]
  · intro w
    by_cases h : w = v
    · subst w
      simpa only [f', ite_eq_left rfl, IntervalState.restartAt, ← hfv] using hcert v
    · simp [f', h, Label.Certified]


end LemmaF
end PlanarMapsGrowthFragmentations
