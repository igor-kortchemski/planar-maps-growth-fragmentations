/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Peeling.RigidityStep

/-!
# Rigidity of the history of a peeling exploration

An isomorphism at a later time restricts to the earlier states, determines the choices made
by the algorithm and identifies the events at matched choices.
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace PeelingD2

open WithHoles

variable {T U : RootedMap} {h : WithHoles T} {j : WithHoles U}

private theorem edge_contour (x : T.Dart) :
    T.edge (T.vertex.symm (T.edge x)) = T.face.symm (T.edge x) := by
  simp [RootedMap.face, ← Equiv.symm_apply_eq, T.edge_edge]

private theorem leftFace_face_symm (x : T.Dart) : T.leftFace (T.face.symm x) = T.leftFace x := by
  simpa only [Equiv.apply_symm_apply] using (leftFace_face (T.face.symm x)).symm

private theorem contour_external (n : ℕ) :
    T.leftFace (T.edge ((fun x => T.vertex.symm (T.edge x))^[n] T.root)) = T.externalFace := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', edge_contour, leftFace_face_symm, ih]

private theorem contour_across {f : T.Dart → U.Dart} (hf : IsIso f h j) (hv : Valid h)
    (n : ℕ) :
    across f ((fun x => T.vertex.symm (T.edge x))^[n] T.root) =
      (fun x => U.vertex.symm (U.edge x))^[n] U.root := by
  induction n with
  | zero =>
    change U.edge (f (T.edge T.root)) = U.root
    rw [hf.root, U.edge_edge]
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    rw [← ih]
    let x := (fun x => T.vertex.symm (T.edge x))^[n] T.root
    change across f (T.vertex.symm (T.edge x)) =
      U.vertex.symm (U.edge (across f x))
    apply U.edge.injective
    rw [edge_contour, across, U.edge_edge, edge_contour]
    rw [show U.edge (across f x) = f (T.edge x) from U.edge_edge _]
    apply U.face.injective
    rw [Equiv.apply_symm_apply, ← hf.face, Equiv.apply_symm_apply]
    change T.leftFace (T.face.symm (T.edge x)) ∈ h.faces
    rw [leftFace_face_symm, contour_external n]
    exact hv.external

private theorem isIso_start_of_isIso (hp : 0 < T.perimeter) (hp' : 0 < U.perimeter)
    {f : T.Dart → U.Dart} (hf : IsIso f h j) (hv : Valid h) (hj : Valid j)
    {R} (hr : IsRegions h R) : IsIso f (start T) (start U) := by
  have hext := fun x hx => isIso_external_iff hp hp' hf hv hj hr (x := x) hx
  have hs : (start T).sides ⊆ h.sides := by
    intro x hx
    change T.leftFace x ∈ ({T.externalFace} : Set T.Face) at hx
    change T.leftFace x ∈ h.faces
    rw [Set.mem_singleton_iff.mp hx]
    exact hv.external
  have hs' : (start U).sides ⊆ j.sides := by
    intro x hx
    change U.leftFace x ∈ ({U.externalFace} : Set U.Face) at hx
    change U.leftFace x ∈ j.faces
    rw [Set.mem_singleton_iff.mp hx]
    exact hj.external
  have hb : Set.BijOn f (start T).sides (start U).sides := by
    refine ⟨?_, hf.bijOn.injOn.mono hs, ?_⟩
    · intro x hx
      exact Set.mem_singleton_iff.mpr ((hext x (hs hx)).mp (Set.mem_singleton_iff.mp hx))
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := hf.bijOn.surjOn (hs' hy)
      exact ⟨x, Set.mem_singleton_iff.mpr ((hext x hx).mpr (Set.mem_singleton_iff.mp hy)), rfl⟩
  have hper : T.perimeter = U.perimeter := by
    change (start T).sides.ncard = (start U).sides.ncard
    exact hb.ncard_eq
  refine ⟨hb, hf.root, fun x hx => hf.face _ (hs hx), ?_, ?_⟩
  · intro x hx hn
    exact False.elim (hn _ (by simp [start]) ((boundary_mem hp _).mpr
      (by simpa only [T.edge_edge] using (Set.mem_singleton_iff.mp hx))))
  · suffices hh : T.boundary.map (across f) = U.boundary by
      simp only [start, List.map_cons, List.map_nil, hh]
    apply List.ext_getElem
    · simpa only [RootedMap.boundary, List.length_map, List.length_iterate] using hper
    · intro n hn hn'
      simp only [RootedMap.boundary, List.getElem_map, List.getElem_iterate]
      exact contour_across hf hv n

/-- Revealed sides grow throughout the exploration. -/
theorem explore_sides_mono (A : PeelingAlgorithm) (T₀ : Triangulation) :
    Monotone (fun i => (A.explore T₀ i).sides) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [PeelingAlgorithm.explore]
  split
  · exact sides_subset_peel _ _
  · exact Set.Subset.rfl

/-- A glued edge stays glued at all later exploration times. -/
theorem explore_glued_mono (hR : ReachableRegions) (A : PeelingAlgorithm)
    (T₀ : Triangulation) (d : T₀.Dart) : Monotone (fun i => Glued (A.explore T₀ i) d) := by
  apply monotone_nat_of_le_succ
  intro i hg
  rw [PeelingAlgorithm.explore]
  split
  · obtain ⟨R, hr⟩ := hR T₀ _ (explore_reachable A T₀ i)
    exact hg.peel hr (valid_of_reachable (explore_reachable A T₀ i))
  · exact hg

private theorem map_takeWhile_of {α β : Type*} (f : α → β) (p : α → Bool) (q : β → Bool)
    (l : List α) (he : ∀ x ∈ l, p x = q (f x)) :
    (l.takeWhile p).map f = (l.map f).takeWhile q := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hx := he x (by simp)
    have hl := ih (fun a ha => he a (List.mem_cons_of_mem _ ha))
    simp only [List.takeWhile_cons, List.map_cons, ← hx]
    cases p x <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.map_nil,
      List.map_cons, hl]

private theorem event_of_vertex_tests {f : T.Dart → U.Dart} (hf : IsIso f h j)
    (hv : Valid h) {c : List T.Dart} (hc : c ∈ h.holes) {d : T.Dart} (hd : d ∈ c)
    (hclose : after d c = [T.edge d] ↔ after (across f d) (c.map (across f)) =
      [U.edge (across f d)])
    (htest : ∀ e ∈ c, T.origin e = T.origin (T.face (T.face d)) ↔
      U.origin (across f e) = U.origin (U.face (U.face (across f d)))) :
    event d (after d c) = event (across f d) (after (across f d) (c.map (across f))) := by
  let d' := across f d
  let l := after d c
  let l' := after d' (c.map (across f))
  have hl : l' = l.map (across f) := after_map_across hf hv hc hd
  change event d l = event d' l'
  change l = [T.edge d] ↔ l' = [U.edge d'] at hclose
  by_cases hh : l = [T.edge d]
  · exact (event_close_iff.mpr hh).trans (event_close_iff.mpr (hclose.mp hh)).symm
  have hh' := fun he => hh (hclose.mpr he)
  let p (e : T.Dart) := T.origin e = T.origin (T.face (T.face d))
  let q (e : U.Dart) := U.origin e = U.origin (U.face (U.face d'))
  have hex : (∃ e ∈ d :: l, p e) ↔ ∃ e ∈ d' :: l', q e := by
    rw [hl, ← List.map_cons]
    constructor
    · rintro ⟨e, he, hp⟩
      exact ⟨across f e, List.mem_map_of_mem he, (htest _ ((mem_cons_after_iff hd).mp he)).mp hp⟩
    · rintro ⟨_, he, hq⟩
      obtain ⟨e, hem, hei⟩ := List.mem_map.mp he
      exact ⟨e, hem, (htest _ ((mem_cons_after_iff hd).mp hem)).mpr (hei.symm ▸ hq)⟩
  by_cases hs : ∃ e ∈ d :: l, p e
  · have hs' := hex.mp hs
    have hm := map_takeWhile_of (across f) (fun e => decide (¬ p e))
      (fun e => decide (¬ q e)) l (fun e he =>
        decide_eq_decide.mpr (htest e ((mem_cons_after_iff hd).mp (List.mem_cons_of_mem _ he))).not)
    have hlen := congrArg List.length hm
    rw [List.length_map, ← hl] at hlen
    unfold event
    rw [ite_eq_right hh, ite_eq_right hh', ite_eq_left hs, ite_eq_left hs']
    exact congrArg Event.split hlen
  · have hs' := fun he => hs (hex.mpr he)
    unfold event
    rw [ite_eq_right hh, ite_eq_right hh', ite_eq_right hs, ite_eq_right hs']

/-- The event at a pair of matched darts can be recovered using a common later isomorphism. -/
theorem event_eq_of_later_iso {k : WithHoles T} {l : WithHoles U}
    {f : T.Dart → U.Dart} (hf : IsIso f h j) (hf' : IsIso f k l)
    (hv : Valid h) (hj : Valid j) (hk : Valid k) (hl : Valid l)
    {R R' S S'} (hr : IsRegions h R) (hr' : IsRegions j R')
    (hs : IsRegions k S) (hs' : IsRegions l S')
    {c : List T.Dart} (hc : c ∈ h.holes) {d : T.Dart} (hd : d ∈ c)
    (hsub : (h.peel d).sides ⊆ k.sides) (hfd : f d = across f d) :
    event d (after d c) = event (across f d) (after (across f d) (c.map (across f))) := by
  have hds := hsub (mem_sides_peel.mpr (Or.inl rfl))
  have hsubOld : h.sides ⊆ k.sides := (sides_subset_peel h d).trans hsub
  apply event_of_vertex_tests hf hv hc hd
  · rw [hr.close_iff_side hv hc hd,
      hr'.close_iff_side hj (mapped_hole_mem hf hc) (List.mem_map_of_mem hd), ← hfd]
    refine ⟨fun hm => hf.bijOn.mapsTo hm, fun hm => ?_⟩
    obtain ⟨a, ha, he⟩ := hf.bijOn.surjOn hm
    exact hf'.bijOn.injOn (hsubOld ha) hds he ▸ ha
  · intro e he
    have hright := hv.right_side _ hc _ he
    have hve : T.vertex e ∈ (h.peel d).sides := sides_subset_peel h d
      (vertex_eq_face_edge e ▸ face_mem_sides.mpr hright)
    have hb := (hf'.face _ (face_mem_sides.mpr hds)).trans
      (congrArg U.face ((hf'.face _ hds).trans (congrArg U.face hfd)))
    rw [← origin_vertex_step e, origin_across_eq hf hright, ← hb]
    exact isIso_origin_eq_iff hf' hk hl hs hs' (hsub hve)
      (face_mem_sides.mpr (face_mem_sides.mpr hds))

/-- The same dart map witnessing isomorphism at time `n` witnesses it at every earlier time. -/
theorem explore_isIso_of_le (hR : ReachableRegions) (A : PeelingAlgorithm)
    {T₀ U₀ : Triangulation} {n i : ℕ} (hi : i ≤ n) {f : T₀.Dart → U₀.Dart}
    (hf : IsIso f (A.explore T₀ n) (A.explore U₀ n)) :
    IsIso f (A.explore T₀ i) (A.explore U₀ i) := by
  have hn := explore_reachable A T₀ n
  have hn' := explore_reachable A U₀ n
  obtain ⟨S, hS⟩ := hR T₀ _ hn
  obtain ⟨S', hS'⟩ := hR U₀ _ hn'
  induction i with
  | zero =>
    exact isIso_start_of_isIso T₀.perimeter_pos U₀.perimeter_pos hf
      (valid_of_reachable hn) (valid_of_reachable hn') hS
  | succ i ih =>
    have hil := Nat.le_of_succ_le hi
    have hfi := ih hil
    let H := A.explore T₀ i
    let J := A.explore U₀ i
    have hH := explore_reachable A T₀ i
    have hJ := explore_reachable A U₀ i
    have hnext := A.next_eq T₀ U₀ H J f hH hJ hfi
    change IsIso f (A.explore T₀ (i + 1)) (A.explore U₀ (i + 1))
    rw [PeelingAlgorithm.explore, PeelingAlgorithm.explore]
    change IsIso f (match A.next T₀ H with | some d => H.peel d | none => H)
      (match A.next U₀ J with | some d => J.peel d | none => J)
    rw [hnext]
    cases hchoice : A.next T₀ H with
    | none => exact hfi
    | some d =>
      change IsIso f (H.peel d) (J.peel (across f d))
      obtain ⟨c, hc, hd⟩ := A.mem_hole T₀ H d hchoice
      obtain ⟨R, hr⟩ := hR T₀ _ hH
      obtain ⟨R', hr'⟩ := hR U₀ _ hJ
      have hv := valid_of_reachable hH
      have hj := valid_of_reachable hJ
      have hiPeel : A.explore T₀ (i + 1) = H.peel d := by
        rw [PeelingAlgorithm.explore]
        change (match A.next T₀ H with | some d => H.peel d | none => H) = H.peel d
        rw [hchoice]
      have hsub : (H.peel d).sides ⊆ (A.explore T₀ n).sides :=
        hiPeel ▸ explore_sides_mono A T₀ hi
      have hg0 : Glued (A.explore T₀ (i + 1)) d := by
        rw [hiPeel]
        exact glued_peeled hr hv hc hd
      have hg := explore_glued_mono hR A T₀ d hi hg0
      have hfd : f d = across f d := by
        rw [across, hf.edge _ hg.1 (fun q hq he => hg.2.2.2 ⟨q, hq, he⟩), U₀.edge_edge]
      have he := event_eq_of_later_iso hfi hf hv hj (valid_of_reachable hn)
        (valid_of_reachable hn') hr hr' hS hS' hc hd hsub hfd
      exact isIso_peel_of_agree hr hr' hv hj hfi hc hd (fun _ _ => rfl) hfd
        (fun a ha => hf.face a (hsub ha)) he

/-- The state at time `n` up to isomorphism determines all earlier states. -/
theorem explore_same_of_le (hR : ReachableRegions) (A : PeelingAlgorithm)
    {T₀ U₀ : Triangulation} {n : ℕ} (hs : (A.explore T₀ n).Same (A.explore U₀ n)) :
    ∀ i ≤ n, (A.explore T₀ i).Same (A.explore U₀ i) := by
  obtain ⟨f, hf⟩ := hs
  exact fun _ hi => ⟨f, explore_isIso_of_le hR A hi hf⟩

/-- The choices at earlier times correspond under the isomorphism of the later states. -/
theorem explore_next_eq_of_le (hR : ReachableRegions) (A : PeelingAlgorithm)
    {T₀ U₀ : Triangulation} {n i : ℕ} (hi : i ≤ n) {f : T₀.Dart → U₀.Dart}
    (hf : IsIso f (A.explore T₀ n) (A.explore U₀ n)) :
    A.next U₀ (A.explore U₀ i) = (A.next T₀ (A.explore T₀ i)).map (across f) :=
  A.next_eq T₀ U₀ _ _ f (explore_reachable A T₀ i) (explore_reachable A U₀ i)
    (explore_isIso_of_le hR A hi hf)

/-- A successor state is determined up to isomorphism by the current state and a matching event,
with stopping treated as an outcome of the algorithm. -/
theorem explore_succ_same_iff (hR : ReachableRegions) (A : PeelingAlgorithm)
    (T₀ U₀ : Triangulation) (n : ℕ) :
    (A.explore T₀ (n + 1)).Same (A.explore U₀ (n + 1)) ↔
      ∃ f, IsIso f (A.explore T₀ n) (A.explore U₀ n) ∧
        ((A.next T₀ (A.explore T₀ n) = none ∧ A.next U₀ (A.explore U₀ n) = none) ∨
          ∃ (d : T₀.Dart) (c : List T₀.Dart),
            A.next T₀ (A.explore T₀ n) = some d ∧
              A.next U₀ (A.explore U₀ n) = some (across f d) ∧
              c ∈ (A.explore T₀ n).holes ∧ d ∈ c ∧
              event d (after d c) =
                event (across f d) (after (across f d) (c.map (across f)))) := by
  let H := A.explore T₀ n
  let J := A.explore U₀ n
  have hH := explore_reachable A T₀ n
  have hJ := explore_reachable A U₀ n
  constructor
  · intro ⟨f, hf⟩
    have hfi := explore_isIso_of_le hR A (Nat.le_succ n) hf
    have hn := A.next_eq T₀ U₀ H J f hH hJ hfi
    refine ⟨f, hfi, ?_⟩
    rcases hx : A.next T₀ H with _ | d
    · exact Or.inl ⟨rfl, hn.trans (by rw [hx]; rfl)⟩
    · have hy : A.next U₀ J = some (across f d) := hn.trans (by rw [hx]; rfl)
      obtain ⟨c, hc, hd⟩ := A.mem_hole T₀ H d hx
      refine Or.inr ⟨d, c, rfl, hy, hc, hd, (same_peel_iff_event hR hH hJ hfi hc hd).mp ?_⟩
      have hh : (A.explore T₀ (n + 1)).Same (A.explore U₀ (n + 1)) := ⟨f, hf⟩
      rw [PeelingAlgorithm.explore, PeelingAlgorithm.explore] at hh
      change (match A.next T₀ H with | some e => H.peel e | none => H).Same
        (match A.next U₀ J with | some e => J.peel e | none => J) at hh
      rwa [hx, hy] at hh
  · intro ⟨f, hf, he⟩
    rw [PeelingAlgorithm.explore, PeelingAlgorithm.explore]
    change (match A.next T₀ H with | some d => H.peel d | none => H).Same
      (match A.next U₀ J with | some d => J.peel d | none => J)
    rcases he with ⟨hx, hy⟩ | ⟨d, c, hx, hy, hc, hd, he⟩
    · rw [hx, hy]
      exact ⟨f, hf⟩
    · rw [hx, hy]
      exact (same_peel_iff_event hR hH hJ hf hc hd).mpr he

end PeelingD2
end PlanarMapsGrowthFragmentations
