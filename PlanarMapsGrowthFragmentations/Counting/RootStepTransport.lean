/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Counting.RootStepSplit

/-!
# Transport of root peeling through rooted dart isomorphisms
-/

@[expose] public section

open PercolationLooptrees.Peeling

namespace PlanarMapsGrowthFragmentations
namespace RootStep

open PeelingD2 Counting

variable {T U : RootedMap}

/-- A rooted dart isomorphism maps the entire boundary list in order. -/
theorem map_boundary (e : MapIso T U) : T.boundary.map e.darts = U.boundary := by
  have hstep (d : T.Dart) :
      e.darts (T.vertex.symm (T.edge d)) = U.vertex.symm (U.edge (e.darts d)) := by
    apply (Equiv.eq_symm_apply _).mpr
    rw [← e.vertex, Equiv.apply_symm_apply, e.edge]
  have h (n : ℕ) (d : T.Dart) :
      (List.iterate (fun x => T.vertex.symm (T.edge x)) d n).map e.darts =
        List.iterate (fun x => U.vertex.symm (U.edge x)) (e.darts d) n := by
    induction n generalizing d with
    | zero => rfl
    | succ n ih =>
      change e.darts d :: (List.iterate _ (T.vertex.symm (T.edge d)) n).map e.darts =
        e.darts d :: List.iterate _ (U.vertex.symm (U.edge (e.darts d))) n
      rw [ih, hstep]
  rw [RootedMap.boundary, RootedMap.boundary, h, e.perimeter, e.root]

/-- The order of the remaining arc after removing the root is preserved. -/
theorem map_after_root {s t : Triangulation} (e : MapIso s.toRootedMap t.toRootedMap) :
    (WithHoles.after s.root s.boundary).map e.darts =
      WithHoles.after t.root t.boundary := by
  have h := map_boundary e
  rw [boundary_eq_root_cons s, boundary_eq_root_cons t, List.map_cons, e.root] at h
  exact (List.cons.inj h).2

/-- A dart isomorphism maps the ordered output contours of a peel. -/
theorem map_peelHole (e : MapIso T U) (d : T.Dart) (l : List T.Dart) :
    (WithHoles.peelHole d l).map (List.map e.darts) =
      WithHoles.peelHole (e.darts d) (l.map e.darts) := by
  classical
  let b := T.face (T.face d)
  let b' := U.face (U.face (e.darts d))
  have hb : e.darts b = b' := (e.face _).trans (congrArg U.face (e.face d))
  have ho (x : T.Dart) : T.origin x = T.origin b ↔ U.origin (e.darts x) = U.origin b' := by
    rw [← hb, ← e.vertices_origin, ← e.vertices_origin, e.vertices.apply_eq_iff_eq]
  have hclose : l = [T.edge d] ↔ l.map e.darts = [U.edge (e.darts d)] := by
    rw [← e.edge]
    exact (List.map_injective_iff.mpr e.darts.injective).eq_iff.symm
  have hsplit : (∃ x ∈ d :: l, T.origin x = T.origin b) ↔
      (∃ x ∈ e.darts d :: l.map e.darts, U.origin x = U.origin b') := by
    change _ ↔ ∃ x ∈ (d :: l).map e.darts, U.origin x = U.origin b'
    simp only [List.mem_map]
    exact ⟨fun ⟨x, hx, h⟩ => ⟨_, ⟨x, hx, rfl⟩, (ho x).mp h⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, h⟩ => ⟨x, hx, (ho x).mpr h⟩⟩
  have ht (x : T.Dart) :
      decide (U.origin (e.darts x) ≠ U.origin b') = decide (T.origin x ≠ T.origin b) := by
    exact decide_eq_decide.mpr (ho x).not.symm
  have htest := funext ht
  dsimp only [b, b'] at htest
  unfold WithHoles.peelHole
  change (if l = [T.edge d] then [] else
    if ∃ x ∈ d :: l, T.origin x = T.origin b then _ else _).map _ =
      if l.map e.darts = [U.edge (e.darts d)] then [] else
        if ∃ x ∈ e.darts d :: l.map e.darts, U.origin x = U.origin b' then _ else _
  by_cases hc : l = [T.edge d]
  · rw [ite_eq_left hc, ite_eq_left (hclose.mp hc)]
    rfl
  · rw [ite_eq_right hc, ite_eq_right (hclose.not.mp hc)]
    by_cases hs : ∃ x ∈ d :: l, T.origin x = T.origin b
    · rw [ite_eq_left hs, ite_eq_left (hsplit.mp hs)]
      simp only [List.map_cons, List.map_nil, List.takeWhile_map, List.dropWhile_map,
        Function.comp_def, e.edge, e.face]
      rw [htest]
    · rw [ite_eq_right hs, ite_eq_right (hsplit.not.mp hs)]
      simp only [List.map_cons, List.map_nil, e.edge, e.face]

/-- The initial root event and the ordered contours are invariant under rooted isomorphism. -/
theorem map_root_peel {s t : Triangulation} (e : MapIso s.toRootedMap t.toRootedMap) :
    event s.root (WithHoles.after s.root s.boundary) =
      event t.root (WithHoles.after t.root t.boundary) ∧
    (((WithHoles.start s.toRootedMap).peel s.root).holes).map (List.map e.darts) =
      ((WithHoles.start t.toRootedMap).peel t.root).holes := by
  have h := map_peelHole e s.root (WithHoles.after s.root s.boundary)
  rw [e.root, map_after_root e] at h
  constructor
  · apply (peelHole_perimeters_eq_iff
      (hlen := by rw [← map_after_root e, List.length_map])).mp
    rw [← h, List.map_map]
    simp only [Function.comp_def, List.length_map]
  · simpa only [peel_start_holes_root] using h

/-- The assumed uniqueness of a filling up to rooted isomorphism. -/
def FillingUnique : Prop :=
  ∀ (T : RootedMap) (c : List T.Dart) (t t' : Triangulation),
    T.IsFilling c t → (T.IsFilling c t' ↔ Triangulation.Iso t t')

/-- The root exhibits a growth event with the specified filling. -/
def GrowsTo (U t : Triangulation) : Prop :=
  event U.root (WithHoles.after U.root U.boundary) = .grow ∧
    ∃ c, ((WithHoles.start U.toRootedMap).peel U.root).holes = [c] ∧
      U.toRootedMap.IsFilling c t

/-- The root splits into two ordered holes with the specified fillings. -/
def SplitsTo (U : Triangulation) (j : ℕ) (s t : Triangulation) : Prop :=
  event U.root (WithHoles.after U.root U.boundary) = .split j ∧
    ∃ c₁ c₂, ((WithHoles.start U.toRootedMap).peel U.root).holes = [c₁, c₂] ∧
      U.toRootedMap.IsFilling c₁ s ∧ U.toRootedMap.IsFilling c₂ t

/-- Any rooted copy of an insertion grows the original input as a filling. -/
theorem growsTo_of_iso_insert {U t : Triangulation} [Finite U.Dart] [Fintype t.Dart]
    [DecidableEq t.Dart] (hp : 2 ≤ t.perimeter) (h : (insertTriangle t hp).Iso U) :
    GrowsTo U t := by
  obtain ⟨e⟩ := iso_mapIso h
  obtain ⟨hev, hh⟩ := map_root_peel e
  let g : t.Dart → (insertTriangle t hp).Dart := Sum.inl
  have hc : ((WithHoles.start (insertTriangle t hp).toRootedMap).peel
      (insertTriangle t hp).root).holes = [t.boundary.map g] := insertTriangle_contour t hp
  rw [hc, List.map_cons, List.map_nil, List.map_map] at hh
  refine ⟨hev ▸ insertTriangle_event t hp, _, hh.symm, ?_⟩
  refine isFilling_of_embedding (g := e.darts ∘ Sum.inl)
    (e.darts.injective.comp Sum.inl_injective) rfl (fun d => e.edge (Sum.inl d)) ?_
  intro d hd
  have hface : g (t.face d) = (insertTriangle t hp).face (g d) :=
    (insert_face_of_internal (fun h => hd ((carrier_external _ _).mp h))).symm
  exact (congrArg e.darts hface).trans (e.face _)

/-- Any rooted copy of a split construction has the two given ordered fillings. -/
theorem splitsTo_of_iso_split {U s t : Triangulation} [Finite U.Dart] [Fintype s.Dart]
    [Fintype t.Dart] [DecidableEq s.Dart] [DecidableEq t.Dart]
    (h : (splitTriangle s t).Iso U) : SplitsTo U (s.perimeter - 1) s t := by
  obtain ⟨e⟩ := iso_mapIso h
  obtain ⟨hev, hh⟩ := map_root_peel e
  obtain ⟨hEv, hholes⟩ := splitTriangle_contours s t
  rw [hholes, List.map_cons, List.map_cons, List.map_nil, List.map_map, List.map_map] at hh
  refine ⟨hev ▸ hEv, _, _, hh.symm, ?_, ?_⟩
  · refine isFilling_of_embedding (g := e.darts ∘ (Sum.inl ∘ Sum.inr))
      (e.darts.injective.comp (Sum.inl_injective.comp Sum.inr_injective)) rfl
      (fun d => e.edge (Sum.inl (Sum.inr d))) ?_
    intro d hd
    have hn : ¬ (carrier s.toRootedMap).IsExt d := fun h => hd ((carrier_external _ _).mp h)
    have hng : ¬ (glue (carrier t.toRootedMap) (carrier s.toRootedMap)).IsExt (Sum.inr d) := by
      rw [glue_isExt]
      simpa using hn
    have hface := (insert_face_of_internal hng).trans (congrArg Sum.inl (glue_face_right hn))
    exact (congrArg e.darts hface).symm.trans (e.face _)
  · refine isFilling_of_embedding (g := e.darts ∘ (Sum.inl ∘ Sum.inl))
      (e.darts.injective.comp (Sum.inl_injective.comp Sum.inl_injective)) rfl
      (fun d => e.edge (Sum.inl (Sum.inl d))) ?_
    intro d hd
    have hn : ¬ (carrier t.toRootedMap).IsExt d := fun h => hd ((carrier_external _ _).mp h)
    have hng : ¬ (glue (carrier t.toRootedMap) (carrier s.toRootedMap)).IsExt (Sum.inl d) := by
      rw [glue_isExt]
      simpa using hn
    have hface := (insert_face_of_internal hng).trans (congrArg Sum.inl (glue_face_left hn))
    exact (congrArg e.darts hface).symm.trans (e.face _)

end RootStep
end PlanarMapsGrowthFragmentations
