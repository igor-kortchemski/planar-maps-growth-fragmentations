/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Counting.RootStepGrow
public import PlanarMapsGrowthFragmentations.Counting.RootStepClose

/-!
# Gluing the ordered pieces of a split
-/

@[expose] public section

open Set Equiv.Perm PercolationLooptrees.Peeling

namespace PlanarMapsGrowthFragmentations
namespace RootStep

open PeelingD2

variable {D E : Type} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]
variable {M : AMap D} {N : AMap E}

/-- Gluing identifies the two pinch vertices and preserves vertex incidence within each side. -/
theorem glue_vertex_left {x y : D} :
    (glue M N).vertex.SameCycle (Sum.inl x) (Sum.inl y) ↔ M.vertex.SameCycle x y := by
  rw [glue_vertex_sameCycle, glueG2_def]
  simp [sumCongr_sameCycle_inl, sumCongr_sameCycle_inr]
  exact fun hx hy => hx.symm.trans hy

/-- Gluing preserves vertex incidence within the right carrier. -/
theorem glue_vertex_right {x y : E} :
    (glue M N).vertex.SameCycle (Sum.inr x) (Sum.inr y) ↔ N.vertex.SameCycle x y := by
  rw [glue_vertex_sameCycle, glueG2_def]
  simp [sumCongr_sameCycle_inl, sumCongr_sameCycle_inr]
  exact fun hx hy => hx.symm.trans hy

omit [Fintype D] [Fintype E] in
/-- Gluing preserves the face rotation on the left internal faces. -/
theorem glue_face_left {d : D} (hd : ¬ M.IsExt d) :
    (glue M N).face (Sum.inl d) = Sum.inl (M.face d) := by
  have hn : M.face d ≠ M.t2 := fun h =>
    hd ((M.isExt_face_iff _).mp (h ▸ M.isExt_t2))
  rw [glue_face, glueG2_def]
  exact Equiv.swap_apply_of_ne_of_ne (by simpa using hn) (by simp)

omit [Fintype D] [Fintype E] in
/-- Gluing preserves the face rotation on the right internal faces. -/
theorem glue_face_right {d : E} (hd : ¬ N.IsExt d) :
    (glue M N).face (Sum.inr d) = Sum.inr (N.face d) := by
  have hn : N.face d ≠ N.face N.t2 := N.face.injective.ne
    (fun h => hd (h ▸ N.isExt_t2))
  rw [glue_face, glueG2_def]
  change Equiv.swap (Sum.inl M.t2) (Sum.inr (N.face N.t2)) (Sum.inr (N.face d)) = _
  exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hn)

/-- Glue two triangulations and insert the triangle between their root edges.
The first argument fills the first hole in the order of the project peeling operation. -/
def splitTriangle (s t : Triangulation) [Fintype s.Dart] [Fintype t.Dart] [DecidableEq s.Dart]
    [DecidableEq t.Dart] : Triangulation :=
  let M := carrier t.toRootedMap
  let N := carrier s.toRootedMap
  let P := glue M N
  have hs : N.Simple := (carrier_simple _).mpr s.simple
  have ht : M.Simple := (carrier_simple _).mpr t.simple
  realize (ins P) (ins_valid (glue_valid M N (carrier_valid t) (carrier_valid s)) (glue_t12 M N))
    ((ins_simple_iff (glue_t12 M N)).mpr (glue_simple_cond _ _ ht hs))
    ((ins_tri_iff (glue_t12 M N)).mpr
      (glue_tri _ _ ((carrier_tri _).mpr t.triangle) ((carrier_tri _).mpr s.triangle)))

/-- The perimeter of the parent is one less than the sum of the two perimeters.
Its inner vertices are counted by the sum of the two filling volumes. -/
theorem splitTriangle_size (s t : Triangulation) [Fintype s.Dart] [Fintype t.Dart]
    [DecidableEq s.Dart] [DecidableEq t.Dart] :
    (splitTriangle s t).perimeter + 1 = s.perimeter + t.perimeter ∧
      (splitTriangle s t).innerVertices = s.innerVertices + t.innerVertices := by
  let M := carrier t.toRootedMap
  let N := carrier s.toRootedMap
  let P := glue M N
  have hs : N.Simple := (carrier_simple _).mpr s.simple
  have ht : M.Simple := (carrier_simple _).mpr t.simple
  have hS : (ins P).Simple :=
    (ins_simple_iff (glue_t12 M N)).mpr (glue_simple_cond _ _ ht hs)
  rw [← carrier_perim (splitTriangle s t).toRootedMap,
    ← carrier_inner (splitTriangle s t).toRootedMap, ← carrier_perim t.toRootedMap,
    ← carrier_perim s.toRootedMap, ← carrier_inner t.toRootedMap, ← carrier_inner s.toRootedMap]
  change (ins P).perim + 1 = N.perim + M.perim ∧ (ins P).inner = N.inner + M.inner
  have hp := (ins_perim (glue_t12 M N)).trans (glue_perim M N)
  change (ins P).perim + 1 = M.perim + N.perim at hp
  have hv := glue_card_vertex M N
  rw [← ins_card_vertex (M := P), (ins P).card_vertex_eq hS, M.card_vertex_eq ht,
    N.card_vertex_eq hs] at hv
  omega

private theorem origin_face (U : RootedMap) (d : U.Dart) :
    U.origin (U.face d) = U.target d :=
  Quotient.sound (sc_step _ _).symm

private theorem root_not_mem_after (t : Triangulation) :
    t.root ∉ WithHoles.after t.root t.boundary := by
  have hn := boundary_nodup t.perimeter_pos
  rw [boundary_eq_root_cons] at hn
  exact (List.nodup_cons.mp hn).1

/-- The first hole is the boundary of the first input, of perimeter equal to its split parameter
plus one. The second hole is the boundary of the second input. -/
theorem splitTriangle_contours (s t : Triangulation) [Fintype s.Dart] [Fintype t.Dart]
    [DecidableEq s.Dart] [DecidableEq t.Dart] :
    let U := splitTriangle s t
    let gs : s.Dart → U.Dart := Sum.inl ∘ Sum.inr
    let gt : t.Dart → U.Dart := Sum.inl ∘ Sum.inl
    event U.root (WithHoles.after U.root U.boundary) = .split (s.perimeter - 1) ∧
    ((WithHoles.start U.toRootedMap).peel U.root).holes =
      [s.boundary.map gs, t.boundary.map gt] := by
  classical
  let M := carrier t.toRootedMap
  let N := carrier s.toRootedMap
  let P := glue M N
  let U := splitTriangle s t
  let gs : s.Dart → U.Dart := Sum.inl ∘ Sum.inr
  let gt : t.Dart → U.Dart := Sum.inl ∘ Sum.inl
  let vs : s.Vertex → U.Vertex := Quotient.map gs fun _ _ h =>
    (ins_vertex_inl _ _).mpr (glue_vertex_right.mpr h)
  let vt : t.Vertex → U.Vertex := Quotient.map gt fun _ _ h =>
    (ins_vertex_inl _ _).mpr (glue_vertex_left.mpr h)
  have hos (d : s.Dart) : vs (s.origin d) = U.origin (gs d) := rfl
  have hot (d : t.Dart) : vt (t.origin d) = U.origin (gt d) := rfl
  have hes (d : s.Dart) : gs (s.edge d) = U.edge (gs d) := rfl
  have het (d : t.Dart) : gt (t.edge d) = U.edge (gt d) := rfl
  have h12 := glue_t12 M N
  have ha : U.face U.root = gs N.t2 := (insFace_rI P).trans (congrArg Sum.inl (glue_t1 M N))
  have hb : U.face (U.face U.root) = gt M.t2 := ins_vertex_triangle h12
  have hlast : U.face (gt M.t2) = U.root := insFace_t2 P
  let L := (WithHoles.after s.root s.boundary).map gs
  let R := (WithHoles.after t.root t.boundary).map gt
  let m := WithHoles.after U.root U.boundary
  have hpinch : U.origin (gs s.root) = U.origin (gt M.t2) := by
    have h := (ins_vertex_inl (M := P) _ _).mpr (glue_join M N).symm
    have hh : U.origin (gs (N.face N.t2)) = U.origin (gt M.t2) :=
      Quotient.sound h
    have hh' : s.origin (N.face N.t2) = s.origin s.root := by
      change s.origin (s.face (s.edge s.root)) = _
      rw [origin_face, RootedMap.target, s.edge_edge]
    rw [← hos, hh', hos] at hh
    exact hh
  have hL : Walk (U.target U.root) L (U.origin (gt M.t2)) := by
    have h := map_walk hos hes ((simpleCycle_boundary s).walk_after (root_mem_boundary s))
    rw [RootedMap.target, hos, hos] at h
    change Walk (U.origin (gs N.t2)) L (U.origin (gs s.root)) at h
    rw [← ha, origin_face, hpinch] at h
    exact h
  have hR : Walk (U.origin (gt M.t2)) R (U.origin U.root) := by
    have h := map_walk hot het ((simpleCycle_boundary t).walk_after (root_mem_boundary t))
    rw [RootedMap.target, hot, hot] at h
    have he : gt t.root = U.edge (gt M.t2) := by rw [← het]; exact congrArg gt (t.edge_edge _).symm
    rw [he, ← RootedMap.target, ← origin_face U.toRootedMap (gt M.t2), hlast] at h
    exact h
  have hmem {d : t.Dart ⊕ s.Dart} (hd : P.IsExt (P.edge d))
      (h1 : P.edge d ≠ P.t1) (h2 : P.edge d ≠ P.t2) : Sum.inl d ∈ U.boundary := by
    apply (boundary_mem U.perimeter_pos _).mpr
    apply (carrier_external U.toRootedMap _).mp
    exact (ins_isExt h12 _).mpr (Or.inr ⟨P.edge d, rfl, hd, h1, h2⟩)
  have hArc : L ++ R = m := by
    apply walk_eq_of_subset (simpleCycle_boundary U) (append_walk hL hR)
      ((simpleCycle_boundary U).walk_after (root_mem_boundary U))
    · intro d hd
      rcases List.mem_append.mp hd with hd | hd
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
        have hxs := (mem_cons_after_iff (root_mem_boundary s)).mp (List.mem_cons_of_mem _ hx)
        refine hmem ((glue_isExt M N _).mpr (Or.inr ⟨_, rfl, ?_⟩)) ?_ ?_
        · exact (carrier_external _ _).mpr ((boundary_mem s.perimeter_pos _).mp hxs)
        · rw [glue_t1]
          intro h
          have he : x = s.root := s.edge.injective (Sum.inr_injective h)
          exact root_not_mem_after s (he ▸ hx)
        · exact Sum.inr_ne_inl
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
        have hxt := (mem_cons_after_iff (root_mem_boundary t)).mp (List.mem_cons_of_mem _ hx)
        refine hmem ((glue_isExt M N _).mpr (Or.inl ⟨_, rfl, ?_⟩)) ?_ ?_
        · exact (carrier_external _ _).mpr ((boundary_mem t.perimeter_pos _).mp hxt)
        · rw [glue_t1]
          exact Sum.inl_ne_inr
        · intro h
          have he : x = t.root := t.edge.injective (Sum.inl_injective h)
          exact root_not_mem_after t (he ▸ hx)
    · intro d hd
      exact (mem_cons_after_iff (root_mem_boundary U)).mp (List.mem_cons_of_mem _ hd)
    · have hsize := (splitTriangle_size s t).1
      have hm := after_root_length U
      have hs := after_root_length s
      have ht := after_root_length t
      simp only [List.length_append, L, R, List.length_map]
      change U.perimeter + 1 = s.perimeter + t.perimeter at hsize
      omega
  let test (d : U.Dart) := decide (U.origin d ≠ U.origin (gt M.t2))
  have hpos : ∀ d ∈ L, test d := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
    apply decide_eq_true
    intro h
    have h' : U.origin (gs x) = U.origin (gs s.root) := h.trans hpinch.symm
    have hq : s.vertex.SameCycle x s.root := glue_vertex_right.mp
      ((ins_vertex_inl (M := P) _ _).mp (Quotient.exact h'))
    have hx' := (mem_cons_after_iff (root_mem_boundary s)).mp (List.mem_cons_of_mem _ hx)
    have hEq := (simpleCycle_boundary s).origin_injOn hx' (root_mem_boundary s)
      (Quotient.sound hq)
    exact root_not_mem_after s (hEq ▸ hx)
  have ⟨hvertex, htaken⟩ :
      (∃ d ∈ U.root :: m, U.origin d = U.origin (gt M.t2)) ∧ R.takeWhile test = [] := by
    cases hr : R with
    | nil =>
      rw [hr] at hR
      have hnil {x y : U.Vertex} (h : Walk x [] y) : x = y := by cases h; rfl
      exact ⟨⟨U.root, List.mem_cons_self, (hnil hR).symm⟩, rfl⟩
    | cons d r =>
      have he := (walk_cons_parts (hr ▸ hR)).1.symm
      have hdm : d ∈ m := by rw [← hArc, hr]; simp
      exact ⟨⟨d, List.mem_cons_of_mem _ hdm, he⟩, by simp [test, he]⟩
  have htake : m.takeWhile test = L := by
    rw [← hArc, List.takeWhile_append_of_pos hpos, htaken, List.append_nil]
  have hdrop : m.dropWhile test = R := by
    have h := List.takeWhile_append_dropWhile (l := m) (p := test)
    rw [htake] at h
    exact List.append_cancel_left (h.trans hArc.symm)
  have hne : m ≠ [U.edge U.root] := by
    intro h
    apply insert_root_internal h12
    apply (carrier_external U.toRootedMap _).mpr
    apply (event_close_iff_external U (root_mem_boundary U)).mp
    change event U.root m = _
    simp [event, h]
  change event U.root m = .split (s.perimeter - 1) ∧ _
  refine ⟨?_, ?_⟩
  · rw [event, ite_eq_right hne, hb, ite_eq_left hvertex]
    change Event.split (m.takeWhile test).length = _
    rw [htake, List.length_map]
    congr 1
    have hs := after_root_length s
    omega
  · rw [peel_start_holes_root]
    change WithHoles.peelHole U.root m = _
    rw [WithHoles.peelHole, ite_eq_right hne, hb, ite_eq_left hvertex, ha]
    change [U.edge (gs N.t2) :: m.takeWhile test, U.edge (gt M.t2) :: m.dropWhile test] = _
    rw [htake, hdrop, boundary_eq_root_cons s, boundary_eq_root_cons t, List.map_cons,
      List.map_cons, ← hes, ← het]
    change [gs (s.edge (s.edge s.root)) :: L, gt (t.edge (t.edge t.root)) :: R] =
      [gs s.root :: L, gt t.root :: R]
    rw [s.edge_edge, t.edge_edge]

end RootStep
end PlanarMapsGrowthFragmentations
