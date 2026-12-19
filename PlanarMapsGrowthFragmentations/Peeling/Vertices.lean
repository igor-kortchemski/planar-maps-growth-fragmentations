/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Peeling.Invariants

/-!
# Vertices exposed by a peeling step

A step can only add the origin of the third dart of the peeled triangle.
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace PeelingD2

variable {T : RootedMap} {h : WithHoles T}

private theorem origin_face_edge (d : T.Dart) :
    T.origin (T.face (T.edge d)) = T.origin d := by
  have he : T.face (T.edge d) = T.vertex d := by
    change T.vertex (T.edge (T.edge d)) = T.vertex d
    rw [T.edge_edge]
  rw [he]
  exact Quotient.sound ((Equiv.Perm.SameCycle.refl _ _).apply_left)

/-- Every hole vertex is already exposed. -/
theorem Valid.origin_mem_vertices (hv : Valid h) {c : List T.Dart} (hc : c ∈ h.holes)
    {d : T.Dart} (hd : d ∈ c) : T.origin d ∈ h.vertices :=
  ⟨T.face (T.edge d), face_mem_sides.mpr (hv.right_side _ hc _ hd), origin_face_edge d⟩

/-- All boundary vertices remain exposed. -/
theorem Valid.boundaryVertices_subset (hv : Valid h) : T.boundaryVertices ⊆ h.vertices := by
  rintro x ⟨d, rfl, hd⟩
  refine ⟨d, ?_, rfl⟩
  change T.leftFace d ∈ h.faces
  rw [hd]
  exact hv.external

/-- If the left face is already revealed, peeling changes no vertex. -/
theorem vertices_peel_of_side {d : T.Dart} (hd : d ∈ h.sides) :
    (h.peel d).vertices = h.vertices := by
  have hf : (h.peel d).faces = h.faces := Set.insert_eq_of_mem hd
  change T.origin '' (T.leftFace ⁻¹' (h.peel d).faces) =
    T.origin '' (T.leftFace ⁻¹' h.faces)
  rw [hf]

/-- At a hole dart, the only vertex the peel can add is the third vertex of the left face. -/
theorem vertices_peel {T₀ : Triangulation} {H : WithHoles T₀.toRootedMap}
    (hv : Valid H) {c : List T₀.Dart} (hc : c ∈ H.holes) {d : T₀.Dart} (hd : d ∈ c) :
    (H.peel d).vertices = insert (T₀.origin (T₀.face (T₀.face d))) H.vertices := by
  let a := T₀.face d
  let b := T₀.face a
  by_cases hs : d ∈ H.sides
  · rw [vertices_peel_of_side hs]
    apply Eq.symm
    apply Set.insert_eq_of_mem
    exact ⟨b, face_mem_sides.mpr (face_mem_sides.mpr hs), rfl⟩
  have hext : T₀.leftFace d ≠ T₀.externalFace := by
    intro he
    apply hs
    change T₀.leftFace d ∈ H.faces
    rw [he]
    exact hv.external
  ext x
  constructor
  · rintro ⟨e, he, rfl⟩
    change T₀.leftFace e ∈ insert (T₀.leftFace d) H.faces at he
    rcases Set.mem_insert_iff.mp he with he | he
    · rcases face_triangle T₀ d e hext he with h₀ | h₁ | h₂
      · exact Set.mem_insert_of_mem _ (h₀.symm ▸ hv.origin_mem_vertices hc hd)
      · apply Set.mem_insert_of_mem
        exact ⟨T₀.edge d, hv.right_side _ hc _ hd, h₁.symm ▸
          Quotient.sound ((Equiv.Perm.SameCycle.refl _ _).apply_right)⟩
      · exact Set.mem_insert_iff.mpr (Or.inl (congrArg T₀.origin h₂))
    · exact Set.mem_insert_of_mem _ ⟨e, he, rfl⟩
  · intro hx
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨e, he, rfl⟩
    · exact ⟨b, Set.mem_insert_iff.mpr (Or.inl
        ((leftFace_face a).trans (leftFace_face d))), rfl⟩
    · exact ⟨e, Set.mem_insert_iff.mpr (Or.inr he), rfl⟩

/-- The vertex set of a reachable state is finite, including for infinite triangulations. -/
theorem vertices_finite {T₀ : Triangulation} {H : WithHoles T₀.toRootedMap}
    (hh : H.Reachable) : H.vertices.Finite := by
  induction hh with
  | start =>
    have hfin : {d : T₀.Dart | T₀.leftFace d = T₀.externalFace}.Finite :=
      Set.finite_of_ncard_ne_zero T₀.perimeter_pos.ne'
    exact hfin.image T₀.origin
  | peel h d hh hd ih =>
    obtain ⟨c, hc, hd⟩ := hd
    rw [vertices_peel (valid_of_reachable hh) hc hd]
    exact ih.insert _

/-- A trivial hole has perimeter two, both darts revealed, and an empty inside. -/
theorem Valid.trivial_hole (hv : Valid h) {c : List T.Dart} (hc : c ∈ h.holes)
    {d : T.Dart} (hd : d ∈ c) (hclose : WithHoles.after d c = [T.edge d]) :
    c.length = 2 ∧ (∀ e ∈ c, e ∈ h.sides) ∧ T.inside c = ∅ := by
  have hr : c.rotate (c.idxOf d) = [d, T.edge d] := by
    rw [← cons_after hd, hclose]
  have hm (e : T.Dart) : e ∈ c ↔ e = d ∨ e = T.edge d := by
    rw [← List.mem_rotate (n := c.idxOf d), hr]
    simp
  have hop (e : T.Dart) (he : e ∈ c) : T.edge e ∈ c := by
    rcases (hm e).mp he with rfl | rfl
    · exact (hm _).mpr (Or.inr rfl)
    · rw [T.edge_edge]
      exact hd
  refine ⟨?_, ?_, ?_⟩
  · simpa only [List.length_rotate, List.length_cons, List.length_nil] using congrArg List.length hr
  · intro e he
    simpa only [T.edge_edge] using hv.right_side _ hc _ (hop e he)
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro F ⟨e, he, he', _⟩
    exact he' (hop e he)

/-- Closing a trivial hole leaves the inner vertex count unchanged. -/
theorem innerVertices_close {c : List T.Dart} (hv : Valid h) (hc : c ∈ h.holes)
    {d : T.Dart} (hd : d ∈ c) (hclose : WithHoles.after d c = [T.edge d]) :
    (h.peel d).innerVertices = h.innerVertices := by
  have hs := (hv.trivial_hole hc hd hclose).2.1 d hd
  simp only [WithHoles.innerVertices, vertices_peel_of_side hs]

/-- A split leaves the inner vertex count unchanged. -/
theorem innerVertices_split {T₀ : Triangulation} {H : WithHoles T₀.toRootedMap}
    (hv : Valid H) {c : List T₀.Dart} (hc : c ∈ H.holes) {d : T₀.Dart} (hd : d ∈ c)
    (hs : ∃ e ∈ c, T₀.origin e = T₀.origin (T₀.face (T₀.face d))) :
    (H.peel d).innerVertices = H.innerVertices := by
  obtain ⟨e, he, heq⟩ := hs
  have hm := heq ▸ hv.origin_mem_vertices hc he
  simp only [WithHoles.innerVertices, vertices_peel hv hc hd, Set.insert_eq_of_mem hm]

/-- A previously unseen third vertex increases the inner vertex count by one. -/
theorem innerVertices_new {T₀ : Triangulation} {H : WithHoles T₀.toRootedMap}
    (hh : H.Reachable) {c : List T₀.Dart} (hc : c ∈ H.holes) {d : T₀.Dart} (hd : d ∈ c)
    (hf : T₀.origin (T₀.face (T₀.face d)) ∉ H.vertices) :
    (H.peel d).innerVertices = H.innerVertices + 1 := by
  have hv := valid_of_reachable hh
  have hb : T₀.origin (T₀.face (T₀.face d)) ∉ T₀.boundaryVertices :=
    fun h => hf (hv.boundaryVertices_subset h)
  simp only [WithHoles.innerVertices, vertices_peel hv hc hd, Set.insert_sdiff_of_notMem _ hb]
  exact Set.ncard_insert_of_notMem (fun hm => hf hm.1) (vertices_finite hh).sdiff

end PeelingD2
end PlanarMapsGrowthFragmentations
