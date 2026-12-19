/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.AnnulusConeDelete
public import PlanarMapsGrowthFragmentations.Peeling.FillingPeel

/-!
# Marked fillings after a cone-disk peel

The explicit dart embedding retains the apex mark in the surviving filling.
-/

@[expose] public section

open PercolationLooptrees.Peeling
open scoped Classical

namespace PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus

open PeelingD2 WithHoles

/-- The embedding used in the insertion construction is itself the filling map. -/
theorem fillingMap_of_embedding {T : RootedMap} [Finite T.Dart] {t : Triangulation}
    [Finite t.Dart] {c : List T.Dart} {g : t.Dart → T.Dart} (hg : Function.Injective g)
    (hc : t.boundary.map g = c) (he : ∀ d, g (t.edge d) = T.edge (g d))
    (hf : ∀ d, t.leftFace d ≠ t.externalFace → g (t.face d) = T.face (g d)) :
    FillingMap c t g := by
  obtain ⟨G, hG⟩ := isFilling_iff.mp (RootStep.isFilling_of_embedding hg hc he hf)
  have hcontour := contour_map_eq t.perimeter_pos t.perimeter_pos
    (hc.trans hG.boundary.symm)
  have hface (d : t.Dart) (hd : g d = G d) : g (t.face d) = G (t.face d) := by
    by_cases h : t.leftFace d = t.externalFace
    · obtain ⟨k, rfl⟩ := (external_iff_contour t.perimeter_pos).mp h
      rw [face_edge_contour_eq t.perimeter_pos, he, hG.edge, hcontour]
    · rw [hf d h, hG.face d h, hd]
  have hclosed : Closed t.edge t.vertex (fun d => g d = G d) := by
    intro d hd
    have hed : g (t.edge d) = G (t.edge d) := by rw [he, hG.edge, hd]
    exact ⟨hed, by rw [vertex_eq_face_edge]; exact hface _ hed⟩
  have hh := (rc_iff _ _).mp (RootStep.carrier_connected t.toRootedMap)
    (fun d => g d = G d) hclosed t.root (hcontour 0)
  rwa [show g = G from funext hh]

variable (A : Annulus)

private local instance fillingConeDiskFinite : Finite A.coneDisk.Dart :=
  inferInstanceAs (Finite A.ConeDart)

/-- In the growth case the coned H1 child fills the new contour, with its apex
dart included at the parent's mark. -/
theorem coneDisk_grow_marked (h : A.IsGrowth) :
    ∃ (c : List A.coneDisk.Dart) (g : (A.grow h).coneDisk.Dart → A.coneDisk.Dart),
      ((WithHoles.start A.coneDisk.toRootedMap).peel A.coneDisk.root).holes = [c] ∧
      FillingMap c (A.grow h).coneDisk g ∧ g (A.grow h).coneMark = A.coneMark := by
  let e := A.growConeInsertionIso h
  have hh := (RootStep.map_root_peel e).2
  rw [RootStep.insertTriangle_contour] at hh
  refine ⟨_, e.darts ∘ Sum.inl, hh.symm, ?_, A.growConeInsertionIso_mark h⟩
  refine fillingMap_of_embedding (e.darts.injective.comp Sum.inl_injective)
    List.map_map.symm
    (fun d => e.edge (Sum.inl d)) ?_
  intro d hd
  have hface := RootStep.insert_face_of_internal
    (M := RootStep.carrier (A.grow h).coneDisk.toRootedMap)
    (fun hx => hd ((RootStep.carrier_external _ _).mp hx))
  exact (congrArg e.darts hface.symm).trans (e.face _)

end PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus
