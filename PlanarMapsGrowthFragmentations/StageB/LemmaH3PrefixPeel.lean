/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.AnnulusConeSplitFilling
public import PlanarMapsGrowthFragmentations.StageB.AnnulusInnerShift
public import PlanarMapsGrowthFragmentations.Peeling.ReachableRegions

/-!
# Rooting the marked filling at the selected peel

The position in the actual contour is the same shift used in the H1 census.
-/

@[expose] public section

open Equiv
open scoped Classical

namespace PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus

open AnnulusCone PeelingD2 WithHoles

noncomputable section

variable (A : Annulus)

private theorem advance_eq_edge_face_symm (T : RootedMap) (d : T.Dart) :
    RootStep.advance T d = T.edge (T.face.symm (T.edge d)) := by
  change T.vertex.symm (T.edge d) = T.edge (T.edge.symm (T.vertex.symm (T.edge d)))
  rw [Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem cone_advance_old (d : A.Dart) (hd : A.leftFace (A.edge d) = A.innerFace) :
    RootStep.advance A.coneDisk.toRootedMap (old A.coneBase d) =
      old A.coneBase (RootStep.advance A.toRootedMap d) := by
  rw [advance_eq_edge_face_symm A.toRootedMap, advance_eq_edge_face_symm A.coneDisk.toRootedMap]
  let e := A.face.symm (A.edge d)
  have he : ¬ Hole A.coneBase e := by
    rw [A.coneBase_hole, show A.leftFace e = A.leftFace (A.edge d) from leftFace_face_symm _,
      hd]
    exact A.externalFace_ne_innerFace.symm
  have hf : A.coneDisk.face (old A.coneBase e) = old A.coneBase (A.edge d) := by
    change (cone A.coneBase).face (old A.coneBase e) = _
    rw [cone_face_old, dite_eq_right he]
    exact congrArg (old A.coneBase) (A.face.apply_symm_apply _)
  change A.coneDisk.edge (A.coneDisk.face.symm (old A.coneBase (A.edge d))) =
    old A.coneBase (A.edge e)
  rw [← hf, Equiv.symm_apply_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Shifting the annular root shifts the coned root by the same contour index. -/
theorem coneDisk_shiftInner_root (i : ℕ) :
    (A.shiftInner i).coneDisk.root = contour A.coneDisk.toRootedMap i := by
  have hr (j : ℕ) : A.leftFace
      (A.edge ((RootStep.advance A.toRootedMap)^[j] A.innerRoot)) = A.innerFace := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', advance_eq_edge_face_symm, A.edge_edge,
        leftFace_face_symm, ih]
  have hi (j : ℕ) :
      old A.coneBase ((RootStep.advance A.toRootedMap)^[j] A.innerRoot) =
        contour A.coneDisk.toRootedMap j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change old A.coneBase ((RootStep.advance A.toRootedMap)^[j] A.innerRoot) =
        (RootStep.advance A.coneDisk.toRootedMap)^[j] A.coneDisk.root at ih
      change old A.coneBase ((RootStep.advance A.toRootedMap)^[j + 1] A.innerRoot) =
        (RootStep.advance A.coneDisk.toRootedMap)^[j + 1] A.coneDisk.root
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      exact (A.cone_advance_old _ (hr j)).symm
  exact hi i

/-- The shifted coned disk and the finite disk rerooting give the same
rooted triangulation. -/
theorem coneDisk_shiftInner [Finite A.coneDisk.Dart] (i : ℕ) :
    (A.shiftInner i).coneDisk = RootStep.reroot A.coneDisk i := by
  let t := RootStep.reroot A.coneDisk i
  suffices hh : (A.shiftInner i).coneDisk.toRootedMap = t.toRootedMap by
    change (A.shiftInner i).coneDisk = t
    generalize (A.shiftInner i).coneDisk = T at *
    generalize t = U at *
    cases T
    cases U
    cases hh
    rfl
  have hr := A.coneDisk_shiftInner_root i
  change RootStep.rerootMap A.coneDisk.toRootedMap (A.shiftInner i).coneDisk.root =
    RootStep.rerootMap A.coneDisk.toRootedMap (contour A.coneDisk.toRootedMap i)
  exact congrArg (RootStep.rerootMap A.coneDisk.toRootedMap) hr

/-- Compose filling maps while retaining the specific embedding of every dart. -/
theorem compose_fillingMap {T : RootedMap} {t s : Triangulation}
    {c : List T.Dart} {q : List t.Dart} {G : t.Dart → T.Dart} {D : s.Dart → t.Dart}
    (hG : FillingMap c t G) (hc : Encloses T c) (hD : FillingMap q s D)
    (hq : t.externalFace ∉ t.inside q) :
    FillingMap (q.map G) s (G ∘ D) := by
  have hinj := hG.injective hc
  refine ⟨List.map_map.symm.trans (congrArg (List.map G) hD.boundary), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact fun y hy => (hG.mem_inside_map_iff hc hq).mpr ⟨_, rfl, hD.bijOn.mapsTo hy⟩
  · intro y hy z hz he
    exact hD.bijOn.injOn hy hz (hinj he)
  · intro d hd
    obtain ⟨x, rfl, hx⟩ := (hG.mem_inside_map_iff hc hq).mp hd
    obtain ⟨y, hy, rfl⟩ := hD.bijOn.surjOn hx
    exact ⟨y, hy, rfl⟩
  · intro y hy
    have hn : t.leftFace (D y) ≠ t.externalFace :=
      fun he => hq (he ▸ hD.bijOn.mapsTo hy)
    exact (congrArg G (hD.face y hy)).trans (hG.face _ hn)
  · intro y
    exact (congrArg G (hD.edge y)).trans (hG.edge _)

set_option backward.isDefEq.respectTransparency false in
/-- To peel position i of the marked hole in an actual reachable state,
peel the root of the shifted coned annulus and insert its ordered children. -/
theorem peel_marked_holes {T : Triangulation} {H : WithHoles T.toRootedMap}
    (hH : H.Reachable) {p q : List (List T.Dart)} {c : List T.Dart}
    (hc : H.holes = p ++ c :: q) {G : A.coneDisk.Dart → T.Dart}
    (hG : FillingMap c A.coneDisk G) {i : ℕ} (hi : i < c.length) :
    let D := A.shiftInner i
    let childH := (start D.coneDisk.toRootedMap).peel D.coneDisk.root
    (H.peel c[i]).holes = p ++ childH.holes.map (List.map G) ++ q ∧
      ∀ b ∈ childH.holes, ∀ (s : Triangulation) (F : s.Dart → D.coneDisk.Dart),
        FillingMap b s F → FillingMap (b.map G) s (G ∘ F) := by
  let D := A.shiftInner i
  let u := D.coneDisk
  let e := contour A.coneDisk.toRootedMap i
  have : Finite A.coneDisk.Dart := inferInstanceAs (Finite A.ConeDart)
  have hi' : i < A.coneDisk.perimeter := hG.length ▸ hi
  have he : e ∈ A.coneDisk.boundary := (mem_boundary_iff A.coneDisk.perimeter_pos).mpr ⟨i, rfl⟩
  have hGe : G e = c[i] := hG.contour_apply hi
  have hcm : c ∈ H.holes := hc ▸ List.mem_append_right _ List.mem_cons_self
  obtain ⟨R, hR⟩ := reachableRegions T H hH
  have hE := hR.encloses (valid_of_reachable hH).external hcm
  have hchild :
      ((start A.coneDisk.toRootedMap).peel e).holes =
        ((start u.toRootedMap).peel u.root).holes := by
    let t := RootStep.reroot A.coneDisk i
    have hroot : u.root = t.root := A.coneDisk_shiftInner_root i
    have hper : u.perimeter = t.perimeter := by
      rw [show u.perimeter = D.innerPerimeter from D.coneDisk_perimeter,
        (A.shiftInner_size i).1, ← A.coneDisk_perimeter, (RootStep.reroot_size A.coneDisk i).1]
    have hbd : u.boundary = t.boundary := by
      change List.iterate (RootStep.advance A.coneDisk.toRootedMap) u.root u.perimeter =
        List.iterate (RootStep.advance A.coneDisk.toRootedMap) t.root t.perimeter
      rw [hroot, hper]
    refine (RootStep.peel_reroot A.coneDisk hi').2.trans ?_
    rw [holes_peel_start (RootStep.root_mem_boundary t),
      holes_peel_start (RootStep.root_mem_boundary u)]
    change peelHole (T := A.coneDisk.toRootedMap) t.root (after t.root t.boundary) =
      peelHole (T := A.coneDisk.toRootedMap) u.root (after u.root u.boundary)
    rw [hbd, hroot]
  change (H.peel c[i]).holes = _ ∧ _
  refine ⟨?_, ?_⟩
  · rw [peel_holes_append hR hc (List.getElem_mem hi), ← hGe, (hG.peelHole_eq hE he).2,
      ← holes_peel_start he, hchild]
  · intro b hb s F hF
    have hB : ((start A.coneDisk.toRootedMap).peel e).Reachable :=
      .peel _ _ .start ⟨_, List.mem_singleton_self _, he⟩
    have hm : b ∈ ((start A.coneDisk.toRootedMap).peel e).holes := hchild ▸ hb
    obtain ⟨R', hR'⟩ := reachableRegions A.coneDisk _ hB
    have hq := (hR'.encloses (valid_of_reachable hB).external hm).external
    have hF' : FillingMap (T := A.coneDisk.toRootedMap) b s F := by
      exact ⟨hF.boundary, hF.bijOn, hF.face, hF.edge⟩
    exact compose_fillingMap hG hE hF' hq

end
end PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus
