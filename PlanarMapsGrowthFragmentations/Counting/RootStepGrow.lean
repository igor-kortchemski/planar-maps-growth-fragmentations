/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Counting.RootStepInsertion

/-!
# The filling obtained by peeling an inserted root triangle
-/

@[expose] public section

open Set Equiv.Perm PercolationLooptrees.Peeling

namespace PlanarMapsGrowthFragmentations
namespace RootStep

open PeelingD2

private theorem origin_face (U : RootedMap) (d : U.Dart) :
    U.origin (U.face d) = U.target d :=
  Quotient.sound (sc_step _ _).symm

/-- The grown contour is the input boundary with each dart included in the larger map. -/
theorem insertTriangle_contour (t : Triangulation) [Fintype t.Dart] [DecidableEq t.Dart]
    (hp : 2 ≤ t.perimeter) :
    let U := insertTriangle t hp
    ((WithHoles.start U.toRootedMap).peel U.root).holes =
      [t.boundary.map (Sum.inl : t.Dart → U.Dart)] := by
  let M := carrier t.toRootedMap
  let U := insertTriangle t hp
  let g : t.Dart → U.Dart := Sum.inl
  let v : t.Vertex → U.Vertex := Quotient.map g fun _ _ h => (ins_vertex_inl _ _).mpr h
  have h12 : M.t1 ≠ M.t2 := M.t12_of_perim (by rwa [carrier_perim])
  have he (d : t.Dart) : g (t.edge d) = U.edge (g d) := rfl
  have ho (d : t.Dart) : v (t.origin d) = U.origin (g d) := rfl
  have ha : U.face U.root = g M.t1 := insFace_rI M
  have hb : U.face (U.face U.root) = g M.t2 := ins_vertex_triangle h12
  have hlast : U.face (g M.t2) = U.root := insFace_t2 M
  have hstep : t.vertex.symm (t.edge t.root) = t.edge M.t1 := by
    have hh : t.face M.t1 = t.edge t.root := M.face_t1
    change t.vertex (t.edge M.t1) = t.edge t.root at hh
    exact (Equiv.symm_apply_eq _).mpr hh.symm
  let p := t.perimeter - 2
  have hperim : t.perimeter = p + 2 := by omega
  let l := List.iterate (fun d => t.vertex.symm (t.edge d))
    (t.vertex.symm (t.edge (t.edge M.t1))) p
  have hboundary : t.boundary = t.root :: t.edge M.t1 :: l := by
    unfold RootedMap.boundary
    rw [hperim]
    change t.root :: (t.vertex.symm (t.edge t.root)) :: _ = _
    simp only [hstep, l]
  let m := WithHoles.after U.root U.boundary
  have htail : l.map g = m := by
    obtain ⟨x, hx⟩ := (simpleCycle_boundary t).closed
    rw [hboundary] at hx
    obtain ⟨rfl, hx⟩ := walk_cons_parts hx
    obtain ⟨_, hx⟩ := walk_cons_parts hx
    have hw := map_walk ho he hx
    rw [RootedMap.target, t.edge_edge, ho, ho, ← ha, origin_face] at hw
    have hr : g t.root = U.edge (g M.t2) := by
      rw [← he]
      exact congrArg g (t.edge_edge _).symm
    rw [hr, ← RootedMap.target, ← origin_face U.toRootedMap (g M.t2), hlast] at hw
    apply walk_eq_of_subset (simpleCycle_boundary U) hw
      ((simpleCycle_boundary U).walk_after (root_mem_boundary U))
    · intro d hd
      obtain ⟨e, he', rfl⟩ := List.mem_map.mp hd
      have hin : e ∈ t.boundary := hboundary ▸
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he')
      apply (boundary_mem U.perimeter_pos _).mpr
      apply (carrier_external U.toRootedMap _).mp
      rw [← he]
      change (ins M).IsExt (Sum.inl (t.edge e))
      apply (ins_isExt h12 _).mpr
      refine Or.inr ⟨t.edge e, rfl, (carrier_external t.toRootedMap _).mpr
        ((boundary_mem t.perimeter_pos _).mp hin), ?_, ?_⟩
      · intro hes
        have hbad : t.edge M.t1 ∈ l := by rwa [← hes, t.edge_edge]
        have hn := boundary_nodup t.perimeter_pos
        rw [hboundary] at hn
        exact (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1 hbad
      · intro hes
        have hbad : t.root ∈ l := by rwa [← show e = t.root from t.edge.injective hes]
        have hn := boundary_nodup t.perimeter_pos
        rw [hboundary] at hn
        exact (List.nodup_cons.mp hn).1 (List.mem_cons_of_mem _ hbad)
    · intro d hd
      exact (mem_cons_after_iff (root_mem_boundary U)).mp (List.mem_cons_of_mem _ hd)
    · have hsize := (insertTriangle_size t hp).1
      have hm := after_root_length U
      change U.perimeter + 1 = t.perimeter at hsize
      rw [hperim] at hsize
      simp only [List.length_map]
      rw [show l.length = p from List.length_iterate ..]
      omega
  have hEv : event U.root m = .grow := insertTriangle_event t hp
  have hholes : ((WithHoles.start U.toRootedMap).peel U.root).holes =
      [U.edge (g M.t2) :: U.edge (g M.t1) :: m] := by
    rw [peel_start_holes_root]
    change WithHoles.peelHole U.root m = _
    rw [WithHoles.peelHole, hb, ha]
    unfold event at hEv
    rw [hb] at hEv
    split at hEv
    · contradiction
    · rename_i hne
      rw [ite_eq_right hne]
      split at hEv
      · contradiction
      · rename_i hn
        rw [ite_eq_right hn]
  change ((WithHoles.start U.toRootedMap).peel U.root).holes = [t.boundary.map g]
  rw [hholes, hboundary, List.map_cons, List.map_cons, htail, ← he, ← he]
  exact congrArg (fun z => [z :: g (t.edge M.t1) :: m]) (congrArg g (t.edge_edge _))

/-- The grown hole of an inserted triangle is filled by the original triangulation. -/
theorem insertTriangle_filling (t : Triangulation) [Fintype t.Dart] [DecidableEq t.Dart]
    (hp : 2 ≤ t.perimeter) :
    let U := insertTriangle t hp
    ∃ c, ((WithHoles.start U.toRootedMap).peel U.root).holes = [c] ∧
      U.toRootedMap.IsFilling c t := by
  let U := insertTriangle t hp
  let : Finite U.Dart := inferInstanceAs (Finite (t.Dart ⊕ Bool))
  refine ⟨_, insertTriangle_contour t hp, isFilling_of_embedding (g := Sum.inl)
    Sum.inl_injective rfl (fun _ => rfl) ?_⟩
  intro d hd
  exact (insert_face_of_internal (fun h => hd ((carrier_external _ _).mp h))).symm

end RootStep
end PlanarMapsGrowthFragmentations
