/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.Invariant
public import PlanarMapsGrowthFragmentations.Peeling.RegionsSplit
public import PlanarMapsGrowthFragmentations.Peeling.RegionsUse

/-!
# The regions of the holes of the reachable states

Every state reached by peeling a triangulation has regions (`reachableRegions`). Consequences
without hypothesis: every peeling algorithm stops on a finite triangulation, the vertex discovered
by an event C is new, and the number of inner vertices changes only in this event, by one.
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace PeelingD2

open WithHoles

/-- **The holes of every reachable state have regions.** -/
theorem reachableRegions : ReachableRegions := by
  intro T h hh
  induction hh with
  | start => exact isRegions_start T
  | peel h d hh hd ih =>
    obtain ⟨R, hR⟩ := ih
    obtain ⟨c, hc, hd⟩ := hd
    exact hR.exists_peel (valid_of_reachable hh) hc hd

/-- Every peeling algorithm stops on a finite triangulation. -/
theorem stopTime_lt_top (A : PeelingAlgorithm) (T : Triangulation) [Finite T.Dart] :
    A.stopTime T < ⊤ :=
  stopTime_lt_top_of_exists_regions A fun {h} hh => reachableRegions T h hh

variable {T : Triangulation} {h : WithHoles T.toRootedMap} {c : List T.Dart} {d : T.Dart}

/-- The event V happens exactly when the left face of the peeled dart is already revealed. -/
theorem after_eq_iff_mem_sides (hh : h.Reachable) (hc : c ∈ h.holes) (hd : d ∈ c) :
    after d c = [T.edge d] ↔ d ∈ h.sides := by
  obtain ⟨R, hR⟩ := reachableRegions T h hh
  exact hR.close_iff_side (valid_of_reachable hh) hc hd

/-- In the event C the third vertex of the new triangle is not revealed yet. -/
theorem third_vertex_notMem_vertices (hh : h.Reachable) (hc : c ∈ h.holes) (hd : d ∈ c)
    (hne : after d c ≠ [T.edge d])
    (hC : ¬∃ e ∈ d :: after d c, T.origin e = T.origin (T.face (T.face d))) :
    T.origin (T.face (T.face d)) ∉ h.vertices := by
  obtain ⟨R, hR⟩ := reachableRegions T h hh
  have hv := valid_of_reachable hh
  have hs : d ∉ h.sides := fun hs => hne ((hR.close_iff_side hv hc hd).mpr hs)
  rcases third_vertex_cases hR hv hc hd hs with ⟨a, ha, ho⟩ | hi
  · exact (hC ⟨a, (mem_cons_after_iff hd).mpr ha, ho⟩).elim
  · exact hR.isInterior_notMem_vertices hv hc hi

/-- The event V does not change the number of inner vertices. -/
theorem innerVertices_peel_close (hh : h.Reachable) (hc : c ∈ h.holes) (hd : d ∈ c)
    (hclose : after d c = [T.edge d]) : (h.peel d).innerVertices = h.innerVertices :=
  innerVertices_close (valid_of_reachable hh) hc hd hclose

/-- The event G does not change the number of inner vertices. -/
theorem innerVertices_peel_split (hh : h.Reachable) (hc : c ∈ h.holes) (hd : d ∈ c)
    (hG : ∃ e ∈ d :: after d c, T.origin e = T.origin (T.face (T.face d))) :
    (h.peel d).innerVertices = h.innerVertices := by
  obtain ⟨e, he, ho⟩ := hG
  exact innerVertices_split (valid_of_reachable hh) hc hd ⟨e, (mem_cons_after_iff hd).mp he, ho⟩

/-- The event C adds one inner vertex. -/
theorem innerVertices_peel_new (hh : h.Reachable) (hc : c ∈ h.holes) (hd : d ∈ c)
    (hne : after d c ≠ [T.edge d])
    (hC : ¬∃ e ∈ d :: after d c, T.origin e = T.origin (T.face (T.face d))) :
    (h.peel d).innerVertices = h.innerVertices + 1 :=
  innerVertices_new hh hc hd (third_vertex_notMem_vertices hh hc hd hne hC)

/-- The number of inner vertices after one step, for the three events. -/
theorem innerVertices_peel (hh : h.Reachable) (hc : c ∈ h.holes) (hd : d ∈ c) :
    (h.peel d).innerVertices =
      h.innerVertices + if event d (after d c) = .grow then 1 else 0 := by
  by_cases hclose : after d c = [T.edge d]
  · rw [innerVertices_peel_close hh hc hd hclose]
    simp [event, hclose]
  by_cases hG : ∃ e ∈ d :: after d c, T.origin e = T.origin (T.face (T.face d))
  · rw [innerVertices_peel_split hh hc hd hG]
    simp only [event, ite_eq_right hclose, ite_eq_left hG, reduceCtorEq, ite_false, add_zero]
  · rw [innerVertices_peel_new hh hc hd hclose hG]
    simp only [event, ite_eq_right hclose, ite_eq_right hG, ite_true]

end PeelingD2
end PlanarMapsGrowthFragmentations
