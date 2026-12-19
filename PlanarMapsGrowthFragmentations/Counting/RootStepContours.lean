/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Peeling.RigidityCore
public import PlanarMapsGrowthFragmentations.Counting.RootStepFilling

/-!
# Comparing boundary walks in root-edge surgery
-/

@[expose] public section

open Set PercolationLooptrees.Peeling

namespace PlanarMapsGrowthFragmentations
namespace RootStep

open PeelingD2

variable {T U : RootedMap}

/-- Transport a walk through a map preserving edge reversal and the vertex relation. -/
theorem map_walk {g : T.Dart → U.Dart} {v : T.Vertex → U.Vertex}
    (ho : ∀ d, v (T.origin d) = U.origin (g d)) (he : ∀ d, g (T.edge d) = U.edge (g d))
    {x y : T.Vertex} {l : List T.Dart} (h : Walk x l y) :
    Walk (v x) (l.map g) (v y) := by
  induction h with
  | nil => exact .nil _
  | cons d _ ih =>
    rw [ho]
    rw [RootedMap.target, ho, he] at ih
    exact .cons _ ih

/-- Concatenation of walks with a shared endpoint. -/
theorem append_walk {x y z : T.Vertex} {l m : List T.Dart}
    (hl : Walk x l y) (hm : Walk y m z) : Walk x (l ++ m) z := by
  induction hl with
  | nil => exact hm
  | cons d _ ih => exact .cons d (ih hm)

/-- Equal-length walks from the same vertex agree when their darts lie in a common
simple contour. -/
theorem walk_eq_of_subset {c l m : List T.Dart} (hc : SimpleCycle c)
    {x y z : T.Vertex} (hl : Walk x l y) (hm : Walk x m z)
    (hlc : ∀ d ∈ l, d ∈ c) (hmc : ∀ d ∈ m, d ∈ c) (h : l.length = m.length) :
    l = m := by
  induction hl generalizing m z with
  | nil => exact (List.length_eq_zero_iff.mp h.symm).symm
  | cons d hl ih =>
    cases m with
    | nil => simp at h
    | cons e m =>
      obtain ⟨he, hm⟩ := walk_cons_parts hm
      have hde : d = e := hc.origin_injOn (hlc _ List.mem_cons_self)
        (hmc _ List.mem_cons_self) he
      subst e
      congr 1
      exact ih hm (fun x hx => hlc x (List.mem_cons_of_mem _ hx))
        (fun x hx => hmc x (List.mem_cons_of_mem _ hx)) (by simpa using h)

/-- The root is a boundary dart. -/
theorem root_mem_boundary (t : Triangulation) : t.root ∈ t.boundary :=
  (boundary_mem t.perimeter_pos _).mpr rfl

/-- The initial contour starts at the root and is followed by the arc used by peeling. -/
theorem boundary_eq_root_cons (t : Triangulation) :
    t.boundary = t.root :: WithHoles.after t.root t.boundary := by
  classical
  rw [cons_after (root_mem_boundary t)]
  have hi : t.boundary.idxOf t.root = 0 := by
    obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero t.perimeter_pos.ne'
    simp [RootedMap.boundary, hp]
  simp [hi]

/-- At the root, peeling replaces exactly the initial contour. -/
theorem peel_start_holes_root (t : Triangulation) :
    ((WithHoles.start t.toRootedMap).peel t.root).holes =
      WithHoles.peelHole t.root (WithHoles.after t.root t.boundary) := by
  simp [WithHoles.start, WithHoles.peel, root_mem_boundary]

/-- The length of the arc remaining after removing the root dart. -/
theorem after_root_length (t : Triangulation) :
    (WithHoles.after t.root t.boundary).length + 1 = t.perimeter := by
  have hlen : t.boundary.length = t.perimeter := List.length_iterate ..
  rw [boundary_eq_root_cons t, List.length_cons] at hlen
  exact hlen

/-- The third vertex of the peeled face is inner precisely when the carrier says it is. -/
theorem carrier_vInner_iff (t : Triangulation) :
    (carrier t.toRootedMap).VInner ↔
      ∀ d ∈ t.boundary, t.origin d ≠ t.origin (t.face (t.face t.root)) := by
  let b := t.face (t.face t.root)
  change (∀ e, (carrier t.toRootedMap).IsExt e →
    ¬ t.vertex.SameCycle b e) ↔ _
  have hor (e : t.Dart) : t.origin (t.edge (t.face.symm e)) = t.origin e := by
    have he : t.face.symm e = t.edge (t.vertex.symm e) := by
      apply (Equiv.symm_apply_eq t.face).mpr
      change e = t.vertex (t.edge (t.edge (t.vertex.symm e)))
      simp [t.edge_edge]
    rw [he, t.edge_edge]
    exact Quotient.sound (Equiv.Perm.sameCycle_symm_apply_left.mpr (.refl _ _))
  have hface (e : t.Dart) : t.leftFace (t.face.symm e) = t.leftFace e := by
    simpa using (leftFace_face (t.face.symm e)).symm
  constructor
  · intro h d hd hdb
    have hex : (carrier t.toRootedMap).IsExt (t.face (t.edge d)) :=
      (carrier_external _ _).mpr ((leftFace_face _).trans ((boundary_mem t.perimeter_pos _).mp hd))
    apply h _ hex
    refine @Quotient.exact _ (Equiv.Perm.SameCycle.setoid t.vertex) _ _ ?_
    change t.origin b = t.origin (t.face (t.edge d))
    exact hdb.symm.trans (by
      simpa only [Equiv.symm_apply_apply, t.edge_edge] using hor (t.face (t.edge d)))
  · intro h e he hbe
    have hd : t.edge (t.face.symm e) ∈ t.boundary :=
      (boundary_mem t.perimeter_pos _).mpr
        (by simpa only [t.edge_edge, hface] using (carrier_external _ _).mp he)
    exact h _ hd ((hor e).trans (Quotient.sound hbe).symm)

/-- Growth is characterized by the carrier's inner-vertex test on a non-closing step. -/
theorem event_grow_iff (t : Triangulation)
    (h : ¬ (carrier t.toRootedMap).IsExt t.root) :
    event t.root (WithHoles.after t.root t.boundary) = .grow ↔
      (carrier t.toRootedMap).VInner := by
  have hn : WithHoles.after t.root t.boundary ≠ [t.edge t.root] := by
    intro he
    apply h
    apply (carrier_external _ _).mpr
    have hm := (mem_cons_after_iff (root_mem_boundary t) (e := t.edge t.root)).mp (by simp [he])
    simpa only [t.edge_edge] using (boundary_mem t.perimeter_pos _).mp hm
  rw [carrier_vInner_iff, event, ite_eq_right hn, ← boundary_eq_root_cons]
  split <;> simp_all

end RootStep
end PlanarMapsGrowthFragmentations
