/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Counting.RootStepDecomposition

/-!
# Cyclic shifts of the root on finite polygon triangulations
-/

@[expose] public section

open Set Function

namespace PlanarMapsGrowthFragmentations
namespace RootStep

open PeelingD2 Counting

/-- Advance once along the contour oriented with the exterior on the right. -/
def advance (T : RootedMap) (d : T.Dart) : T.Dart := T.vertex.symm (T.edge d)

/-- Replace the root and retain the two rotations. -/
def rerootMap (T : RootedMap) (d : T.Dart) : RootedMap where
  __ := T
  root := d
  connected x := by
    let G := Subgroup.closure ({T.edge, T.vertex} : Set (Equiv.Perm T.Dart))
    obtain ⟨f, hf, hd⟩ := T.connected d
    obtain ⟨g, hg, hx⟩ := T.connected x
    refine ⟨g * f⁻¹, G.mul_mem hg (G.inv_mem hf), ?_⟩
    rw [← hd, ← hx]
    simp

private theorem advance_external (T : RootedMap) (d : T.Dart) :
    T.leftFace (T.edge (advance T d)) = T.leftFace (T.edge d) := by
  have he : T.face (T.edge (advance T d)) = T.edge d := by
    change T.vertex (T.edge (T.edge (T.vertex.symm (T.edge d)))) = _
    simp [T.edge_edge]
  rw [← he, leftFace_face]

private theorem reroot_external (t : Triangulation) (k : ℕ) :
    (rerootMap t.toRootedMap ((advance t.toRootedMap)^[k] t.root)).externalFace =
      t.externalFace := by
  change t.leftFace (t.edge ((advance t.toRootedMap)^[k] t.root)) = _
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', advance_external, ih]

/-- Rotate the root forward by a specified number of darts of the exterior contour. -/
def reroot (t : Triangulation) [Finite t.Dart] (k : ℕ) : Triangulation where
  toRootedMap := rerootMap t.toRootedMap ((advance t.toRootedMap)^[k] t.root)
  perimeter_pos := by unfold RootedMap.perimeter; rw [reroot_external]; exact t.perimeter_pos
  simple := by rw [reroot_external]; exact t.simple
  triangle := by rw [reroot_external]; exact t.triangle
  planar r := by
    let U := rerootMap t.toRootedMap ((advance t.toRootedMap)^[k] t.root)
    exact ⟨U, ⟨‹Finite t.Dart›, (finitePlanar_of_isPlanar t.planar).2⟩, agreeUpTo_self U r⟩

/-- Cyclically shifting the root preserves perimeter and volume. -/
theorem reroot_size (t : Triangulation) [Finite t.Dart] (k : ℕ) :
    (reroot t k).perimeter = t.perimeter ∧ (reroot t k).innerVertices = t.innerVertices := by
  have h : (reroot t k).externalFace = t.externalFace := reroot_external t k
  constructor
  · unfold RootedMap.perimeter
    rw [h]
    rfl
  · unfold RootedMap.innerVertices RootedMap.boundaryVertices
    rw [h]
    rfl

/-- The shifted root is the indicated initial dart when the index is in range. -/
theorem reroot_root (t : Triangulation) [Finite t.Dart] {k : ℕ} (hk : k < t.perimeter) :
    let d := t.boundary[k]'(by simpa [RootedMap.boundary] using hk)
    (reroot t k).root = d := by
  exact (List.getElem_iterate (advance t.toRootedMap) t.root t.perimeter k _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The shifted root has exactly the rotated initial contour used by the peeling operation. -/
theorem reroot_boundary (t : Triangulation) [Finite t.Dart] {k : ℕ} (hk : k < t.perimeter) :
    let u := reroot t k
    u.boundary = u.root :: WithHoles.after u.root t.boundary := by
  let u := reroot t k
  have hd : u.root ∈ t.boundary := by
    rw [reroot_root t hk]
    exact List.getElem_mem _
  have hs := simpleCycle_boundary t
  have hu := simpleCycle_boundary u
  obtain ⟨_, hWalk⟩ := hu.closed
  rw [boundary_eq_root_cons u] at hWalk
  obtain ⟨rfl, hWalk⟩ := walk_cons_parts hWalk
  have ht := hs.walk_after hd
  change u.boundary = u.root :: WithHoles.after u.root t.boundary
  refine (boundary_eq_root_cons u).trans (congrArg (u.root :: ·) ?_)
  have hw := map_walk (T := u.toRootedMap) (U := t.toRootedMap) (g := id) (v := id)
    (fun _ => rfl) (fun _ => rfl) hWalk
  rw [List.map_id] at hw
  apply walk_eq_of_subset hs hw ht
  · intro x hx
    apply (boundary_mem t.perimeter_pos x).mpr
    have hh := (boundary_mem u.perimeter_pos x).mp
      ((mem_cons_after_iff (root_mem_boundary u)).mp (List.mem_cons_of_mem _ hx))
    exact hh.trans (reroot_external t k)
  · exact fun x hx => (mem_cons_after_iff hd).mp (List.mem_cons_of_mem _ hx)
  · have hlen := after_root_length u
    rw [(reroot_size t k).1] at hlen
    have hh := congrArg List.length (cons_after hd)
    have hb : t.boundary.length = t.perimeter := List.length_iterate ..
    rw [List.length_cons, List.length_rotate, hb] at hh
    exact Nat.add_right_cancel (hlen.trans hh.symm)

set_option backward.isDefEq.respectTransparency false in
/-- Rerooting takes the initial peel at the chosen dart to the root peel. -/
theorem peel_reroot (t : Triangulation) [Finite t.Dart] {k : ℕ} (hk : k < t.perimeter) :
    let u := reroot t k
    let d := u.root
    event d (WithHoles.after d t.boundary) = event u.root (WithHoles.after u.root u.boundary) ∧
    ((WithHoles.start t.toRootedMap).peel d).holes =
      ((WithHoles.start u.toRootedMap).peel u.root).holes := by
  let u := reroot t k
  have h := (List.cons.inj ((reroot_boundary t hk).symm.trans (boundary_eq_root_cons u))).2
  have hd : u.root ∈ t.boundary := by rw [reroot_root t hk]; exact List.getElem_mem _
  constructor
  · change event u.root (WithHoles.after u.root t.boundary) =
      event u.root (WithHoles.after u.root u.boundary)
    rw [h]
  · change ((WithHoles.start t.toRootedMap).peel u.root).holes = _
    rw [peel_start_holes_root u]
    simp only [WithHoles.peel, WithHoles.start, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    rw [ite_eq_left hd]
    exact congrArg (WithHoles.peelHole u.root) h

/-- Rerooting commutes with rooted isomorphisms. -/
theorem reroot_iso {s t : Triangulation} [Finite s.Dart] [Finite t.Dart]
    (k : ℕ) (h : s.Iso t) : (reroot s k).Iso (reroot t k) := by
  obtain ⟨e⟩ := iso_mapIso h
  refine ⟨e.darts, ?_, fun d => ⟨e.edge d, e.vertex d⟩⟩
  have hstep (d : s.Dart) :
      e.darts (advance s.toRootedMap d) = advance t.toRootedMap (e.darts d) := by
    apply (Equiv.eq_symm_apply _).mpr
    change t.vertex (e.darts (s.vertex.symm (s.edge d))) = t.edge (e.darts d)
    rw [← e.vertex, Equiv.apply_symm_apply, e.edge]
  change e.darts ((advance s.toRootedMap)^[k] s.root) = (advance t.toRootedMap)^[k] t.root
  induction k with
  | zero => exact e.root
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstep, ih]

/-- Forward shifts adding to the perimeter return the original rooted isomorphism class. -/
theorem reroot_cycle (t : Triangulation) [Finite t.Dart] (i j : ℕ)
    (h : i + j = t.perimeter) :
    let u := reroot t j
    let : Finite u.Dart := ‹Finite t.Dart›
    (reroot u i).Iso t := by
  refine ⟨Equiv.refl _, ?_, fun _ => ⟨rfl, rfl⟩⟩
  change (advance t.toRootedMap)^[i] ((advance t.toRootedMap)^[j] t.root) = t.root
  rw [← Function.iterate_add_apply, h]
  exact boundary_return t.perimeter_pos

/-- The inverse shift converts a rooted reconstruction to one at boundary index k. -/
theorem inverse_shift_iso {W U : Triangulation} [Finite W.Dart] [Finite U.Dart] {q k : ℕ}
    (hk : k ≤ q) (hW : W.perimeter = q) (hU : U.perimeter = q) :
    (reroot W (q - k)).Iso U ↔ W.Iso (reroot U k) := by
  let V := reroot W (q - k)
  let Y := reroot U k
  let : Finite V.Dart := ‹Finite W.Dart›
  let : Finite Y.Dart := ‹Finite U.Dart›
  constructor
  · intro h
    have hc := reroot_cycle W k (q - k) (by omega)
    exact Triangulation.isoSetoid.iseqv.trans (Triangulation.isoSetoid.iseqv.symm hc)
      (reroot_iso k h)
  · intro h
    have hc := reroot_cycle U (q - k) k (by omega)
    exact Triangulation.isoSetoid.iseqv.trans (reroot_iso (q - k) h) hc

/-- Cyclic shift is a bijection of every finite census. -/
noncomputable def shiftCensus (n p : ℕ) (k : ℕ) (hk : k ≤ p) :
    triangulations n p ≃ triangulations n p := by
  let shift (i : ℕ) (x : triangulations n p) : triangulations n p := by
    let t := Quotient.out x.val
    obtain ⟨ht, hp, hn⟩ := out_spec x
    let : Finite t.Dart := ht
    let u := reroot t i
    exact ⟨Quotient.mk _ u, (mk_mem_triangulations_iff u n p).mpr
      ⟨ht, (reroot_size t i).1.trans hp, (reroot_size t i).2.trans hn⟩⟩
  have hinv (i j : ℕ) (hij : i + j = p) (x : triangulations n p) :
      shift i (shift j x) = x := by
    let t := Quotient.out x.val
    have := (out_spec x).1
    let u := reroot t j
    let v := Quotient.out (shift j x).val
    have hv : Finite v.Dart := (out_spec (shift j x)).1
    have hu : Finite u.Dart := ‹Finite t.Dart›
    have hIso : v.Iso u := Quotient.exact (Quotient.out_eq (shift j x).val)
    apply Subtype.ext
    apply Eq.trans _ (Quotient.out_eq x.val)
    exact Quotient.sound (Triangulation.isoSetoid.iseqv.trans (reroot_iso i hIso)
      (reroot_cycle t i j (hij.trans (out_spec x).2.1.symm)))
  exact ⟨shift k, shift (p - k), hinv _ _ (by omega), hinv _ _ (by omega)⟩

end RootStep
end PlanarMapsGrowthFragmentations
