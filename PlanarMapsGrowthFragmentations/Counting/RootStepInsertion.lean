/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Counting.RootStepContours

/-!
# Insertion of the peeled triangle
-/

@[expose] public section

open Set Equiv.Perm PercolationLooptrees.Peeling

namespace PlanarMapsGrowthFragmentations
namespace RootStep

open PeelingD2

variable {D : Type} [Fintype D] [DecidableEq D] {M : AMap D}

omit [Fintype D] in
/-- Insertion preserves the face permutation on the old interior. -/
theorem insert_face_of_internal {d : D} (hd : ¬ M.IsExt d) :
    (ins M).face (Sum.inl d) = Sum.inl (M.face d) := by
  have he : ¬ M.IsExt (M.face d) := fun h => hd ((M.isExt_face_iff _).mp h)
  have ht1 : M.face d ≠ M.t1 := fun h => he (h ▸ M.isExt_t1)
  have hX : Sum.inl (M.face d) ≠ insX M := by
    rw [insX_eq]
    by_cases h : M.face M.t2 = M.t1
    · simp [h]
    · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using h)]
      exact fun heq => he ((Sum.inl_injective heq) ▸ (M.isExt_face_iff _).mpr M.isExt_t2)
  rw [ins_face]
  change Equiv.swap (Sum.inr true) (insX M)
    (Equiv.swap (Sum.inr false) (Sum.inl M.t1) (Sum.inl (M.face d))) = _
  have hmid : Equiv.swap (Sum.inr false : D ⊕ Bool) (Sum.inl M.t1) (Sum.inl (M.face d)) =
      Sum.inl (M.face d) := Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using ht1)
  rw [hmid]
  exact Equiv.swap_apply_of_ne_of_ne (by simp) hX

/-- Inserting the triangle into a simple contour gives a simple contour. -/
theorem insert_simple (h12 : M.t1 ≠ M.t2) (hs : M.Simple) : (ins M).Simple :=
  (ins_simple_iff h12).mpr fun x y hx hy _ _ hxy => (AMap.simple_iff _).mp hs x y hx hy hxy

/-- On a simple carrier the triangle insertion makes its third vertex inner. -/
theorem insert_vInner (h12 : M.t1 ≠ M.t2) (hs : M.Simple) : (ins M).VInner :=
  (ins_vInner_iff h12).mpr fun _ hx hn h =>
    hn (((AMap.simple_iff _).mp hs _ _ M.isExt_t2 hx h).symm)

/-- Insertion has one extra inner vertex when the old contour is simple. -/
theorem insert_inner (h12 : M.t1 ≠ M.t2) (hs : M.Simple) :
    (ins M).inner = M.inner + 1 := by
  have h := ins_card_vertex (M := M)
  rw [(ins M).card_vertex_eq (insert_simple h12 hs), M.card_vertex_eq hs] at h
  have hp := ins_perim h12
  omega

/-- The newly inserted root has the new triangle on its left. -/
theorem insert_root_internal (h12 : M.t1 ≠ M.t2) : ¬ (ins M).IsExt (ins M).root := by
  rw [ins_isExt h12]
  simp [ins]

/-- Insert the peeled triangle into a triangulation with at least two boundary darts. -/
def insertTriangle (t : Triangulation) [Fintype t.Dart] [DecidableEq t.Dart]
    (hp : 2 ≤ t.perimeter) : Triangulation :=
  let M := carrier t.toRootedMap
  have h12 : M.t1 ≠ M.t2 := M.t12_of_perim (by rwa [carrier_perim])
  realize (ins M) (ins_valid (carrier_valid t) h12)
    (insert_simple h12 ((carrier_simple _).mpr t.simple))
    ((ins_tri_iff h12).mpr ((carrier_tri _).mpr t.triangle))

/-- The perimeter decreases by one, and the number of inner vertices increases by one. -/
theorem insertTriangle_size (t : Triangulation) [Fintype t.Dart] [DecidableEq t.Dart]
    (hp : 2 ≤ t.perimeter) :
    (insertTriangle t hp).perimeter + 1 = t.perimeter ∧
      (insertTriangle t hp).innerVertices = t.innerVertices + 1 := by
  let M := carrier t.toRootedMap
  have h12 : M.t1 ≠ M.t2 := M.t12_of_perim (by rwa [carrier_perim])
  rw [← carrier_perim (insertTriangle t hp).toRootedMap,
    ← carrier_inner (insertTriangle t hp).toRootedMap, ← carrier_perim t.toRootedMap,
    ← carrier_inner t.toRootedMap]
  exact ⟨ins_perim h12, insert_inner h12 ((carrier_simple _).mpr t.simple)⟩

/-- Peeling the inserted root is a growth event. -/
theorem insertTriangle_event (t : Triangulation) [Fintype t.Dart] [DecidableEq t.Dart]
    (hp : 2 ≤ t.perimeter) :
    let U := insertTriangle t hp
    event U.root (WithHoles.after U.root U.boundary) = .grow := by
  let M := carrier t.toRootedMap
  have h12 : M.t1 ≠ M.t2 := M.t12_of_perim (by rwa [carrier_perim])
  exact (event_grow_iff (insertTriangle t hp) (insert_root_internal h12)).mpr
    (insert_vInner h12 ((carrier_simple _).mpr t.simple))

end RootStep
end PlanarMapsGrowthFragmentations
