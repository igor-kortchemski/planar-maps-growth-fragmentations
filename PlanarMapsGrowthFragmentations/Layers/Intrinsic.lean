/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.Invariant

/-!
# The intrinsic height

The intrinsic height of a revealed vertex is the least length of a path of revealed edges to the
boundary. It depends on the state only: isomorphisms preserve it (`intrinsicHeight_map`). In a state
which satisfies `LayersState` it is the height (`LayersState.intrinsicHeight_eq`).
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace PeelingD2

open WithHoles

variable {T U : RootedMap} {h : WithHoles T} {j : WithHoles U}

/-- There is a path with `n` revealed edges from the origin of the dart to the boundary. Each edge
of the path is given by one of its revealed sides `y`, followed forwards or backwards. -/
def Climb (h : WithHoles T) : ℕ → T.Dart → Prop
  | 0, x => T.origin x ∈ T.boundaryVertices
  | n + 1, x => ∃ y ∈ h.sides, (T.origin y = T.origin x ∧ Climb h n (T.face y)) ∨
      (T.origin (T.face y) = T.origin x ∧ Climb h n y)

/-- The intrinsic height of the origin of a revealed side. -/
noncomputable def intrinsicHeight (h : WithHoles T) (x : T.Dart) : ℕ := sInf {n | Climb h n x}

/-- A path to the boundary is at least as long as the height. -/
theorem Climb.height_le {n : ℕ} {x : T.Dart} (hx : Climb h n x) :
    T.height (T.origin x) ≤ n := by
  induction n generalizing x with
  | zero => exact (height_eq_zero_iff.mpr hx).le
  | succ n ih =>
    obtain ⟨y, -, ⟨ho, hy⟩ | ⟨ho, hy⟩⟩ := hx
    · have h₁ := ih hy
      have h₂ := height_origin_le y
      rw [origin_face_eq_target] at h₁
      rw [← ho]
      omega
    · have h₁ := ih hy
      have h₂ := height_target_le y
      rw [origin_face_eq_target] at ho
      rw [← ho]
      omega

theorem LayersState.climb (hl : LayersState h) {n : ℕ} {x : T.Dart} (hx : x ∈ h.sides)
    (hn : T.height (T.origin x) = n) : Climb h n x := by
  induction n generalizing x with
  | zero => exact height_eq_zero_iff.mp hn
  | succ n ih =>
    obtain ⟨d, hd, ho, ht⟩ := hl.lower _ ⟨x, hx, rfl⟩ n hn
    rcases hd with hd | hd
    · exact ⟨d, hd, Or.inl ⟨ho, ih (face_mem_sides.mpr hd) (by rw [origin_face_eq_target, ht])⟩⟩
    · refine ⟨T.edge d, hd, Or.inr ⟨?_, ih hd ht⟩⟩
      rw [← vertex_eq_face_edge, origin_vertex_step, ho]

/-- **In a state of a peeling by layers, the intrinsic height is the height.** -/
theorem LayersState.intrinsicHeight_eq (hl : LayersState h) {x : T.Dart} (hx : x ∈ h.sides) :
    intrinsicHeight h x = T.height (T.origin x) :=
  le_antisymm (Nat.sInf_le (hl.climb hx rfl))
    (le_csInf ⟨_, hl.climb hx rfl⟩ fun _ hn => Climb.height_le hn)

/-! ## Invariance -/

theorem climb_map_iff (hp : 0 < T.perimeter) (hp' : 0 < U.perimeter) {f : T.Dart → U.Dart}
    (hf : IsIso f h j) (hv : Valid h) (hj : Valid j) {R R'} (hr : IsRegions h R)
    (hr' : IsRegions j R') {n : ℕ} {x : T.Dart} (hx : x ∈ h.sides) :
    Climb j n (f x) ↔ Climb h n x := by
  induction n generalizing x with
  | zero => exact (isIso_boundaryVertex_iff hp hp' hf hv hj hr hr' hx).symm
  | succ n ih =>
    have key {y : T.Dart} (hy : y ∈ h.sides) :
        ((U.origin (f y) = U.origin (f x) ∧ Climb j n (U.face (f y))) ∨
          (U.origin (U.face (f y)) = U.origin (f x) ∧ Climb j n (f y))) ↔
        ((T.origin y = T.origin x ∧ Climb h n (T.face y)) ∨
          (T.origin (T.face y) = T.origin x ∧ Climb h n y)) := by
      have hy' := face_mem_sides.mpr hy
      rw [← hf.face y hy, ih hy, ih hy', isIso_origin_eq_iff hf hv hj hr hr' hy hx,
        isIso_origin_eq_iff hf hv hj hr hr' hy' hx]
    constructor
    · rintro ⟨_, hy, h'⟩
      obtain ⟨y, hy', rfl⟩ := hf.bijOn.surjOn hy
      exact ⟨y, hy', (key hy').mp h'⟩
    · rintro ⟨y, hy, h'⟩
      exact ⟨f y, hf.bijOn.mapsTo hy, (key hy).mpr h'⟩

/-- Isomorphisms of states preserve the intrinsic heights. -/
theorem intrinsicHeight_map (hp : 0 < T.perimeter) (hp' : 0 < U.perimeter) {f : T.Dart → U.Dart}
    (hf : IsIso f h j) (hv : Valid h) (hj : Valid j) {R R'} (hr : IsRegions h R)
    (hr' : IsRegions j R') {x : T.Dart} (hx : x ∈ h.sides) :
    intrinsicHeight j (f x) = intrinsicHeight h x :=
  congrArg sInf (Set.ext fun _ => climb_map_iff hp hp' hf hv hj hr hr' hx)

/-! ## The levels of the ends of a hole dart -/

/-- The intrinsic height of the origin of a hole dart, read on its revealed right face. -/
noncomputable def originLevel (h : WithHoles T) (d : T.Dart) : ℕ := intrinsicHeight h (T.vertex d)

/-- The intrinsic height of the end of a hole dart, read on its revealed right face. -/
noncomputable def targetLevel (h : WithHoles T) (d : T.Dart) : ℕ := intrinsicHeight h (T.edge d)

theorem vertex_mem_sides {d : T.Dart} (hd : T.edge d ∈ h.sides) : T.vertex d ∈ h.sides := by
  rw [vertex_eq_face_edge]
  exact face_mem_sides.mpr hd

theorem LayersState.originLevel_eq (hl : LayersState h) {d : T.Dart} (hd : T.edge d ∈ h.sides) :
    originLevel h d = T.height (T.origin d) := by
  rw [originLevel, hl.intrinsicHeight_eq (vertex_mem_sides hd), origin_vertex_step]

theorem LayersState.targetLevel_eq (hl : LayersState h) {d : T.Dart} (hd : T.edge d ∈ h.sides) :
    targetLevel h d = T.height (T.target d) :=
  hl.intrinsicHeight_eq hd

theorem levels_across (hp : 0 < T.perimeter) (hp' : 0 < U.perimeter) {f : T.Dart → U.Dart}
    (hf : IsIso f h j) (hv : Valid h) (hj : Valid j) {R R'} (hr : IsRegions h R)
    (hr' : IsRegions j R') {d : T.Dart} (hd : T.edge d ∈ h.sides) :
    originLevel j (across f d) = originLevel h d ∧
      targetLevel j (across f d) = targetLevel h d := by
  have he : U.edge (across f d) = f (T.edge d) := U.edge_edge _
  constructor
  · rw [originLevel, originLevel, vertex_eq_face_edge, he, ← hf.face _ hd, ← vertex_eq_face_edge]
    exact intrinsicHeight_map hp hp' hf hv hj hr hr' (vertex_mem_sides hd)
  · rw [targetLevel, targetLevel, he]
    exact intrinsicHeight_map hp hp' hf hv hj hr hr' hd

end PeelingD2
end PlanarMapsGrowthFragmentations
