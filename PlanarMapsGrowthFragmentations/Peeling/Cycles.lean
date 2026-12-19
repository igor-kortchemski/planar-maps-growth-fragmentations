/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Data.List.TakeWhile
public import PlanarMapsGrowthFragmentations.Peeling.Invariants

/-!
# The cyclic walks of the peeling exploration

Simplicity of each individual boundary follows from the vertex used to split it.
The incidence between different boundaries requires the ambient embedding.
-/

@[expose] public section

open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace PeelingD2

variable {T : RootedMap}

/-- A list of darts followed from `x` to `y`. -/
inductive Walk : T.Vertex → List T.Dart → T.Vertex → Prop
  | nil (x : T.Vertex) : Walk x [] x
  | cons (d : T.Dart) {l : List T.Dart} {y : T.Vertex} :
      Walk (T.target d) l y → Walk (T.origin d) (d :: l) y

/-- A nonempty closed walk whose darts start at distinct vertices. -/
structure SimpleCycle (c : List T.Dart) : Prop where
  nonempty : c ≠ []
  closed : ∃ x, Walk x c x
  distinct_origins : (c.map T.origin).Nodup

private theorem walk_cons_iff {d : T.Dart} {l : List T.Dart} {x y : T.Vertex} :
    Walk x (d :: l) y ↔ x = T.origin d ∧ Walk (T.target d) l y := by
  constructor
  · intro h
    cases h with
    | cons _ h => exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩
    exact .cons _ h

private theorem walk_append {x y : T.Vertex} {l m : List T.Dart} :
    Walk x (l ++ m) y ↔ ∃ z, Walk x l z ∧ Walk z m y := by
  induction l generalizing x with
  | nil =>
    simp only [List.nil_append]
    exact ⟨fun h => ⟨x, .nil _, h⟩, fun ⟨_, hx, hy⟩ => by cases hx; exact hy⟩
  | cons d l ih =>
    simp only [List.cons_append, walk_cons_iff, ih]
    aesop

private theorem closed_rotate {c : List T.Dart} {n : ℕ} (hn : n ≤ c.length)
    (hc : ∃ x, Walk x c x) : ∃ x, Walk x (c.rotate n) x := by
  obtain ⟨x, hx⟩ := hc
  rw [← List.take_append_drop n c] at hx
  obtain ⟨z, hf, hb⟩ := walk_append.mp hx
  rw [List.rotate_eq_drop_append_take hn]
  exact ⟨z, walk_append.mpr ⟨x, hb, hf⟩⟩

private theorem origin_vertex (d : T.Dart) : T.origin (T.vertex d) = T.origin d :=
  Quotient.sound ((Equiv.Perm.SameCycle.refl _ _).apply_left)

private theorem origin_face (d : T.Dart) : T.origin (T.face d) = T.target d :=
  origin_vertex (T.edge d)

private theorem target_across (d : T.Dart) : T.target (T.edge d) = T.origin d := by
  change T.origin (T.edge (T.edge d)) = _
  rw [T.edge_edge]

/-- Rotating a simple cycle to a specified dart preserves its closure and simplicity. -/
theorem SimpleCycle.rotate_at {c : List T.Dart} {d : T.Dart}
    (hc : SimpleCycle c) (hd : d ∈ c) : SimpleCycle (d :: WithHoles.after d c) := by
  rw [cons_after hd]
  refine ⟨?_, closed_rotate (List.idxOf_lt_length_of_mem hd).le hc.closed, ?_⟩
  · exact fun he => List.not_mem_nil (he ▸ List.mem_rotate.mpr hd)
  · rw [List.map_rotate, List.nodup_rotate]
    exact hc.distinct_origins

private theorem partition_walk {d : T.Dart} {l : List T.Dart} {v : T.Vertex}
    (hw : Walk (T.target d) l (T.origin d))
    (hv : ∃ e ∈ d :: l, T.origin e = v) :
    Walk (T.target d) (l.takeWhile (T.origin · ≠ v)) v ∧
      Walk v (l.dropWhile (T.origin · ≠ v)) (T.origin d) := by
  let P : T.Dart → Bool := fun e => decide (T.origin e ≠ v)
  have he := List.takeWhile_append_dropWhile (p := P) (l := l)
  have hw' : Walk (T.target d) (l.takeWhile P ++ l.dropWhile P) (T.origin d) := by
    rwa [he]
  obtain ⟨z, hf, hb⟩ := walk_append.mp hw'
  have hz : z = v := by
    cases ht : l.dropWhile P with
    | nil =>
      rw [ht] at hb
      cases hb
      obtain ⟨e, he, hv⟩ := hv
      rcases List.mem_cons.mp he with rfl | hel
      · exact hv
      · have := List.dropWhile_eq_nil_iff.mp ht e hel
        simp [P, hv] at this
    | cons x xs =>
      have hz := (walk_cons_iff.mp (ht ▸ hb)).1
      have hlen : 0 < (l.dropWhile P).length := by simp [ht]
      have hget : (l.dropWhile P)[0] = x := List.getElem_of_eq ht hlen
      have hfail := List.dropWhile_get_zero_not (p := P) l hlen
      simp only [List.get_eq_getElem, hget] at hfail
      simpa [P, hz] using hfail
  rw [hz] at hf hb
  exact ⟨hf, hb⟩

/-- The replacement boundaries of a simple cycle are simple cycles. -/
theorem simpleCycle_peelHole {c l : List T.Dart} {d : T.Dart}
    (hs : SimpleCycle (d :: l)) (hc : c ∈ WithHoles.peelHole d l)
    (ht : l ≠ [T.edge d] → T.face (T.face (T.face d)) = d) : SimpleCycle c := by
  let a := T.face d
  let b := T.face a
  let v := T.origin b
  let P : T.Dart → Bool := fun e => decide (T.origin e ≠ v)
  have ha : T.origin (T.edge a) = v := (origin_face a).symm
  have hb : T.origin (T.edge b) = T.target b := rfl
  have hat : T.target (T.edge a) = T.target d := (target_across a).trans (origin_face d)
  have hbt : T.target (T.edge b) = v := target_across b
  have hcycle {x : T.Vertex} (hx : Walk x (d :: l) x) :
      Walk (T.target d) l (T.origin d) := by
    obtain ⟨rfl, hw⟩ := walk_cons_iff.mp hx
    exact hw
  obtain ⟨x, hx⟩ := hs.closed
  have hw := hcycle hx
  have hl : (l.map T.origin).Nodup := (List.nodup_cons.mp hs.distinct_origins).2
  have hl' : T.origin d ∉ l.map T.origin := (List.nodup_cons.mp hs.distinct_origins).1
  -- Closure of the peeled face supplies the last endpoint of its third side.
  by_cases hclose : l = [T.edge d]
  · simp [WithHoles.peelHole, hclose] at hc
  have hbo : T.origin (T.edge b) = T.origin d := hb.trans ((origin_face b).symm.trans
    (congrArg T.origin (ht hclose)))
  simp only [WithHoles.peelHole, ite_eq_right hclose] at hc
  split at hc
  · rename_i hthird
    obtain ⟨hlf, hlb⟩ := partition_walk hw hthird
    have hs₁ : List.Sublist (l.takeWhile P) l := List.takeWhile_sublist P
    have hs₂ : List.Sublist (l.dropWhile P) l := List.dropWhile_sublist P
    have hn₁ : v ∉ (l.takeWhile P).map T.origin := by
      intro hm
      obtain ⟨e, he, h⟩ := List.mem_map.mp hm
      have hh := List.mem_takeWhile_imp he
      simp [P, h] at hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · refine ⟨by simp, ⟨v, walk_cons_iff.mpr ⟨ha.symm, hat.symm ▸ hlf⟩⟩, ?_⟩
      exact List.nodup_cons.mpr ⟨ha ▸ hn₁, hl.sublist (hs₁.map _)⟩
    · refine ⟨by simp, ⟨T.origin d, walk_cons_iff.mpr ⟨hbo.symm, hbt.symm ▸ hlb⟩⟩, ?_⟩
      exact List.nodup_cons.mpr ⟨hbo ▸ fun h => hl' ((hs₂.map T.origin).subset h),
        hl.sublist (hs₂.map _)⟩
  · rename_i hthird
    obtain rfl := List.mem_singleton.mp hc
    refine ⟨by simp, ⟨T.origin d, ?_⟩, ?_⟩
    · apply walk_cons_iff.mpr
      refine ⟨hbo.symm, walk_cons_iff.mpr ⟨hbt.trans ha.symm, hat.symm ▸ hw⟩⟩
    · have hnot : v ∉ (d :: l).map T.origin := by
        intro hm
        obtain ⟨e, he, hh⟩ := List.mem_map.mp hm
        exact hthird ⟨e, he, hh⟩
      have hn : v ≠ T.origin d ∧ v ∉ l.map T.origin := by
        simpa [eq_comm] using hnot
      change ((T.edge b :: T.edge a :: l).map T.origin).Nodup
      simp only [List.map_cons, hbo, ha, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨Ne.symm hn.1, hl'⟩, hn.2, hl⟩

private theorem walk_iterate (s : T.Dart → T.Dart)
    (hs : ∀ d, T.origin (s d) = T.target d) (d : T.Dart) (n : ℕ) :
    Walk (T.origin d) (List.iterate s d n) (T.origin (s^[n] d)) := by
  induction n generalizing d with
  | zero => exact Walk.nil _
  | succ n ih =>
    change Walk (T.origin d) (d :: List.iterate s (s d) n) (T.origin (s^[n + 1] d))
    rw [Function.iterate_succ_apply]
    exact .cons _ (hs d ▸ ih (s d))

/-- The initial boundary of a triangulation is a simple cycle. -/
theorem simpleCycle_boundary (T₀ : Triangulation) : SimpleCycle T₀.boundary := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [RootedMap.boundary] using T₀.perimeter_pos.ne'
  · let s (d : T₀.Dart) := T₀.vertex.symm (T₀.edge d)
    have hs (d : T₀.Dart) : T₀.origin (s d) = T₀.target d := by
      exact Quotient.sound (Equiv.Perm.sameCycle_symm_apply_left.mpr (.refl _ _))
    have hw := walk_iterate s hs T₀.root T₀.perimeter
    have hr : s^[T₀.perimeter] T₀.root = T₀.root := boundary_return T₀.perimeter_pos
    rw [hr] at hw
    exact ⟨T₀.origin T₀.root, hw⟩
  · apply (boundary_nodup T₀.perimeter_pos).map_on
    intro d hd e he ho
    have hm (x : T₀.Dart) (hx : x ∈ T₀.boundary) :
        T₀.face (T₀.edge x) ∈ {y | T₀.leftFace y = T₀.externalFace} := by
      simpa only [Set.mem_ofPred_eq, leftFace_face] using (boundary_mem T₀.perimeter_pos x).mp hx
    apply T₀.edge.injective
    apply T₀.face.injective
    apply T₀.simple (hm _ hd) (hm _ he)
    simpa only [origin_face, RootedMap.target, T₀.edge_edge] using ho

/-- A simple cycle cannot repeat a dart. -/
theorem SimpleCycle.nodup {c : List T.Dart} (hc : SimpleCycle c) : c.Nodup :=
  hc.distinct_origins.of_map T.origin

/-- Reachable cycles are simple if every revealed hole dart belongs to a trivial hole. -/
theorem simpleCycle_of_reachable {T₀ : Triangulation} {H : WithHoles T₀.toRootedMap}
    (htrivial : ∀ {h : WithHoles T₀.toRootedMap}, h.Reachable → ∀ c ∈ h.holes,
      ∀ d ∈ c, d ∈ h.sides → WithHoles.after d c = [T₀.edge d])
    (hh : H.Reachable) : ∀ c ∈ H.holes, SimpleCycle c := by
  induction hh with
  | start =>
    intro c hc
    obtain rfl : c = T₀.boundary := List.mem_singleton.mp hc
    exact simpleCycle_boundary T₀
  | peel h d hh _ ih =>
    intro c hc
    obtain ⟨q, hq, hc⟩ := List.mem_flatMap.mp hc
    by_cases hd : d ∈ q
    · rw [ite_eq_left hd] at hc
      refine simpleCycle_peelHole ((ih q hq).rotate_at hd) hc (fun hne => ?_)
      apply triangle_return
      intro he
      apply hne
      apply htrivial hh q hq d hd
      change T₀.leftFace d ∈ h.faces
      rw [he]
      exact (valid_of_reachable hh).external
    · rw [ite_eq_right hd, List.mem_singleton] at hc
      exact hc ▸ ih q hq

end PeelingD2
end PlanarMapsGrowthFragmentations
