/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.Height
public import PlanarMapsGrowthFragmentations.Peeling.RigidityStep
public import PlanarMapsGrowthFragmentations.Peeling.Vertices

/-!
# The invariant of the peeling by layers

`LayersState h` says that each revealed vertex of positive height has a revealed edge to a lower
vertex, and that the heights on each hole take at most two consecutive values. It is preserved when
one peels a dart which starts at a lowest vertex of its hole (`LayersState.peel`), hence it holds
along every peeling by layers, frozen or not (`layersState_explore`).
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace PeelingD2

open WithHoles

/-! ## The new holes of a step -/

section Step

variable {T : Triangulation} {h : WithHoles T.toRootedMap} {R : List T.Dart → Set T.Face}
  {c : List T.Dart} {d : T.Dart}

/-- If the left face of a hole dart is revealed, the peeled hole disappears. -/
theorem peelHole_eq_nil_of_side (hr : IsRegions h R) (hv : Valid h) (hc : c ∈ h.holes)
    (hd : d ∈ c) (hs : d ∈ h.sides) : peelHole d (after d c) = [] := by
  simp [peelHole, (hr.close_iff_side hv hc hd).mpr hs]

theorem leftFace_ne_external_of_not_side (hv : Valid h) (hs : d ∉ h.sides) :
    T.leftFace d ≠ T.externalFace := by
  intro he
  apply hs
  change T.leftFace d ∈ h.faces
  rw [he]
  exact hv.external

/-- The third dart of a new triangle ends at the origin of the peeled dart. -/
theorem target_third (hf : T.leftFace d ≠ T.externalFace) :
    T.target (T.face (T.face d)) = T.origin d := by
  rw [← origin_face_eq_target, triangle_return T hf]

/-- A dart of a hole after a step: the hole is an old one, or it comes from the peeled hole `c` and
the origin of the dart is on `c` or is the third vertex of the new triangle. -/
theorem holes_peel_cases (hr : IsRegions h R) (hv : Valid h) (hc : c ∈ h.holes) (hd : d ∈ c)
    {q : List T.Dart} (hq : q ∈ (h.peel d).holes) : q ∈ h.holes ∨ d ∉ h.sides ∧ ∀ e ∈ q,
      (∃ a ∈ c, T.origin a = T.origin e) ∨ T.origin e = T.origin (T.face (T.face d)) := by
  obtain ⟨c', hc', hq⟩ := List.mem_flatMap.mp hq
  by_cases hd' : d ∈ c'
  · obtain rfl := hr.hole_unique hc hc' hd hd'
    rw [ite_eq_left hd] at hq
    have hs : d ∉ h.sides := by
      intro hs
      simp [peelHole_eq_nil_of_side hr hv hc hd hs] at hq
    refine Or.inr ⟨hs, fun e he => ?_⟩
    have hne : after d c ≠ [T.edge d] := fun hh => hs ((hr.close_iff_side hv hc hd).mp hh)
    rcases (mem_flatten_peelHole hne).mp (List.mem_flatten.mpr ⟨q, hq, he⟩) with rfl | rfl | he
    · exact Or.inr (origin_face_eq_target (T.face d)).symm
    · exact Or.inl ⟨d, hd, (target_third (leftFace_ne_external_of_not_side hv hs)).symm⟩
    · exact Or.inl ⟨e, (mem_cons_after_iff hd).mp (List.mem_cons_of_mem _ he), rfl⟩
  · rw [ite_eq_right hd', List.mem_singleton] at hq
    exact Or.inl (hq ▸ hc')

/-- The third vertex of a new triangle is on the peeled hole, or strictly inside it. -/
theorem third_vertex_cases (hr : IsRegions h R) (hv : Valid h) (hc : c ∈ h.holes) (hd : d ∈ c)
    (hs : d ∉ h.sides) : (∃ a ∈ c, T.origin a = T.origin (T.face (T.face d))) ∨
      IsInterior c (T.origin (T.face (T.face d))) := by
  apply mem_cycle_or_isInterior
  rw [leftFace_face, leftFace_face]
  exact leftFace_mem_inside hd fun he => hs ((hr.side_iff_opposite_mem hv hc hd).mpr he)

/-- When one peels at a lowest vertex of a hole, the third vertex of the new triangle is on the hole
or exactly one level above. -/
theorem third_vertex_height (hr : IsRegions h R) (hv : Valid h) (hc : c ∈ h.holes) (hd : d ∈ c)
    (hs : d ∉ h.sides) (hmin : ∀ e ∈ c, T.height (T.origin d) ≤ T.height (T.origin e)) :
    (∃ a ∈ c, T.origin a = T.origin (T.face (T.face d))) ∨
      T.height (T.origin (T.face (T.face d))) = T.height (T.origin d) + 1 := by
  refine (third_vertex_cases hr hv hc hd hs).imp_right fun hi => ?_
  have h₁ := (hr.encloses hv.external hc).height_interior hmin hi
  have h₂ := height_origin_le (T.face (T.face d))
  rw [target_third (leftFace_ne_external_of_not_side hv hs)] at h₂
  omega

/-- The heights on the new holes when one peels at a lowest vertex. -/
theorem height_holes_peel (hr : IsRegions h R) (hv : Valid h) (hc : c ∈ h.holes) (hd : d ∈ c)
    (hmin : ∀ e ∈ c, T.height (T.origin d) ≤ T.height (T.origin e))
    {q : List T.Dart} (hq : q ∈ (h.peel d).holes) : q ∈ h.holes ∨ ∀ e ∈ q,
      (∃ a ∈ c, T.origin a = T.origin e) ∨
        T.height (T.origin e) = T.height (T.origin d) + 1 := by
  refine (holes_peel_cases hr hv hc hd hq).imp_right fun ⟨hs, hq⟩ e he => ?_
  rcases hq e he with h' | h'
  · exact Or.inl h'
  · rw [h']
    exact third_vertex_height hr hv hc hd hs hmin

end Step

/-! ## The invariant -/

/-- The invariant of the peeling by layers. -/
structure LayersState {T : RootedMap} (h : WithHoles T) : Prop where
  /-- A revealed vertex of height `k + 1` has a revealed edge to a vertex of height `k`. -/
  lower : ∀ x ∈ h.vertices, ∀ k, T.height x = k + 1 →
    ∃ d, (d ∈ h.sides ∨ T.edge d ∈ h.sides) ∧ T.origin d = x ∧ T.height (T.target d) = k
  /-- The heights on a hole take at most two values, which are consecutive. -/
  flat : ∀ c ∈ h.holes, ∃ s, ∀ e ∈ c, T.height (T.origin e) = s ∨ T.height (T.origin e) = s + 1

theorem LayersState.start (T : Triangulation) : LayersState (start T.toRootedMap) := by
  constructor
  · rintro x ⟨d, hd, rfl⟩ k hk
    have h0 : T.height (T.origin d) = 0 := height_eq_zero_iff.mpr ⟨d, rfl, hd⟩
    omega
  · intro c hc
    obtain rfl : c = T.boundary := List.mem_singleton.mp hc
    exact ⟨0, fun e he => Or.inl (height_boundary T.perimeter_pos he)⟩

variable {T : Triangulation} {h : WithHoles T.toRootedMap} {R : List T.Dart → Set T.Face}
  {c : List T.Dart} {d : T.Dart}

/-- If `d` starts at a lowest vertex of its hole, of height `r`, all the heights on this hole are
`r` or `r + 1`. -/
theorem LayersState.height_hole (hl : LayersState h) (hc : c ∈ h.holes) (hd : d ∈ c)
    (hmin : ∀ e ∈ c, T.height (T.origin d) ≤ T.height (T.origin e)) {e : T.Dart} (he : e ∈ c) :
    T.height (T.origin e) = T.height (T.origin d) ∨
      T.height (T.origin e) = T.height (T.origin d) + 1 := by
  obtain ⟨s, hs⟩ := hl.flat c hc
  have h₁ := hs d hd
  have h₂ := hs e he
  have h₃ := hmin e he
  omega

/-- **One step.** The invariant is preserved when one peels a dart which starts at a lowest vertex
of its hole. -/
theorem LayersState.peel (hl : LayersState h) (hr : IsRegions h R) (hv : Valid h)
    (hc : c ∈ h.holes) (hd : d ∈ c)
    (hmin : ∀ e ∈ c, T.height (T.origin d) ≤ T.height (T.origin e)) : LayersState (h.peel d) := by
  constructor
  · intro x hx k hk
    have hold (hx : x ∈ h.vertices) : ∃ a, (a ∈ (h.peel d).sides ∨ T.edge a ∈ (h.peel d).sides) ∧
        T.origin a = x ∧ T.height (T.target a) = k := by
      obtain ⟨a, ha, ha'⟩ := hl.lower x hx k hk
      exact ⟨a, ha.imp (sides_subset_peel h d ·) (sides_subset_peel h d ·), ha'⟩
    by_cases hs : d ∈ h.sides
    · rw [vertices_peel_of_side hs] at hx
      exact hold hx
    rw [vertices_peel hv hc hd] at hx
    rcases hx with rfl | hx
    · rcases third_vertex_height hr hv hc hd hs hmin with ⟨a, ha, ho⟩ | hw
      · exact hold (ho ▸ hv.origin_mem_vertices hc ha)
      · refine ⟨T.face (T.face d), Or.inl ?_, rfl, ?_⟩
        · exact face_mem_sides.mpr (face_mem_sides.mpr (mem_sides_peel.mpr (Or.inl rfl)))
        · rw [target_third (leftFace_ne_external_of_not_side hv hs)]
          omega
    · exact hold hx
  · intro q hq
    rcases height_holes_peel hr hv hc hd hmin hq with hq | hq
    · exact hl.flat q hq
    · refine ⟨T.height (T.origin d), fun e he => ?_⟩
      rcases hq e he with ⟨a, ha, ho⟩ | h'
      · exact ho ▸ hl.height_hole hc hd hmin ha
      · exact Or.inr h'

/-! ## Along an exploration -/

theorem explore_succ_of_some {A : PeelingAlgorithm} {n : ℕ}
    (hn : A.next T (A.explore T n) = some d) : A.explore T (n + 1) = (A.explore T n).peel d := by
  simp only [PeelingAlgorithm.explore, hn]

theorem explore_succ_of_none {A : PeelingAlgorithm} {n : ℕ}
    (hn : A.next T (A.explore T n) = none) : A.explore T (n + 1) = A.explore T n := by
  simp only [PeelingAlgorithm.explore, hn]

/-- The invariant holds along every exploration which peels at lowest vertices of the holes. It is
enough to know this for the states which satisfy the invariant. -/
theorem layersState_explore_of (hR : ReachableRegions) (A : PeelingAlgorithm) (T : Triangulation)
    (hA : ∀ n, LayersState (A.explore T n) → ∀ d, A.next T (A.explore T n) = some d →
      ∀ c ∈ (A.explore T n).holes, d ∈ c →
        ∀ e ∈ c, T.height (T.origin d) ≤ T.height (T.origin e)) (n : ℕ) :
    LayersState (A.explore T n) := by
  induction n with
  | zero => exact LayersState.start T
  | succ n ih =>
    cases hn : A.next T (A.explore T n) with
    | none => rwa [explore_succ_of_none hn]
    | some d =>
      rw [explore_succ_of_some hn]
      have hh := explore_reachable A T n
      obtain ⟨R, hr⟩ := hR T _ hh
      obtain ⟨c, hc, hd⟩ := A.mem_hole _ _ _ hn
      exact ih.peel hr (valid_of_reachable hh) hc hd (hA n ih d hn c hc hd)

/-- A peeling by layers peels at a lowest vertex among all the active holes. -/
theorem IsLayersFrozenBelow.next_spec {A : PeelingAlgorithm} {b : ℝ}
    (hA : A.IsLayersFrozenBelow b) (hR : ReachableRegions) {n : ℕ}
    (hn : A.next T (A.explore T n) = some d) (hc : c ∈ (A.explore T n).holes) (hd : d ∈ c) :
    b ≤ c.length ∧ ∀ c' ∈ (A.explore T n).holes, b ≤ c'.length →
      ∀ e ∈ c', T.height (T.origin d) ≤ T.height (T.origin e) := by
  have h := hA T n
  simp only [hn] at h
  obtain ⟨hm, hmin, -⟩ := h
  obtain ⟨R, hr⟩ := hR T _ (explore_reachable A T n)
  obtain ⟨c', hc', hd'⟩ := List.mem_flatten.mp hm
  obtain ⟨hc', hb⟩ := List.mem_filter.mp hc'
  obtain rfl := hr.hole_unique hc hc' hd hd'
  refine ⟨by simpa using hb, fun q hq hbq e he => hmin e ?_⟩
  exact List.mem_flatten.mpr ⟨q, List.mem_filter.mpr ⟨hq, by simpa using hbq⟩, he⟩

/-- **The invariant holds along every peeling by layers**, frozen or not. -/
theorem layersState_explore (hR : ReachableRegions) {A : PeelingAlgorithm} {b : ℝ}
    (hA : A.IsLayersFrozenBelow b) (T : Triangulation) (n : ℕ) : LayersState (A.explore T n) := by
  refine layersState_explore_of hR A T (fun n _ d hn c hc hd => ?_) n
  have h := IsLayersFrozenBelow.next_spec hA hR hn hc hd
  exact h.2 c hc h.1

end PeelingD2
end PlanarMapsGrowthFragmentations
