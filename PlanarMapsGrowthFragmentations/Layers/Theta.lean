/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.Invariant

/-!
# The state of a peeling by layers at the time `θ_r`

Before `θ_r`, a peeling by layers peels darts which start below height `r`; the faces that it
reveals belong to the ball `B_r`, which is finite, so `θ_r` is finite. `BallState r h` collects the
properties of the state at `θ_r` from which one recovers the ball (`ballState_theta`).
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace PeelingD2

open WithHoles

/-! ## Glued edges after a step -/

section Glued

variable {T : Triangulation} {h : WithHoles T.toRootedMap} {R : List T.Dart → Set T.Face}
  {c : List T.Dart} {d e : T.Dart}

/-- A hole dart stays on a hole unless its edge is peeled. -/
theorem onHole_peel_of_ne (he : OnHole h e) (h₁ : e ≠ d) (h₂ : e ≠ T.edge d) :
    OnHole (h.peel d) e := by
  obtain ⟨q, hq, heq⟩ := he
  by_cases hdq : d ∈ q
  · have hh := (List.mem_cons.mp ((mem_cons_after_iff hdq).mpr heq)).resolve_left h₁
    have hn : after d q ≠ [T.edge d] := fun he => h₂ (by simpa [he] using hh)
    obtain ⟨r, hr, hm⟩ := List.mem_flatten.mp
      ((mem_flatten_peelHole hn).mpr (Or.inr (Or.inr hh)))
    exact ⟨r, List.mem_flatMap.mpr ⟨q, hq, by simpa only [ite_eq_left hdq] using hr⟩, hm⟩
  · exact ⟨q, List.mem_flatMap.mpr ⟨q, hq, by simp [hdq]⟩, heq⟩

/-- The two other edges of a new triangle are on the new holes. -/
theorem onHole_peel_new (hr : IsRegions h R) (hv : Valid h) (hc : c ∈ h.holes) (hd : d ∈ c)
    (hs : d ∉ h.sides) (he : e = T.edge (T.face d) ∨ e = T.edge (T.face (T.face d))) :
    OnHole (h.peel d) e := by
  have hn : after d c ≠ [T.edge d] := fun he => hs ((hr.close_iff_side hv hc hd).mp he)
  obtain ⟨q, hq, hm⟩ := List.mem_flatten.mp
    ((mem_flatten_peelHole hn).mpr (he.elim Or.inl (Or.inr ∘ Or.inl)))
  exact ⟨q, List.mem_flatMap.mpr ⟨c, hc, by simpa only [ite_eq_left hd] using hq⟩, hm⟩

/-- **A step glues the peeled edge only.** -/
theorem glued_of_glued_peel (hr : IsRegions h R) (hv : Valid h) (hc : c ∈ h.holes) (hd : d ∈ c)
    (he : Glued (h.peel d) e) : e = d ∨ e = T.edge d ∨ Glued h e := by
  by_cases h₁ : e = d
  · exact Or.inl h₁
  by_cases h₂ : e = T.edge d
  · exact Or.inr (Or.inl h₂)
  have h₁' : T.edge e ≠ T.edge d := fun hh => h₁ (T.edge.injective hh)
  have h₂' : T.edge e ≠ d := fun hh => h₂ (by rw [← hh, T.edge_edge])
  have old {a : T.Dart} (ha : a ∈ (h.peel d).sides) (had : a ≠ d)
      (hn : ¬ OnHole (h.peel d) (T.edge a)) : a ∈ h.sides := by
    by_contra hna
    have hs : d ∉ h.sides := fun hs => hna (sides_peel_of_side hs ▸ ha)
    rw [sides_peel_of_not_side hv hs] at ha
    rcases ha.resolve_left hna with rfl | rfl | rfl
    · exact had rfl
    · exact hn (onHole_peel_new hr hv hc hd hs (Or.inl rfl))
    · exact hn (onHole_peel_new hr hv hc hd hs (Or.inr rfl))
  obtain ⟨hs, hs', hn, hn'⟩ := he
  exact Or.inr (Or.inr ⟨old hs h₁ hn', old hs' h₂' (by rwa [T.edge_edge]),
    fun ho => hn (onHole_peel_of_ne ho h₁ h₂), fun ho => hn' (onHole_peel_of_ne ho h₂' h₁')⟩)

/-- No edge is glued at the start. -/
theorem not_glued_start (T : Triangulation) (e : T.Dart) : ¬ Glued (start T.toRootedMap) e := by
  rintro ⟨hs, -, -, hn⟩
  apply hn
  refine ⟨T.boundary, List.mem_singleton_self _, (boundary_mem T.perimeter_pos _).mpr ?_⟩
  rw [T.edge_edge]
  exact hs

end Glued

/-! ## States below a level -/

/-- The state arises from peeling darts which start below height `r`. -/
structure BelowLevel {T : RootedMap} (r : ℕ) (h : WithHoles T) : Prop where
  faces : h.faces ⊆ T.ballFaces r
  holes : ∀ c ∈ h.holes, ∀ e ∈ c, T.height (T.origin e) ≤ r
  glued : ∀ e, Glued h e → T.height (T.origin e) < r ∨ T.height (T.target e) < r

/-- The state of a peeling by layers at the time `θ_r`: it arises from peeling darts which start
below height `r`, and there is no such dart on the holes any more. -/
structure BallState {T : RootedMap} (r : ℕ) (h : WithHoles T) : Prop extends BelowLevel r h where
  above : ∀ c ∈ h.holes, ∀ e ∈ c, r ≤ T.height (T.origin e)

/-- At the time `θ_r` the heights on the holes are equal to `r`. -/
theorem BallState.height_eq {T : RootedMap} {r : ℕ} {h : WithHoles T} (hb : BallState r h)
    {c : List T.Dart} (hc : c ∈ h.holes) {e : T.Dart} (he : e ∈ c) :
    T.height (T.origin e) = r :=
  le_antisymm (hb.holes c hc e he) (hb.above c hc e he)

theorem BelowLevel.start (T : Triangulation) (r : ℕ) : BelowLevel r (start T.toRootedMap) := by
  refine ⟨?_, ?_, fun e he => (not_glued_start T e he).elim⟩
  · exact Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
  · intro c hc e he
    obtain rfl : c = T.boundary := List.mem_singleton.mp hc
    rw [height_boundary T.perimeter_pos he]
    exact Nat.zero_le r

variable {T : Triangulation} {h : WithHoles T.toRootedMap} {R : List T.Dart → Set T.Face}
  {c : List T.Dart} {d : T.Dart} {r : ℕ}

theorem BelowLevel.peel (hb : BelowLevel r h) (hr : IsRegions h R) (hv : Valid h)
    (hc : c ∈ h.holes) (hd : d ∈ c) (hlt : T.height (T.origin d) < r) :
    BelowLevel r (h.peel d) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Set.insert_subset (Or.inr ⟨d, rfl, hlt⟩) hb.faces
  · intro q hq e he
    rcases holes_peel_cases hr hv hc hd hq with hq | ⟨hs, hq⟩
    · exact hb.holes q hq e he
    · rcases hq e he with ⟨a, ha, ho⟩ | ho
      · exact ho ▸ hb.holes c hc a ha
      · have h' := height_origin_le (T.face (T.face d))
        rw [target_third (leftFace_ne_external_of_not_side hv hs)] at h'
        rw [ho]
        omega
  · intro e he
    rcases glued_of_glued_peel hr hv hc hd he with rfl | rfl | he
    · exact Or.inl hlt
    · refine Or.inr ?_
      rwa [show T.target (T.edge d) = T.origin d from congrArg T.origin (T.edge_edge d)]
    · exact hb.glued e he

/-! ## The peeling by layers until `θ_r` -/

theorem IsLayers.holes_of_next_none {A : PeelingAlgorithm} (hA : A.IsLayers) {n : ℕ}
    (hn : A.next T (A.explore T n) = none) : (A.explore T n).holes = [] := by
  have h := hA T n
  simp only [hn] at h
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c hc
  have := List.filter_eq_nil_iff.mp h c hc
  simp at this

/-- While a vertex of a hole is below height `r`, a peeling by layers peels a dart which starts
below height `r`. -/
theorem IsLayers.next_of_lt (hR : ReachableRegions) {A : PeelingAlgorithm} (hA : A.IsLayers)
    {n : ℕ} (hn : ¬ ∀ c ∈ (A.explore T n).holes, ∀ e ∈ c, r ≤ T.height (T.origin e)) :
    ∃ d, A.next T (A.explore T n) = some d ∧ T.height (T.origin d) < r := by
  push Not at hn
  obtain ⟨c, hc, e, he, hlt⟩ := hn
  cases hd : A.next T (A.explore T n) with
  | none => simp [IsLayers.holes_of_next_none hA hd] at hc
  | some d =>
    obtain ⟨q, hq, hdq⟩ := A.mem_hole _ _ _ hd
    have hs := IsLayersFrozenBelow.next_spec hA hR hd hq hdq
    exact ⟨d, rfl, (hs.2 c hc (Nat.cast_nonneg _) e he).trans_lt hlt⟩

theorem belowLevel_explore (hR : ReachableRegions) {A : PeelingAlgorithm} (hA : A.IsLayers)
    {n : ℕ} (hn : ∀ m < n, ¬ ∀ c ∈ (A.explore T m).holes, ∀ e ∈ c, r ≤ T.height (T.origin e)) :
    BelowLevel r (A.explore T n) := by
  induction n with
  | zero => exact BelowLevel.start T r
  | succ n ih =>
    obtain ⟨d, hd, hlt⟩ := IsLayers.next_of_lt hR hA (hn n (Nat.lt_succ_self n))
    have hh := explore_reachable A T n
    obtain ⟨R, hr⟩ := hR T _ hh
    obtain ⟨c, hc, hdc⟩ := A.mem_hole _ _ _ hd
    rw [explore_succ_of_some hd]
    exact (ih fun m hm => hn m (hm.trans (Nat.lt_succ_self n))).peel hr
      (valid_of_reachable hh) hc hdc hlt

/-- Peeling a dart with a revealed left face removes its hole. -/
theorem length_holes_peel_of_side (hr : IsRegions h R) (hv : Valid h) (hc : c ∈ h.holes)
    (hd : d ∈ c) (hs : d ∈ h.sides) : (h.peel d).holes.length < h.holes.length := by
  obtain ⟨p, q, hpq⟩ := List.append_of_mem hc
  rw [peel_holes_append hr hpq hd, peelHole_eq_nil_of_side hr hv hc hd hs, hpq]
  simp

/-- **The time `θ_r` is finite**: there is a time when all the holes are at height at least `r`. -/
theorem exists_holes_above (hR : ReachableRegions) {A : PeelingAlgorithm} (hA : A.IsLayers)
    (T : Triangulation) (r : ℕ) :
    ∃ n, ∀ c ∈ (A.explore T n).holes, ∀ e ∈ c, r ≤ T.height (T.origin e) := by
  by_contra hcon
  have hn := not_exists.mp hcon
  let rank (n : ℕ) := ((T.ballFaces r \ (A.explore T n).faces).ncard, (A.explore T n).holes.length)
  have wf : WellFounded (Prod.Lex Nat.lt Nat.lt) := (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
  obtain ⟨_, ⟨n, rfl⟩, hmin⟩ := wf.has_min (Set.range rank) (Set.range_nonempty _)
  apply hmin (rank (n + 1)) (Set.mem_range_self _)
  obtain ⟨d, hd, hlt⟩ := IsLayers.next_of_lt hR hA (hn n)
  have hh := explore_reachable A T n
  have hv := valid_of_reachable hh
  obtain ⟨R, hr⟩ := hR T _ hh
  obtain ⟨c, hc, hdc⟩ := A.mem_hole _ _ _ hd
  change Prod.Lex Nat.lt Nat.lt ((T.ballFaces r \ (A.explore T (n + 1)).faces).ncard,
    (A.explore T (n + 1)).holes.length) ((T.ballFaces r \ (A.explore T n).faces).ncard,
    (A.explore T n).holes.length)
  rw [explore_succ_of_some hd]
  by_cases hs : d ∈ (A.explore T n).sides
  · rw [show ((A.explore T n).peel d).faces = (A.explore T n).faces from Set.insert_eq_of_mem hs]
    exact Prod.Lex.right _ (length_holes_peel_of_side hr hv hc hdc hs)
  · apply Prod.Lex.left
    refine Set.ncard_lt_ncard ?_ ((finite_ballFaces T.perimeter_pos r).sdiff)
    refine Set.ssubset_iff_of_subset
      (Set.sdiff_subset_sdiff_right (Set.subset_insert _ _)) |>.mpr ⟨T.leftFace d, ?_, ?_⟩
    · exact ⟨Or.inr ⟨d, rfl, hlt⟩, hs⟩
    · exact fun hm => hm.2 (Set.mem_insert _ _)

/-- **The state at the time `θ_r`.** -/
theorem ballState_theta (hR : ReachableRegions) {A : PeelingAlgorithm} (hA : A.IsLayers)
    (T : Triangulation) (r : ℕ) : ∃ n : ℕ, A.theta r T = n ∧
      A.exploreAt T (A.theta r T) = A.explore T n ∧ BallState r (A.explore T n) := by
  have he := exists_holes_above hR hA T r
  let n := @Nat.find _ (fun _ => Classical.propDecidable _) he
  have hspec := @Nat.find_spec _ (fun _ => Classical.propDecidable _) he
  have hmin (m : ℕ) (hm : m < n) := @Nat.find_min _ (fun _ => Classical.propDecidable _) he m hm
  have ht : A.theta r T = (n : WithTop ℕ) := by
    unfold PeelingAlgorithm.theta firstTime
    rw [dite_eq_left he]
  exact ⟨n, ht, by rw [ht]; rfl, belowLevel_explore hR hA hmin, hspec⟩

end PeelingD2
end PlanarMapsGrowthFragmentations
