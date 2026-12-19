/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.Algorithm
public import PlanarMapsGrowthFragmentations.Peeling.ReachableRegions

/-!
# Dependence of a flat-layer tie on the explored state

The selector can use the number of revealed sides and the ordered list of hole perimeters
when all active darts are flat at height zero. Such a choice can use information from other
holes while still respecting peeling by layers.
-/

@[expose] public section

open scoped Classical

namespace PlanarMapsGrowthFragmentations.Corollary18Node

open WithHoles PeelingD2

/-- Every current boundary dart has both endpoints at intrinsic height zero. -/
def flatAtZero {T : RootedMap} (h : WithHoles T) : Prop :=
  ∀ d ∈ activeDarts 0 h, originLevel h d = 0 ∧ targetLevel h d = 0

/-- Choose a dart by its index in the ordered list of current boundaries. -/
noncomputable def flatIndex {T : RootedMap} (h : WithHoles T)
    (select : ℕ → List ℕ → ℕ) : Option T.Dart :=
  (activeDarts 0 h)[select h.sides.ncard (h.holes.map List.length)]?

/-- A peeling algorithm with a freely specified history-dependent index on a flat layer.
Out-of-range indices use the usual layer priority. -/
noncomputable def flatTieAlgorithm (select : ℕ → List ℕ → ℕ) : PeelingAlgorithm where
  next _ h :=
    if flatAtZero h ∧ (flatIndex h select).isSome then
      flatIndex h select
    else (layersCandidates 0 h).head?
  mem_hole T h d hd := by
    split at hd
    · obtain ⟨c, hc, _, hdc⟩ := mem_activeDarts.mp (List.mem_of_getElem? hd)
      exact ⟨c, hc, hdc⟩
    · obtain ⟨c, hc, _, hdc⟩ := mem_activeDarts.mp
        (mem_activeDarts_of_candidate (List.mem_of_head? hd))
      exact ⟨c, hc, hdc⟩
  next_eq T U h j f hh hj hf := by
    obtain ⟨R, hr⟩ := reachableRegions T h hh
    obtain ⟨S, hs⟩ := reachableRegions U j hj
    have hv := valid_of_reachable hh
    have hv' := valid_of_reachable hj
    have hactive : activeDarts 0 j = (activeDarts 0 h).map (across f) := by
      simp [activeDarts, hf.holes, List.filter_map, List.map_flatten, Function.comp_def]
    have hflat : flatAtZero j ↔ flatAtZero h := by
      unfold flatAtZero
      rw [hactive, List.forall_mem_map]
      refine forall₂_congr fun d hd => ?_
      obtain ⟨c, hc, _, hdc⟩ := mem_activeDarts.mp hd
      obtain ⟨ho, ht⟩ := levels_across T.perimeter_pos U.perimeter_pos hf hv hv' hr hs
        (hv.right_side c hc d hdc)
      rw [ho, ht]
    have hsize : j.holes.map List.length = h.holes.map List.length := by
      rw [hf.holes, List.map_map]
      simp [Function.comp_def]
    have hindex : flatIndex j select = (flatIndex h select).map (across f) := by
      unfold flatIndex
      rw [hactive, hsize, ← hf.bijOn.ncard_eq, List.getElem?_map]
    rw [hflat, hindex, Option.isSome_map,
      layersCandidates_map T.perimeter_pos U.perimeter_pos hf hv hv' hr hs, List.head?_map]
    split <;> rfl

private theorem next_spec {T : Triangulation} {h : WithHoles T.toRootedMap}
    (select : ℕ → List ℕ → ℕ) (hl : LayersState h) (hr : h.Reachable) :
    match (flatTieAlgorithm select).next T h with
    | none => h.holes.filter (fun c => (0 : ℝ) ≤ c.length) = []
    | some d => d ∈ activeDarts 0 h ∧
        (∀ e ∈ activeDarts 0 h, T.height (T.origin d) ≤ T.height (T.origin e)) ∧
        (T.height (T.target d) = T.height (T.origin d) + 1 ∨
          T.height (T.target d) = T.height (T.origin d) ∧
            ∀ e ∈ activeDarts 0 h, T.height (T.origin e) = T.height (T.origin d) →
              T.height (T.target e) ≠ T.height (T.origin d) + 1) := by
  obtain ⟨R, hR⟩ := reachableRegions T h hr
  have hv := valid_of_reachable hr
  change match (if flatAtZero h ∧ (flatIndex h select).isSome then flatIndex h select
      else (layersCandidates 0 h).head?) with | none => _ | some d => _
  by_cases hflat : flatAtZero h ∧ (flatIndex h select).isSome
  · rw [ite_eq_left hflat]
    cases hi : flatIndex h select with
    | none => simp [hi] at hflat
    | some d =>
      have hd : d ∈ activeDarts 0 h := List.mem_of_getElem? hi
      have hzero (e : T.Dart) (he : e ∈ activeDarts 0 h) :
          T.height (T.origin e) = 0 ∧ T.height (T.target e) = 0 := by
        obtain ⟨c, hc, _, hec⟩ := mem_activeDarts.mp he
        have hs := hv.right_side c hc e hec
        rw [← hl.originLevel_eq hs, ← hl.targetLevel_eq hs]
        exact hflat.1 e he
      obtain ⟨ho, ht⟩ := hzero d hd
      exact ⟨hd, fun e _ => ho ▸ Nat.zero_le _, Or.inr ⟨ht.trans ho.symm, by
        intro e he _
        rw [ho, (hzero e he).2]
        decide⟩⟩
  · rw [ite_eq_right hflat]
    have hs := hl.candidates_spec (b := 0) hv hR
    cases he : (layersCandidates 0 h).head? with
    | none => simpa [he] using hs
    | some d => simpa only [he] using hs

/-- An arbitrary choice based on the revealed sides and hole perimeters at a flat layer
is allowed by the frozen layer rule. -/
theorem flatTieAlgorithm_isLayers (select : ℕ → List ℕ → ℕ) :
    (flatTieAlgorithm select).IsLayers := by
  intro T n
  let A := flatTieAlgorithm select
  have hReach (m : ℕ) := explore_reachable A T m
  have hLayer := layersState_explore_of reachableRegions A T (by
    intro m hl d hd c hc hdc e he
    have hs := next_spec select hl (hReach m)
    rw [show (flatTieAlgorithm select).next T (A.explore T m) = some d from hd] at hs
    exact hs.2.1 e (mem_activeDarts.mpr ⟨c, hc, Nat.cast_nonneg _, he⟩)) n
  exact next_spec select hLayer (hReach n)

/-- Even on flat states in the same map, a valid peeling can select prescribed darts
according to the number of already revealed sides. -/
theorem exists_layer_choices_of_distinct_revealed_sizes
    {T : Triangulation} {h j : WithHoles T.toRootedMap} {d e : T.Dart}
    (hh : flatAtZero h) (hj : flatAtZero j) (hne : h.sides.ncard ≠ j.sides.ncard)
    (hd : d ∈ activeDarts 0 h) (he : e ∈ activeDarts 0 j) :
    ∃ A : PeelingAlgorithm, A.IsLayers ∧ A.next T h = some d ∧ A.next T j = some e := by
  obtain ⟨i, hi, hdi⟩ := List.getElem_of_mem hd
  obtain ⟨k, hk, hek⟩ := List.getElem_of_mem he
  let select (s : ℕ) (_ : List ℕ) := if s = h.sides.ncard then i else k
  have hi' : flatIndex h select = some d := by
    simp [flatIndex, select, List.getElem?_eq_getElem hi, hdi]
  have hk' : flatIndex j select = some e := by
    simp [flatIndex, select, hne.symm, List.getElem?_eq_getElem hk, hek]
  exact ⟨flatTieAlgorithm select, flatTieAlgorithm_isLayers select,
    by simp [flatTieAlgorithm, hh, hi'], by simp [flatTieAlgorithm, hj, hk']⟩

end PlanarMapsGrowthFragmentations.Corollary18Node
