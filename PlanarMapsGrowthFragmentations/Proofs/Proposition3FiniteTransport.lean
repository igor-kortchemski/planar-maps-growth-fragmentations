/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition3FiniteGeometry
public import PlanarMapsGrowthFragmentations.Peeling.Rigidity
public import PlanarMapsGrowthFragmentations.Counting.RootStepProbability

/-!
# Transport of exploration and filling events through rooted isomorphisms
-/

@[expose] public section

open Set MeasureTheory
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace Proposition3Finite

open PeelingD2 WithHoles Counting RootStep

variable {T U : Triangulation}

private def reverseIso (e : MapIso T.toRootedMap U.toRootedMap) :
    MapIso U.toRootedMap T.toRootedMap where
  darts := e.darts.symm
  root := e.darts.symm_apply_eq.mpr e.root.symm
  edge d := e.darts.symm_apply_eq.mpr (by rw [e.edge, Equiv.apply_symm_apply])
  vertex d := e.darts.symm_apply_eq.mpr (by rw [e.vertex, Equiv.apply_symm_apply])

private theorem map_inside_forward (e : MapIso T.toRootedMap U.toRootedMap)
    (c : List T.Dart) {F : T.Face} (h : F ∈ T.inside c) :
    e.faces F ∈ U.inside (c.map e.darts) := by
  obtain ⟨d, hd, he, hF⟩ := h
  have hm (x : T.Dart) : e.darts x ∈ c.map e.darts ↔ x ∈ c :=
    List.mem_map_of_injective e.darts.injective
  refine ⟨e.darts d, (hm d).mpr hd, by rw [← e.edge]; exact (hm _).not.mpr he, ?_⟩
  rw [← e.faces_leftFace]
  induction hF with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨a, rfl, rfl, ha, ha'⟩ := hs
    exact ih.tail ⟨e.darts a, (e.faces_leftFace a).symm,
      by rw [← e.edge, e.faces_leftFace], (hm a).not.mpr ha,
      by rw [← e.edge]; exact (hm _).not.mpr ha'⟩

private theorem map_inside (e : MapIso T.toRootedMap U.toRootedMap)
    (c : List T.Dart) (d : T.Dart) :
    U.leftFace (e.darts d) ∈ U.inside (c.map e.darts) ↔ T.leftFace d ∈ T.inside c := by
  constructor
  · intro h
    have hh := map_inside_forward (reverseIso e) _ h
    change T.leftFace (e.darts.symm (e.darts d)) ∈
      T.inside ((c.map e.darts).map e.darts.symm) at hh
    simpa [List.map_map, Function.comp_def] using hh
  · intro h
    exact map_inside_forward e c h

/-- A filling transports along a rooted isomorphism of its ambient triangulation. -/
theorem map_filling (e : MapIso T.toRootedMap U.toRootedMap)
    {c : List T.Dart} {t : Triangulation} (h : T.IsFilling c t) :
    U.IsFilling (c.map e.darts) t := by
  obtain ⟨g, hg, hb, hr⟩ := h
  refine ⟨e.darts ∘ g, by rw [← List.map_map, hg], ⟨?_, ?_, ?_⟩, ?_⟩
  · exact fun d hd => (map_inside e c (g d)).mpr (hb.mapsTo hd)
  · exact fun _ ha _ hb' he => hb.injOn ha hb' (e.darts.injective he)
  · intro d hd
    obtain ⟨x, rfl⟩ := e.darts.surjective d
    obtain ⟨y, hy, rfl⟩ := hb.surjOn ((map_inside e c x).mp hd)
    exact ⟨y, hy, rfl⟩
  · intro d hd
    have hh := hr d hd
    exact ⟨by simp only [Function.comp_apply, hh.1, e.face],
      fun he => by simp only [Function.comp_apply, hh.2 he, e.edge]⟩

theorem across_darts (e : MapIso T.toRootedMap U.toRootedMap) :
    across e.darts = e.darts := by
  funext d
  simp [across, e.edge, U.edge_edge]

theorem map_after (e : MapIso T.toRootedMap U.toRootedMap) (d : T.Dart)
    (c : List T.Dart) :
    (after d c).map e.darts = after (e.darts d) (c.map e.darts) := by
  have hi : ∀ l : List T.Dart, (l.map e.darts).idxOf (e.darts d) = l.idxOf d := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases h : a = d <;> simp [h, ih, e.darts.apply_eq_iff_eq]
  simp [after, hi, List.map_rotate, List.map_tail]

theorem map_peel_holes (e : MapIso T.toRootedMap U.toRootedMap)
    {h : WithHoles T.toRootedMap} {j : WithHoles U.toRootedMap}
    (hh : j.holes = h.holes.map (List.map e.darts)) (d : T.Dart) :
    (j.peel (e.darts d)).holes = (h.peel d).holes.map (List.map e.darts) := by
  simp only [peel, hh, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro c _
  simp only [List.mem_map_of_injective e.darts.injective]
  split_ifs with hd
  · rw [← map_after e, map_peelHole]
  · rfl

private theorem stateIso (e : MapIso T.toRootedMap U.toRootedMap)
    {h : WithHoles T.toRootedMap} {j : WithHoles U.toRootedMap}
    (hs : ∀ d, d ∈ h.sides ↔ e.darts d ∈ j.sides)
    (hh : j.holes = h.holes.map (List.map e.darts)) :
    IsIso e.darts h j where
  bijOn := ⟨fun d => (hs d).mp, e.darts.injective.injOn, by
    intro d hd
    obtain ⟨x, rfl⟩ := e.darts.surjective d
    exact ⟨x, (hs x).mpr hd, rfl⟩⟩
  root := by rw [e.edge, e.root]
  face := fun d _ => e.face d
  edge := fun d _ _ => e.edge d
  holes := by rw [across_darts]; exact hh

/-- Rooted isomorphisms carry every explored state to the corresponding explored state. -/
theorem explore_iso (A : PeelingAlgorithm) (e : MapIso T.toRootedMap U.toRootedMap) (n : ℕ) :
    IsIso e.darts (A.explore T n) (A.explore U n) := by
  have key n :
      (∀ d, d ∈ (A.explore T n).sides ↔ e.darts d ∈ (A.explore U n).sides) ∧
      (A.explore U n).holes = (A.explore T n).holes.map (List.map e.darts) := by
    induction n with
    | zero =>
      exact ⟨e.external_iff, by simp [PeelingAlgorithm.explore, start, map_boundary e]⟩
    | succ n ih =>
      have hn := A.next_eq T U _ _ _ (explore_reachable A T n) (explore_reachable A U n)
        (stateIso e ih.1 ih.2)
      rw [across_darts e] at hn
      cases hd : A.next T (A.explore T n) with
      | none => simpa [PeelingAlgorithm.explore, hd, hn] using ih
      | some a =>
        simp only [PeelingAlgorithm.explore, hn, hd, Option.map_some]
        exact ⟨fun d => by
          simp only [mem_sides_peel, ← e.faces_leftFace, e.faces.apply_eq_iff_eq, ih.1 d],
          map_peel_holes e ih.2 a⟩
  exact stateIso e (key n).1 (key n).2

/-- An isomorphism-invariant event restricted to finite maps of a fixed perimeter is measurable. -/
theorem measurable_finite_event (p : ℕ) (S : Set Triangulation)
    (hS : ∀ ⦃V W : Triangulation⦄, V.Iso W → V ∈ S → W ∈ S) :
    MeasurableSet {T : Triangulation | Finite T.Dart ∧ T.perimeter = p ∧ T ∈ S} := by
  classical
  have he : {T : Triangulation | Finite T.Dart ∧ T.perimeter = p ∧ T ∈ S} =
      ⋃ i : {i : Census p // i.rep ∈ S}, BoltzmannProbability.isoClass i.val.rep := by
    ext T
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, BoltzmannProbability.isoClass]
    constructor
    · rintro ⟨hf, hp, hm⟩
      obtain ⟨i, hi⟩ := Census.exists_rep T hf hp
      exact ⟨⟨i, hS (Triangulation.isoSetoid.iseqv.symm hi) hm⟩, hi⟩
    · rintro ⟨i, hi⟩
      obtain ⟨e⟩ := iso_mapIso hi
      have := i.val.spec.1
      exact ⟨Finite.of_equiv _ e.darts, e.perimeter.symm.trans i.val.spec.2.1, hS hi i.property⟩
  rw [he]
  exact MeasurableSet.iUnion fun i => BoltzmannProbability.measurableSet_isoClass _ i.val.spec.1

/-- Any event invariant under rooted isomorphisms is null measurable for the Boltzmann law. -/
theorem nullMeasurableSet_of_iso (p : ℕ) (S : Set Triangulation)
    (hS : ∀ ⦃V W : Triangulation⦄, V.Iso W → V ∈ S → W ∈ S) :
    NullMeasurableSet S (boltzmann p) := by
  refine (measurable_finite_event p S hS).nullMeasurableSet.congr ?_
  filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T h
  simp [h.1, h.2]

end Proposition3Finite
end PlanarMapsGrowthFragmentations
