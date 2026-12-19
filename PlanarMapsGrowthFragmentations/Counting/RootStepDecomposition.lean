/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Counting.RootStepTransport

/-!
# Root decomposition and uniqueness with prescribed fillings
-/

@[expose] public section

open PercolationLooptrees.Peeling

namespace PlanarMapsGrowthFragmentations
namespace RootStep

open PeelingD2 Counting

private theorem not_external_of_event_ne_close (U : Triangulation)
    (h : event U.root (WithHoles.after U.root U.boundary) ≠ .close) :
    ¬ (carrier U.toRootedMap).IsExt U.root :=
  fun he => h ((event_close_iff_external U (root_mem_boundary U)).mpr
    ((carrier_external _ _).mp he))

/-- A finite map whose root step grows is reconstructed by inserting its root triangle. -/
theorem decompose_grow (U : Triangulation) [Finite U.Dart]
    (he : event U.root (WithHoles.after U.root U.boundary) = .grow) :
    ∃ (t : Triangulation) (ft : Fintype t.Dart) (dt : DecidableEq t.Dart)
      (hp : 2 ≤ t.perimeter), t.perimeter = U.perimeter + 1 ∧
        t.innerVertices + 1 = U.innerVertices ∧ (@insertTriangle t ft dt hp).Iso U := by
  classical
  let M := carrier U.toRootedMap
  let := Fintype.ofFinite U.Dart
  have hn := not_external_of_event_ne_close U (by rw [he]; intro h; cases h)
  have hv := (event_grow_iff U hn).mp he
  obtain ⟨D, ft, dt, N, hN, hs, ht, hperim, hinner, hi⟩ :=
    decomp_A (carrier_valid U) ((carrier_simple _).mpr U.simple)
      ((carrier_tri _).mpr U.triangle) hn hv
  let t := realize N hN hs ht
  have hp : t.perimeter = U.perimeter + 1 := by
    rw [← carrier_perim t.toRootedMap, ← carrier_perim U.toRootedMap]
    exact hperim
  have hn2 : 2 ≤ t.perimeter := by have := U.perimeter_pos; omega
  refine ⟨t, ft, dt, hn2, hp, ?_, ?_⟩
  · rw [← carrier_inner t.toRootedMap, ← carrier_inner U.toRootedMap]
    exact hinner
  · exact (carrier_iso _ U).mp hi

/-- A finite map whose root step splits is reconstructed from the two ordered pieces. -/
theorem decompose_split (U : Triangulation) [Finite U.Dart] {j : ℕ}
    (he : event U.root (WithHoles.after U.root U.boundary) = .split j) :
    ∃ (s t : Triangulation) (fs : Fintype s.Dart) (ft : Fintype t.Dart)
      (ds : DecidableEq s.Dart) (dt : DecidableEq t.Dart),
      s.perimeter = j + 1 ∧ t.perimeter = U.perimeter - j ∧
      s.innerVertices + t.innerVertices = U.innerVertices ∧
      (@splitTriangle s t fs ft ds dt).Iso U := by
  classical
  let := Fintype.ofFinite U.Dart
  have hn := not_external_of_event_ne_close U (by rw [he]; intro h; cases h)
  have hv : ¬ (carrier U.toRootedMap).VInner := by
    rw [← event_grow_iff U hn, he]
    intro h
    cases h
  obtain ⟨D, E, ft, dt, fs, ds, M, N, hM, hN, hMs, hNs, hMt, hNt, hP, hV, hi⟩ :=
    decomp_B (carrier_valid U) ((carrier_simple _).mpr U.simple)
      ((carrier_tri _).mpr U.triangle) hn hv
  let s := realize N hN hNs hNt
  let t := realize M hM hMs hMt
  have hiso : (@splitTriangle s t fs ft ds dt).Iso U := (carrier_iso _ U).mp hi
  let : Fintype s.Dart := fs
  let : Fintype t.Dart := ft
  let : DecidableEq s.Dart := ds
  let : DecidableEq t.Dart := dt
  have he' := (splitsTo_of_iso_split hiso).1
  rw [he] at he'
  have hj : j = s.perimeter - 1 := Event.split.inj he'
  have hp : t.perimeter + s.perimeter = U.perimeter + 1 := by
    rw [← carrier_perim t.toRootedMap, ← carrier_perim s.toRootedMap,
      ← carrier_perim U.toRootedMap]
    exact hP
  have hpos := s.perimeter_pos
  refine ⟨s, t, fs, ft, ds, dt, by omega, by omega, ?_, hiso⟩
  rw [← carrier_inner s.toRootedMap, ← carrier_inner t.toRootedMap,
    ← carrier_inner U.toRootedMap, Nat.add_comm]
  exact hV

/-- The specified growth filling determines the rooted parent up to isomorphism. -/
theorem growsTo_iff_iso_insert (huniq : FillingUnique) {U t : Triangulation} [Finite U.Dart]
    [Fintype t.Dart] [DecidableEq t.Dart] (hp : 2 ≤ t.perimeter) :
    GrowsTo U t ↔ (insertTriangle t hp).Iso U := by
  refine ⟨?_, growsTo_of_iso_insert hp⟩
  rintro ⟨he, c, hc, hfill⟩
  obtain ⟨s, fs, ds, hs, _, _, hiso⟩ := decompose_grow U he
  let := fs
  let := ds
  obtain ⟨_, c', hc', hfill'⟩ := growsTo_of_iso_insert hs hiso
  rw [hc] at hc'
  obtain rfl := (List.cons.inj hc').1
  have hi := (huniq _ _ _ _ hfill').mp hfill
  have hcarrier := (carrier_iso t s).mpr (Triangulation.isoSetoid.iseqv.symm hi)
  exact (carrier_iso _ U).mp ((ins_aiso hcarrier).trans ((carrier_iso _ U).mpr hiso))

/-- The two specified split fillings determine the rooted parent up to isomorphism. -/
theorem splitsTo_iff_iso_split (huniq : FillingUnique) {U s t : Triangulation} [Finite U.Dart]
    [Fintype s.Dart] [Fintype t.Dart] [DecidableEq s.Dart] [DecidableEq t.Dart] {j : ℕ}
    (hp : s.perimeter = j + 1) :
    SplitsTo U j s t ↔ (splitTriangle s t).Iso U := by
  constructor
  · rintro ⟨he, c₁, c₂, hc, h₁, h₂⟩
    obtain ⟨s', t', fs, ft, ds, dt, _, _, _, hiso⟩ := decompose_split U he
    let := fs
    let := ft
    let := ds
    let := dt
    obtain ⟨_, c₁', c₂', hc', h₁', h₂'⟩ := splitsTo_of_iso_split hiso
    rw [hc] at hc'
    obtain ⟨rfl, hEq⟩ := List.cons.inj hc'
    obtain rfl := (List.cons.inj hEq).1
    have hi₁ := (huniq _ _ _ _ h₁).mp h₁'
    have hi₂ := (huniq _ _ _ _ h₂).mp h₂'
    have hi := glue_aiso ((carrier_iso _ _).mpr hi₂) ((carrier_iso _ _).mpr hi₁)
    exact (carrier_iso _ U).mp ((ins_aiso hi).trans ((carrier_iso _ U).mpr hiso))
  · intro h
    simpa only [hp, Nat.add_sub_cancel] using splitsTo_of_iso_split h

end RootStep
end PlanarMapsGrowthFragmentations
