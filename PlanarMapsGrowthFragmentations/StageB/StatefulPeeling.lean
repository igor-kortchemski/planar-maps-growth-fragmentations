/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Peeling.ReachableRegions
public import PlanarMapsGrowthFragmentations.Peeling.Rigidity
public import PlanarMapsGrowthFragmentations.Proofs.Proposition3FiniteConditional

/-!
# Peeling with memory of ordered boundary events

A choice is an ordered hole index and an offset on its contour. The memory can use the
orientation of every split, retained in the ordered event.
-/

@[expose] public section

open scoped Classical ENNReal

namespace PlanarMapsGrowthFragmentations
namespace StatefulPeeling

open WithHoles PeelingD2

/-- An index into the ordered holes, together with a dart index in the selected contour. -/
abbrev Position := ℕ × ℕ

/-- The selected contour and dart, if both indices are in range. -/
def atPosition {T : RootedMap} (h : WithHoles T) (p : Position) :
    Option (List T.Dart × T.Dart) :=
  h.holes[p.1]?.bind fun c => c[p.2]?.map fun d => (c, d)

theorem atPosition_mem {T : RootedMap} {h : WithHoles T} {p : Position}
    {c : List T.Dart} {d : T.Dart} (hp : atPosition h p = some (c, d)) :
    c ∈ h.holes ∧ d ∈ c := by
  obtain ⟨l, hl, hstep⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp hstep
  cases he
  exact ⟨List.mem_iff_getElem?.mpr ⟨_, hl⟩, List.mem_iff_getElem?.mpr ⟨_, ha⟩⟩

theorem atPosition_iso {T U : RootedMap} {h : WithHoles T} {j : WithHoles U}
    {f : T.Dart → U.Dart} (hf : IsIso f h j) (p : Position) :
    atPosition j p = (atPosition h p).map (fun (c, d) => (c.map (across f), across f d)) := by
  unfold atPosition
  rw [hf.holes, List.getElem?_map]
  cases hc : h.holes[p.1]? with
  | none => rfl
  | some c =>
    simp only [Option.map_some, Option.bind_some, List.getElem?_map]
    cases c[p.2]? <;> rfl

/-- A policy starts from the perimeter and updates its memory from the chosen oriented event.
An invalid index or an absent choice stops the exploration. -/
structure Policy (σ : Type*) where
  initial : ℕ → σ
  choose : σ → List ℕ → Option Position
  update : σ → List ℕ → Position → Event → σ

namespace Policy

variable {σ : Type*} (P : Policy σ)

/-- The dart and contour chosen from the memory and the current ordered perimeters. -/
def selected {T : RootedMap} (h : WithHoles T) (s : σ) : Option (List T.Dart × T.Dart) :=
  (P.choose s (h.holes.map List.length)).bind (atPosition h)

/-- Isomorphic exposed contours with the same memory give corresponding choices. -/
theorem selected_iso {T U : RootedMap} {h : WithHoles T} {j : WithHoles U}
    {f : T.Dart → U.Dart} (hf : IsIso f h j) (s : σ) :
    P.selected j s = (P.selected h s).map
      (fun (c, d) => (c.map (across f), across f d)) := by
  unfold selected
  rw [← same_perimeters ⟨f, hf⟩]
  cases P.choose s (h.holes.map List.length) with
  | none => rfl
  | some p => exact atPosition_iso hf p

/-- The current explored map and the memory after a given number of steps. -/
noncomputable def run (T : Triangulation) : ℕ → WithHoles T.toRootedMap × σ
  | 0 => (start T.toRootedMap, P.initial T.perimeter)
  | n + 1 =>
    let previous := run T n
    let (h, s) := previous
    let q := h.holes.map List.length
    match P.choose s q with
    | none => previous
    | some p =>
      match atPosition h p with
      | none => previous
      | some (c, d) => (h.peel d, P.update s q p (event d (after d c)))

theorem run_reachable (T : Triangulation) (n : ℕ) : (P.run T n).1.Reachable := by
  induction n with
  | zero => exact .start
  | succ n ih =>
    rw [run]
    cases h : P.run T n with
    | mk H s =>
      rw [h] at ih
      cases hp : P.choose s (H.holes.map List.length) with
      | none => simpa [h, hp] using ih
      | some p =>
        cases hd : atPosition H p with
        | none => simpa [h, hp, hd] using ih
        | some a =>
          obtain ⟨c, d⟩ := a
          obtain ⟨hc, hdc⟩ := atPosition_mem hd
          simpa [h, hp, hd] using Reachable.peel H d ih ⟨c, hc, hdc⟩

end Policy
end StatefulPeeling
end PlanarMapsGrowthFragmentations
