/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Peeling.Invariants

/-!
# The events of branching peeling

The ordered perimeters distinguish the three events and retain the split parameter.
-/

@[expose] public section

open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace PeelingD2

variable {T : RootedMap}

/-- The event at a peeled dart, with the length of the first remaining arc in a split. -/
inductive Event
  | close
  | split (k : ℕ)
  | grow

/-- Classify a step along the dart `d` of the cyclic list `d :: l`. -/
noncomputable def event (d : T.Dart) (l : List T.Dart) : Event :=
  if l = [T.edge d] then .close
  else if ∃ e ∈ d :: l, T.origin e = T.origin (T.face (T.face d)) then
    .split (l.takeWhile (T.origin · ≠ T.origin (T.face (T.face d)))).length
  else .grow

/-- The replacement lists have the ordered perimeters of the corresponding event. -/
theorem peelHole_perimeters (d : T.Dart) (l : List T.Dart) :
    (WithHoles.peelHole d l).map List.length =
      match event d l with
      | .close => []
      | .split k => [k + 1, (d :: l).length - k]
      | .grow => [(d :: l).length + 1] := by
  let P : T.Dart → Bool := fun x => decide (T.origin x ≠ T.origin (T.face (T.face d)))
  have hp := congrArg List.length (List.takeWhile_append_dropWhile (p := P) (l := l))
  simp only [List.length_append] at hp
  unfold WithHoles.peelHole event
  dsimp only
  split
  · simp_all
  · split <;> simp_all only [List.map_cons, List.map_nil, List.length_cons, List.cons.injEq,
      and_true, true_and]
    change (l.dropWhile P).length + 1 = l.length + 1 - (l.takeWhile P).length
    omega

/-- The split parameter is strictly less than the perimeter of the peeled hole. -/
theorem event_split_lt {d : T.Dart} {l : List T.Dart} {k : ℕ}
    (hk : event d l = .split k) : k < (d :: l).length := by
  unfold event at hk
  split at hk
  · cases hk
  · split at hk
    · injection hk with hk
      have hp := congrArg List.length (List.takeWhile_append_dropWhile
        (p := fun e => decide (T.origin e ≠ T.origin (T.face (T.face d)))) (l := l))
      simp only [List.length_append, List.length_cons] at hp ⊢
      omega
    · cases hk

/-- Equality of ordered replacement perimeters is equivalent to equality of events. -/
theorem peelHole_perimeters_eq_iff {U : RootedMap} {d : T.Dart} {l : List T.Dart}
    {d' : U.Dart} {l' : List U.Dart} (hlen : l.length = l'.length) :
    (WithHoles.peelHole d l).map List.length = (WithHoles.peelHole d' l').map List.length ↔
      event d l = event d' l' := by
  rw [peelHole_perimeters, peelHole_perimeters]
  cases event d l <;> cases event d' l' <;> simp [hlen]
  intro he
  rw [he]

end PeelingD2
end PlanarMapsGrowthFragmentations
