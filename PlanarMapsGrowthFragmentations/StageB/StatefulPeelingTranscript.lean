/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.StatefulPeelingPlan

/-!
# Recording stateful peeling transcripts

A finite transcript determines the exposed history at fixed initial perimeter.
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations
namespace StatefulPeeling

open WithHoles PeelingD2 Proposition3Finite Counting RootStep

namespace Policy

variable {σ : Type*} (P : Policy σ)

/-- The policy with the observed events additionally stored in reverse time order. -/
def recorded : Policy (σ × List Event) where
  initial p := (P.initial p, [])
  choose s q := P.choose s.1 q
  update s q p e := (P.update s.1 q p e, e :: s.2)

/-- The reverse-time transcript of a run, ignoring steps after it stops. -/
noncomputable def transcript (T : Triangulation) : ℕ → List Event
  | 0 => []
  | n + 1 => (P.observedEvent T n).toList ++ transcript T n

/-- Recording events leaves the explored map and original memory intact. -/
theorem recorded_run (T : Triangulation) (n : ℕ) :
    P.recorded.run T n = ((P.run T n).1, (P.run T n).2, P.transcript T n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Policy.run, ih, transcript, observedEvent, Policy.run]
    cases hr : P.run T n with
    | mk H s =>
      cases hc : P.choose s (H.holes.map List.length) with
      | none => simp [recorded, selected, hc]
      | some p =>
        cases hpos : atPosition H p with
        | none => simp [recorded, selected, hc, hpos]
        | some cd =>
          obtain ⟨c, d⟩ := cd
          simp [recorded, selected, hc, hpos]

/-- At fixed initial perimeter, an uninterrupted reference transcript determines
the explored history, even when the policy uses memory. -/
theorem sameHistory_of_transcript {T U : Triangulation} [Finite T.Dart] {n : ℕ}
    (hper : T.perimeter = U.perimeter)
    (hsteps : ∀ j < n, (P.selected (P.run T j).1 (P.run T j).2).isSome)
    (hword : P.transcript T n = P.transcript U n) :
    P.SameHistory T U n := by
  induction n with
  | zero =>
    intro i hi
    have hh : i = 0 := by omega
    subst i
    exact (start_same_iff T U).mpr hper
  | succ n ih =>
    have hpre (j : ℕ) (hj : j < n) :
        (P.selected (P.run T j).1 (P.run T j).2).isSome :=
      hsteps j (hj.trans (Nat.lt_succ_self _))
    have hlen (V : Triangulation) (hV : ∀ j < n + 1,
        (P.selected (P.run V j).1 (P.run V j).2).isSome) :
        (P.transcript V (n + 1)).length = n + 1 := by
      have hAll (m : ℕ) (hm : m ≤ n + 1) : (P.transcript V m).length = m := by
        induction m with
        | zero => rfl
        | succ m ih =>
          obtain ⟨cd, hd⟩ := Option.isSome_iff_exists.mp (hV m (by omega))
          obtain ⟨c, d⟩ := cd
          simp [transcript, observedEvent, hd, ih (by omega)]
      exact hAll _ le_rfl
    have hUlen (m : ℕ) : (P.transcript U m).length ≤ m := by
      induction m with
      | zero => exact le_rfl
      | succ m ih =>
        rw [transcript, List.length_append]
        cases P.observedEvent U m <;> simp only [Option.toList, List.length_nil,
          List.length_cons] <;> omega
    obtain ⟨⟨c, d⟩, hd⟩ := Option.isSome_iff_exists.mp (hsteps n (Nat.lt_succ_self _))
    cases hobs : P.observedEvent U n with
    | none =>
      have hh := congrArg List.length hword
      rw [hlen T hsteps, transcript, hobs, Option.toList, List.nil_append] at hh
      have hn := hUlen n
      omega
    | some e =>
      have hT : P.observedEvent T n = some (event d (after d c)) := by
        simp [observedEvent, hd]
      rw [transcript, transcript, hT, hobs] at hword
      have hh : event d (after d c) = e ∧ P.transcript T n = P.transcript U n :=
        List.cons.inj hword
      exact (P.sameHistory_succ_iff_observed hpre hd).mpr ⟨ih hpre hh.2, hh.1 ▸ hobs⟩

private theorem event_mapIso {T U : Triangulation} (e : MapIso T.toRootedMap U.toRootedMap)
    (c : List T.Dart) (d : T.Dart) :
    event d (after d c) = event (e.darts d) (after (e.darts d) (c.map e.darts)) := by
  rw [← map_after e]
  apply (peelHole_perimeters_eq_iff (List.length_map _).symm).mp
  rw [← map_peelHole e]
  simp [List.map_map, Function.comp_def]

private theorem state_iso_of_data {T U : Triangulation} (e : MapIso T.toRootedMap U.toRootedMap)
    {H : WithHoles T.toRootedMap} {J : WithHoles U.toRootedMap}
    (hs : ∀ d, d ∈ H.sides ↔ e.darts d ∈ J.sides)
    (hh : J.holes = H.holes.map (List.map e.darts)) : IsIso e.darts H J where
  bijOn := ⟨fun d => (hs d).mp, e.darts.injective.injOn, by
    intro d hd
    obtain ⟨x, rfl⟩ := e.darts.surjective d
    exact ⟨x, (hs x).mpr hd, rfl⟩⟩
  root := by rw [e.edge, e.root]
  face := fun d _ => e.face d
  edge := fun d _ _ => e.edge d
  holes := by rw [across_darts]; exact hh

/-- Rooted isomorphisms preserve both the explored state and the policy memory. -/
theorem run_iso {T U : Triangulation} (e : MapIso T.toRootedMap U.toRootedMap) (n : ℕ) :
    IsIso e.darts (P.run T n).1 (P.run U n).1 ∧ (P.run T n).2 = (P.run U n).2 := by
  have key (n : ℕ) :
      (∀ d, d ∈ (P.run T n).1.sides ↔ e.darts d ∈ (P.run U n).1.sides) ∧
        (P.run U n).1.holes = (P.run T n).1.holes.map (List.map e.darts) ∧
        (P.run T n).2 = (P.run U n).2 := by
    induction n with
    | zero =>
      exact ⟨e.external_iff, by simp [Policy.run, start, map_boundary e],
        congrArg P.initial e.perimeter⟩
    | succ n ih =>
      have hp := same_perimeters ⟨_, state_iso_of_data e ih.1 ih.2.1⟩
      change (P.run T n).1.holes.map List.length = (P.run U n).1.holes.map List.length at hp
      have hm := ih.2.2
      have hmap (p : Position) := atPosition_iso (state_iso_of_data e ih.1 ih.2.1) p
      simp only [across_darts] at hmap
      rw [Policy.run, Policy.run]
      cases hT : P.run T n with
      | mk H s =>
        cases hU : P.run U n with
        | mk J t =>
          simp only [hT, hU] at hp hm ih hmap
          cases hc : P.choose s (H.holes.map List.length) with
          | none => simpa [hc, ← hm, ← hp] using ih
          | some pos =>
            have hu : P.choose t (J.holes.map List.length) = some pos := by rwa [← hm, ← hp]
            cases hd : atPosition H pos with
            | none => simpa [hc, hu, hd, hmap pos] using ih
            | some cd =>
              obtain ⟨c, d⟩ := cd
              have hd' := hmap pos
              rw [hd] at hd'
              simp only [hc, hu, hd, hd', Option.map_some]
              change (∀ a, a ∈ (H.peel d).sides ↔ e.darts a ∈ (J.peel (e.darts d)).sides) ∧
                (J.peel (e.darts d)).holes = (H.peel d).holes.map (List.map e.darts) ∧ _
              exact ⟨fun a => by
                simp only [mem_sides_peel, ← e.faces_leftFace, e.faces.apply_eq_iff_eq, ih.1 a],
                map_peel_holes e ih.2.1 _, by rw [hm, hp, event_mapIso e]⟩
  exact ⟨state_iso_of_data e (key n).1 (key n).2.1, (key n).2.2⟩

end Policy
end StatefulPeeling
end PlanarMapsGrowthFragmentations
