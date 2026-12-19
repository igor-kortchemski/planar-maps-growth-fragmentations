/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.Lemma25HistoryStep
public import PlanarMapsGrowthFragmentations.StageB.Lemma25StagedEvent

/-!
# State data read from a staged exploration history
-/

@[expose] public section

open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

open PeelingD2 WithHoles StatefulPeeling Proposition3Finite

/-- The stateful run of the large-hole policy. -/
noncomputable def phaseRun (p : ℕ) (T : Triangulation) (n : ℕ) :=
  (largeHolePolicy p).run T n

/-- The ordered perimeters of the current holes. -/
noncomputable def phasePerimeters (p : ℕ) (T : Triangulation) (n : ℕ) : List ℕ :=
  (phaseRun p T n).1.holes.map List.length

/-- The next phase, after resolving decisions that require no peel. -/
noncomputable def phaseAt (p : ℕ) (T : Triangulation) (n : ℕ) : LargeHoleStage :=
  resolveLargeHoleStage p (phasePerimeters p T n) (phaseRun p T n).2

/-- Every step of the recorded history performed a peel. -/
def ActualHistory (p : ℕ) (T : Triangulation) (n : ℕ) : Prop :=
  ∀ j < n, ((largeHolePolicy p).selected (phaseRun p T j).1 (phaseRun p T j).2).isSome

/-- On a matching history both the phase and the revealed volume agree. -/
theorem phase_history_data {p n : ℕ} {T U : Triangulation} [Finite T.Dart]
    (hs : ActualHistory p T n) (h : (largeHolePolicy p).SameHistory T U n) :
    (phaseRun p T n).2 = (phaseRun p U n).2 ∧
      phasePerimeters p T n = phasePerimeters p U n ∧
      (phaseRun p T n).1.innerVertices = (phaseRun p U n).1.innerVertices := by
  let P := largeHolePolicy p
  exact ⟨P.memory_eq_of_sameHistory hs h, same_perimeters (h n le_rfl),
    same_innerVertices reachableRegions (P.run_reachable T n) (P.run_reachable U n) (h n le_rfl)⟩

/-- If the prescribed position exists, the actual next exploration extends the
history and updates the memory from its oriented event. -/
theorem phase_step {p n i : ℕ} {T : Triangulation}
    (hs : ActualHistory p T n)
    (hi : i < (phaseRun p T n).1.holes.length)
    (hchoose : largeHoleChoice p (phaseRun p T n).2 (phasePerimeters p T n) = some (i, 0)) :
    let H := (phaseRun p T n).1
    let c := H.holes[i]
    ∃ e : Event,
      ActualHistory p T (n + 1) ∧ Admissible c.length e ∧
      phasePerimeters p T (n + 1) =
        (phasePerimeters p T n).take i ++ replacementPerimeters c.length e ++
          (phasePerimeters p T n).drop (i + 1) ∧
      (phaseRun p T (n + 1)).2 =
        largeHoleUpdate p (phaseRun p T n).2 (phasePerimeters p T n) (i, 0) e ∧
      (phaseRun p T n).1.innerVertices ≤ (phaseRun p T (n + 1)).1.innerVertices := by
  intro H c
  let P := largeHolePolicy p
  obtain ⟨d, hd, hn⟩ := selected_of_choice P (P.run_reachable T n) hi hchoose
  have hc : 0 < c.length :=
    List.length_pos_iff.mpr ((valid_of_reachable (P.run_reachable T n)).nonempty c
      (List.getElem_mem hi))
  have hed : c[0] = d := Option.some.inj ((List.getElem?_eq_getElem hc).symm.trans hd)
  subst d
  let L := H.holes.take i
  let R := H.holes.drop (i + 1)
  have hh : H.holes = L ++ c :: R := by
    change H.holes = H.holes.take i ++ H.holes[i] :: H.holes.drop (i + 1)
    rw [← List.singleton_append, ← List.append_assoc,
      List.take_append_getElem (show i < H.holes.length from hi), List.take_append_drop]
  have hiL : i = L.length := (List.length_take_of_le hi.le).symm
  have ht := stateful_next_summary P hc hh hiL hchoose hn
  have ht₁ := ht.1
  let e := event c[0] (after c[0] c)
  have he : Admissible c.length e := event_admissible (List.getElem_mem hc)
  refine ⟨e, fun j hj => ?_, he, ?_, ht.2, ?_⟩
  · by_cases hj' : j < n
    · exact hs j hj'
    · have hje : j = n := by omega
      subst j
      change (P.selected (P.run T n).1 (P.run T n).2).isSome = true
      exact congrArg Option.isSome hn
  · simpa only [phasePerimeters, phaseRun, e, L, R, H, List.map_take, List.map_drop] using ht₁
  · change (P.run T n).1.innerVertices ≤ (P.run T (n + 1)).1.innerVertices
    rw [P.run_succ_of_selected hn, innerVertices_peel (P.run_reachable T n) (List.getElem_mem hi)
      (List.getElem_mem hc)]
    omega

/-- A matching successor class with prescribed replacement perimeters has exactly
the corresponding policy update. -/
theorem phase_forced_step {p n i k : ℕ} {T U : Triangulation} [Finite T.Dart]
    (hs : ActualHistory p T n) (hu : (largeHolePolicy p).SameHistory T U n)
    {L R : List (List T.Dart)} {c : List T.Dart}
    (_hk : k < c.length)
    (hi : i = L.length)
    (hchoose : largeHoleChoice p (phaseRun p T n).2 (phasePerimeters p T n) = some (i, k))
    (hh : (phaseRun p T n).1.holes = L ++ c :: R)
    (_hn : (largeHolePolicy p).selected (phaseRun p T n).1 (phaseRun p T n).2 = some (c, c[k]))
    {e : Event}
    (hnext : phasePerimeters p U (n + 1) =
      L.map List.length ++ replacementPerimeters c.length e ++ R.map List.length) :
    (phaseRun p U (n + 1)).2 =
      largeHoleUpdate p (phaseRun p T n).2 (phasePerimeters p T n) (i, k) e ∧
    (phaseRun p T n).1.innerVertices ≤ (phaseRun p U (n + 1)).1.innerVertices := by
  let P := largeHolePolicy p
  obtain ⟨f, hf⟩ := hu n le_rfl
  let a := across f
  let d := a c[k]
  have ⟨hm, hper, hv⟩ := phase_history_data hs hu
  have hch : P.choose (P.run U n).2 ((P.run U n).1.holes.map List.length) = some (i, k) := by
    change largeHoleChoice p (phaseRun p U n).2 (phasePerimeters p U n) = some (i, k)
    rw [← hm, ← hper]
    exact hchoose
  have hnU : P.selected (P.run U n).1 (P.run U n).2 = some (c.map a, d) := by
    change P.selected (P.run U n).1 (phaseRun p U n).2 = _
    rw [← hm, P.selected_iso hf]
    exact congrArg (Option.map fun cd => (cd.1.map a, a cd.2)) _hn
  have hhU : (P.run U n).1.holes = L.map (List.map a) ++ c.map a :: R.map (List.map a) := by
    rw [hf.holes]
    change List.map (List.map a) (phaseRun p T n).1.holes = _
    rw [hh, List.map_append, List.map_cons]
  have hkU : k < (c.map a).length := by simpa using _hk
  have hhsel : P.selected (P.run U n).1 (P.run U n).2 = some (c.map a, (c.map a)[k]) := by
    simpa only [List.getElem_map] using hnU
  obtain ⟨hshape, hmem⟩ := stateful_next_summary P hkU hhU (by simpa using hi) hch hhsel
  have hshape' : phasePerimeters p U (n + 1) =
      L.map List.length ++ replacementPerimeters c.length (event d (after d (c.map a))) ++
        R.map List.length := by
    simpa only [phasePerimeters, phaseRun, List.map_map, Function.comp_def, List.length_map,
      List.getElem_map] using hshape
  have hev : event d (after d (c.map a)) = e := by
    have he := hshape'.symm.trans hnext
    simp only [List.append_cancel_left_eq, List.append_cancel_right_eq] at he
    have hin (z : ℕ) : Function.Injective (replacementPerimeters z) := by
      intro a b h
      cases a <;> cases b <;> simp_all [replacementPerimeters]
    exact hin _ he
  have hmem' : (phaseRun p U (n + 1)).2 =
      largeHoleUpdate p (phaseRun p U n).2 (phasePerimeters p U n) (i, k) e := by
    have hh' : event ((c.map a)[k]) (after ((c.map a)[k]) (c.map a)) = e := by
      simpa only [List.getElem_map] using hev
    rw [hh'] at hmem
    exact hmem
  refine ⟨by rw [hmem', ← hm, ← hper], ?_⟩
  change _ ≤ (P.run U (n + 1)).1.innerVertices
  have hcd : c.map a ∈ (P.run U n).1.holes := (P.selected_mem hnU).1
  have hd' : d ∈ c.map a := List.mem_map_of_mem (List.getElem_mem _hk)
  rw [P.run_succ_of_selected hnU, innerVertices_peel (P.run_reachable U n) hcd hd']
  change (phaseRun p T n).1.innerVertices ≤ (phaseRun p U n).1.innerVertices + _
  rw [← hv]
  omega

end Lemma25Node
end PlanarMapsGrowthFragmentations
