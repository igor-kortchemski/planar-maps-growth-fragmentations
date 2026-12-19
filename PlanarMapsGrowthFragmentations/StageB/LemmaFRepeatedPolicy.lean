/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFMarkedSuccess
public import PlanarMapsGrowthFragmentations.StageB.LemmaFExposedIso
public import PlanarMapsGrowthFragmentations.StageB.LemmaFTranscriptReservoir

/-!
# Restarting the trial on the continuing contour

A round includes its side-filling peels. The radius budget is advanced only
when a continuing-chain layer advances or the next round starts.
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open StatefulPeeling PeelingD2 WithHoles

/-- Translate the per-round depth limits by the certified starting depth. -/
def TrialLimits.atDepth (limits : TrialLimits) (base : ℕ) : TrialLimits :=
  {limits with
    growthDepth := base + limits.growthDepth
    searchDepth := base + limits.searchDepth}

/-- The continuing contour is stored during both continuing and side-filling peels. -/
def FillingTrialState.continuing : FillingTrialState → IntervalState
  | .trying t => t.contour
  | .filling _ t => t

/-- Choose from a round without restarting. -/
def FillingTrialState.choose (limits : TrialLimits) : FillingTrialState → Option Position
  | .trying t => t.choose limits
  | .filling b _ => b.choose

/-- Update a running round from the next observed ordered event. -/
def FillingTrialState.advance (limits : TrialLimits) (p : Position) (e : Event) :
    FillingTrialState → FillingTrialState
  | .trying t => beginFilling (t.update limits p e)
  | .filling b s => .filling (b.advance e) (b.shiftContinuing s e)

/-- The remaining round count includes the current round. -/
structure RepeatedTrialState where
  rounds : ℕ
  base : ℕ
  current : FillingTrialState

/-- If the current round has stopped, start the next round at a low vertex of the
continuing contour whenever the round and perimeter budgets permit it. -/
def RepeatedTrialState.resume (limits : TrialLimits) (s : RepeatedTrialState) :
    RepeatedTrialState :=
  match s.current.choose (limits.atDepth s.base) with
  | some _ => s
  | none =>
    let t := s.current.continuing
    if 1 < s.rounds ∧ limits.barrier ≤ t.labels.length then
      match outgoingLowEdge t.labels with
      | none => s
      | some j => ⟨s.rounds - 1, t.depth, .trying ⟨t.restartAt j, .grow 0⟩⟩
    else s

/-- The restarted policy runs a fixed number of rounds above the barrier.
The final transcript can be inspected for success because certificates persist
under subsequent peels. -/
def repeatedTrialPolicy (limits : TrialLimits) (index rounds : ℕ) :
    Policy RepeatedTrialState where
  initial p := ⟨rounds, 0, .trying ((twoPhasePolicy limits index).initial p)⟩
  choose s _ :=
    let next := s.resume limits
    if next.rounds = 0 then none
    else next.current.choose (limits.atDepth next.base)
  update s _ p e :=
    let next := s.resume limits
    {next with current := next.current.advance (limits.atDepth next.base) p e}

/-- Restarting either keeps the state or spends one round and retains the
continuing perimeter, hole index and certified depth. -/
theorem RepeatedTrialState.resume_spec (limits : TrialLimits) (s : RepeatedTrialState) :
    s.resume limits = s ∨
      ∃ j : ℕ, outgoingLowEdge s.current.continuing.labels = some j ∧
        1 < s.rounds ∧ limits.barrier ≤ s.current.continuing.labels.length ∧
        s.resume limits =
          ⟨s.rounds - 1, s.current.continuing.depth,
            .trying ⟨s.current.continuing.restartAt j, .grow 0⟩⟩ := by
  unfold RepeatedTrialState.resume
  cases hcur : s.current.choose (limits.atDepth s.base) with
  | some p => exact Or.inl rfl
  | none =>
    dsimp only
    split
    · rename_i h
      split
      · exact Or.inl rfl
      · rename_i j hj
        exact Or.inr ⟨j, hj, h.1, h.2, rfl⟩
    · exact Or.inl rfl

/-- The repeated policy records its complete ordered-event transcript for the
terminal volume-certificate test. -/
def recordedRepeatedTrialPolicy (limits : TrialLimits) (index rounds : ℕ) :
    Policy (RepeatedTrialState × List Event) :=
  (repeatedTrialPolicy limits index rounds).recorded

/-- Restarting preserves the certified contour and its depth. -/
theorem RepeatedTrialState.resume_valid (limits : TrialLimits)
    {T : Triangulation} {H : WithHoles T.toRootedMap}
    (hH : H.Reachable) {x : T.Vertex} {s : RepeatedTrialState}
    (hs : s.current.continuing.ValidAt H x) :
    (s.resume limits).current.continuing.ValidAt H x := by
  rcases s.resume_spec limits with h | ⟨j, hj, _, _, h⟩
  · rwa [h]
  · rw [h]
    obtain ⟨hi, hl, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
    exact hs.restartAt hH (List.getElem?_eq_some_iff.mpr ⟨hi, by simpa using hl⟩)

/-- At a feasible starting perimeter the repeated policy makes its first peel. -/
theorem repeatedTrialPolicy_first (limits : TrialLimits) (index rounds : ℕ)
    (hrounds : 0 < rounds) (hsteps : 0 < limits.growthSteps) (hdepth : 0 < limits.growthDepth)
    {T : Triangulation} (hindex : index < T.perimeter) (hper : limits.barrier ≤ T.perimeter) :
    let P := repeatedTrialPolicy limits index rounds
    (P.selected (P.run T 0).1 (P.run T 0).2).isSome := by
  let P := repeatedTrialPolicy limits index rounds
  let H := WithHoles.start T.toRootedMap
  let t := (twoPhasePolicy limits index).initial T.perimeter
  let s : RepeatedTrialState := ⟨rounds, 0, .trying t⟩
  have hc : H.holes[0]? = some T.boundary := rfl
  have hl : t.contour.labels.length = T.perimeter := by simp [t, twoPhasePolicy]
  have hlow : t.contour.labels[index]? = some .low := by
    change ((List.replicate T.perimeter Label.inactive).set index .low)[index]? = some .low
    simp [hindex]
  have he : (outgoingLowEdge t.contour.labels).isSome := by
    rw [outgoingLowEdge, List.findIdx?_isSome, List.any_eq_true]
    exact ⟨.low, List.mem_iff_getElem?.mpr ⟨_, hlow⟩, rfl⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp he
  have hcan : s.current.choose (limits.atDepth s.base) = some (0, j) := by
    change t.choose (limits.atDepth 0) = _
    have ht : t.stage = .grow 0 := rfl
    have hd0 : t.contour.depth = 0 := rfl
    have hh0 : t.contour.hole = 0 := rfl
    simp only [TrialState.choose, ht, TrialLimits.atDepth, Nat.zero_add, hl, hd0, hh0,
      hper, hsteps, hdepth, and_self, ite_true, hj, Option.map_some]
  have hr : s.resume limits = s := by simp [RepeatedTrialState.resume, hcan]
  have hidx : j < T.boundary.length := by
    have hh := Finset.mem_range.mp (Finset.mem_filter.mp (outgoingLowEdge_mem hj)).1
    rwa [hl, ← length_boundary] at hh
  have hpos : atPosition H (0, j) = some (T.boundary, T.boundary[j]) := by
    simp [atPosition, hc, List.getElem?_eq_getElem hidx]
  change (P.selected H s).isSome
  have hchoice : P.choose s (H.holes.map List.length) = some (0, j) := by
    change (if (s.resume limits).rounds = 0 then none else _) = _
    rw [hr]
    exact (ite_eq_right (Nat.ne_of_gt hrounds)).trans hcan
  simp [Policy.selected, hchoice, hpos]

/-- Package the repeated policy as a measurable reservoir exploration once its
terminal continuing-perimeter bound has been established. -/
noncomputable def repeatedTrialReservoir (limits : TrialLimits)
    (L i R rounds : ℕ) (c : ℝ)
    (hrounds : 0 < rounds) (hsteps : 0 < limits.growthSteps)
    (hdepth : 0 < limits.growthDepth) (hi : i < L) (hper : limits.barrier ≤ L)
    (hkeep : ∀ T : Triangulation, Finite T.Dart → T.perimeter = L →
      let P := repeatedTrialPolicy limits i rounds
      let X := P.run T (transcriptTerminalTime P L T)
      ∃ C : List T.Dart, X.1.holes[X.2.current.continuing.hole]? = some C ∧
        c * (limits.scale : ℝ) ^ 2 ≤ C.length) :
    ReservoirExploration L i R limits.scale c :=
  certifiedTranscriptReservoir (repeatedTrialPolicy limits i rounds)
    (fun s => s.current.continuing.hole) L i R limits.scale c
    (fun _ _ hp => repeatedTrialPolicy_first limits i rounds hrounds hsteps hdepth
      (hp.symm ▸ hi) (hp.symm ▸ hper)) hkeep

end LemmaF
end PlanarMapsGrowthFragmentations
