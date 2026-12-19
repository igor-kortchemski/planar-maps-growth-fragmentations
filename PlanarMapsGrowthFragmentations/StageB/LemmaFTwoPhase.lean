/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFPerimeterTransfer
public import PlanarMapsGrowthFragmentations.StageB.StatefulPeelingPlan

/-!
# A bounded two-phase trial on the continuing contour

The trial grows the active arc, then searches for a split cutting a wholly active
side polygon. A marked side polygon is left unexplored at the end of this policy.
-/

@[expose] public section

open scoped Classical ENNReal

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open StatefulPeeling PeelingD2 WithHoles Proposition3Finite

/-- A deterministic choice of the outgoing edge of a low contour vertex. -/
def outgoingLowEdge (labels : List Label) : Option ℕ :=
  labels.findIdx? (fun a => a == .low)

/-- Every returned offset is a legal low edge. -/
theorem outgoingLowEdge_mem {labels : List Label} {j : ℕ}
    (h : outgoingLowEdge labels = some j) : j ∈ lowEdges labels := by
  obtain ⟨hj, he, _⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,
    Or.inl (List.getElem?_eq_some_iff.mpr ⟨hj, by simpa using he⟩)⟩

/-- All active labels can be restarted as low at one greater depth. -/
def IntervalState.resetLayer (s : IntervalState) : IntervalState :=
  {s with
    depth := s.depth + 1
    labels := s.labels.map (fun a => if a.active then .low else .inactive)}

/-- Trial parameters for continuing-chain steps, active target, and depth caps. -/
structure TrialLimits where
  scale : ℕ
  target : ℕ
  growthSteps : ℕ
  searchSteps : ℕ
  growthDepth : ℕ
  searchDepth : ℕ
  barrier : ℕ

/-- The state distinguishes growth, finite-cycle search, and a marked side. -/
inductive TrialStage
  | grow (steps : ℕ)
  | search (steps : ℕ)
  | marked (side : ℕ)
  deriving DecidableEq

/-- The current contour and the trial's stage. -/
structure TrialState where
  contour : IntervalState
  stage : TrialStage

/-- The side-hole index of a strict split in the target range with an all-active boundary.
The forward test checks the endpoint at the end of the swallowed window as well. -/
def activeSideIndex (s : IntervalState) (p : Position) (scale : ℕ) : Event → Option ℕ
  | .split j =>
    let tail := (s.labels.rotate p.2).drop 1
    let k := s.labels.length - 1 - j
    if 2 * j + 1 < s.labels.length then
      if scale ^ 2 ≤ j ∧ j < 2 * scale ^ 2 ∧
          ((tail.take (j + 1)).all Label.active) then some p.1 else none
    else if 2 * k + 1 < s.labels.length then
      if scale ^ 2 ≤ k ∧ k < 2 * scale ^ 2 ∧
          ((tail.reverse.take k).all Label.active) then some (p.1 + 1) else none
    else none
  | _ => none

/-- Choose the next continuing-chain peel when the stage has time, depth and perimeter
remaining. The low vertex is the origin of the selected dart in both phases. -/
def TrialState.choose (limits : TrialLimits) (s : TrialState) : Option Position :=
  let canPeel := limits.barrier ≤ s.contour.labels.length
  match s.stage with
  | .grow n =>
    if canPeel ∧ n < limits.growthSteps ∧ s.contour.depth < limits.growthDepth then
      (outgoingLowEdge s.contour.labels).map fun j => (s.contour.hole, j)
    else none
  | .search n =>
    if canPeel ∧ n < limits.searchSteps ∧ s.contour.depth < limits.searchDepth then
      (outgoingLowEdge s.contour.labels).map fun j => (s.contour.hole, j)
    else none
  | .marked _ => none

/-- Update from the actual finite-cycle event. Phase two runs on the finite labels,
including when the active arc meets itself around the contour. -/
def TrialState.update (limits : TrialLimits) (s : TrialState) (p : Position) (e : Event) :
    TrialState :=
  let next := s.contour.advance p e
  match s.stage with
  | .grow n =>
    if limits.target ≤ next.labels.countP Label.active then
      ⟨next.resetLayer, .search 0⟩
    else ⟨next, .grow (n + 1)⟩
  | .search n =>
    match activeSideIndex s.contour p limits.scale e with
    | some j => ⟨next, .marked j⟩
    | none => ⟨next, .search (n + 1)⟩
  | .marked _ => s

/-- A single trial starting at boundary index i. -/
def twoPhasePolicy (limits : TrialLimits) (i : ℕ) : Policy TrialState where
  initial p := ⟨⟨0, 0, (List.replicate p Label.inactive).set i .low⟩, .grow 0⟩
  choose s _ := s.choose limits
  update s _ := s.update limits

/-- A marked trial halts before any peel of the selected side hole. -/
theorem twoPhasePolicy_marked_halts (limits : TrialLimits) (i : ℕ)
    {T : Triangulation} {H : WithHoles T.toRootedMap} {s : TrialState} {j : ℕ}
    (h : s.stage = .marked j) : (twoPhasePolicy limits i).selected H s = none := by
  simp [Policy.selected, twoPhasePolicy, TrialState.choose, h]

/-- Every continuing step of the trial chooses a low edge of its stored contour. -/
theorem TrialState.choose_low {limits : TrialLimits} {s : TrialState} {p : Position}
    (h : s.choose limits = some p) :
    p.1 = s.contour.hole ∧ p.2 ∈ lowEdges s.contour.labels := by
  have hc : (outgoingLowEdge s.contour.labels).map (fun j => (s.contour.hole, j)) = some p := by
    cases hs : s.stage <;> simp only [TrialState.choose, hs] at h
    all_goals first | contradiction | (split at h <;> first | exact h | contradiction)
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hc
  exact ⟨rfl, outgoingLowEdge_mem hj⟩

/-- The selected outgoing dart has a low origin in the stored label list. -/
theorem TrialState.choose_label {limits : TrialLimits} {s : TrialState} {p : Position}
    (h : s.choose limits = some p) : s.contour.labels[p.2]? = some .low := by
  have hc : (outgoingLowEdge s.contour.labels).map (fun j => (s.contour.hole, j)) = some p := by
    cases hs : s.stage <;> simp only [TrialState.choose, hs] at h
    all_goals first | contradiction | (split at h <;> first | exact h | contradiction)
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hc
  obtain ⟨hidx, hlabel, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
  exact List.getElem?_eq_some_iff.mpr ⟨hidx, by simpa using hlabel⟩

/-- A trial never selects a contour below the perimeter barrier. -/
theorem TrialState.choose_barrier {limits : TrialLimits} {s : TrialState} {p : Position}
    (h : s.choose limits = some p) : limits.barrier ≤ s.contour.labels.length := by
  cases hs : s.stage <;> simp only [TrialState.choose, hs] at h
  all_goals first | contradiction |
    (split at h <;> first | exact (by rename_i hh; exact hh.1) | contradiction)

/-- Resetting the layer advances the common bound and keeps all previous certificates. -/
theorem IntervalState.ValidAt.resetLayer {T : RootedMap} {H : WithHoles T}
    {x : T.Vertex} {s : IntervalState} (h : s.ValidAt H x) :
    s.resetLayer.ValidAt H x := by
  obtain ⟨c, f, hc, hl, hlow, harc, hp⟩ := h
  let F (a : Label) := if a.active then Label.low else Label.inactive
  have ha (a : Label) : (F a).active = a.active := by cases a <;> rfl
  have hmap : s.resetLayer.labels = (c.map T.origin).map (F ∘ f) := by
    change s.labels.map F = _
    rw [hl, List.map_map]
  refine ⟨c, F ∘ f, hc, hmap, ?_, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨Label.low, hlow, rfl⟩
  · rw [show Label.active ∘ (F ∘ f) = Label.active ∘ f from funext (fun v => ha (f v))]
    exact harc
  · intro v
    have hh := hp v
    change Label.Certified H x (s.depth + 1) v (F (f v))
    cases he : f v <;> rw [he] at hh
    · trivial
    · obtain ⟨n, hn, hpath⟩ := hh
      exact ⟨n, hn.trans (Nat.le_succ _), hpath⟩
    · exact hh

/-- A nonclosing peel retains a nonempty contour when a low vertex is present. -/
theorem advance_ne_nil {s : IntervalState} (hs : Label.low ∈ s.labels)
    (pos : Position) {e : Event} (he : e ≠ .close) : (s.advance pos e).labels ≠ [] := by
  have neg (a : Label) (l : List Label) (j : ℕ) : retainOrActivate (a :: l) j ≠ [] := by
    unfold retainOrActivate
    split
    · simp
    · intro hz
      have hh := congrArg List.length hz
      simp at hh
  have hrot : s.labels.rotate pos.2 ≠ [] := by
    intro h
    exact List.not_mem_nil ((List.rotate_eq_nil_iff.mp h) ▸ hs)
  unfold IntervalState.advance
  cases h : s.labels.rotate pos.2 with
  | nil => exact False.elim (hrot h)
  | cons a t =>
    cases e with
    | close => exact False.elim (he rfl)
    | grow =>
      dsimp only
      exact List.length_pos_iff.mp (by rw [(finishLayer_counts _).1]; simp)
    | split k =>
      dsimp only
      split <;> apply List.length_pos_iff.mp <;> rw [(finishLayer_counts _).1] <;>
        exact List.length_pos_iff.mpr (neg _ _ _)

/-- The marked or unmarked continuing contour keeps a certified restart vertex
throughout the two-phase trial, provided the barrier excludes closure. -/
theorem twoPhasePolicy_valid (limits : TrialLimits) (hbar : 3 ≤ limits.barrier)
    {T : Triangulation} {i : ℕ} {root : T.Dart} (hi : T.boundary[i]? = some root)
    (n : ℕ) :
    let run := (twoPhasePolicy limits i).run T n
    run.2.contour.ValidAt run.1 (T.origin root) := by
  let P := twoPhasePolicy limits i
  induction n with
  | zero => exact initial_valid hi
  | succ n ih =>
    change (P.run T n).2.contour.ValidAt (P.run T n).1 (T.origin root) at ih
    change (P.run T (n + 1)).2.contour.ValidAt (P.run T (n + 1)).1 (T.origin root)
    rw [Policy.run]
    cases hrun : P.run T n with
    | mk H s =>
      rw [hrun] at ih
      change s.contour.ValidAt H (T.origin root) at ih
      cases hsel : s.choose limits with
      | none => simpa only [P, twoPhasePolicy, hsel] using ih
      | some p =>
        obtain ⟨hd, hlo⟩ := TrialState.choose_low hsel
        have hv := ih
        obtain ⟨c, _, hc, hl, hlow, _, _⟩ := hv
        have hidx : p.2 < c.length := by
          have hh := Finset.mem_range.mp (Finset.mem_filter.mp hlo).1
          simpa only [hl, List.length_map] using hh
        have hpos : p = (s.contour.hole, p.2) := Prod.ext hd rfl
        have hget : atPosition H p = some (c, c[p.2]) := by
          simp [atPosition, hd, hc, List.getElem?_eq_getElem hidx]
        let d := c[p.2]
        let e := event d (after d c)
        have hE : Admissible c.length e := event_admissible (List.getElem_mem hidx)
        have hsize : 3 ≤ c.length := by
          have hh := hbar.trans (TrialState.choose_barrier hsel)
          simpa only [hl, List.length_map] using hh
        have hne : e ≠ .close := by
          intro h
          rw [h] at hE
          change c.length = 2 at hE
          omega
        have hH : H.Reachable := by simpa only [hrun] using P.run_reachable T n
        have hnext : (s.contour.advance p e).ValidAt (H.peel d) (T.origin root) := by
          have hv := advance_valid hH ih hc (List.getElem?_eq_getElem hidx) hlo
          rw [hpos]
          exact hv.resolve_left (advance_ne_nil hlow _ hne)
        have hupdate : (s.update limits p e).contour.ValidAt (H.peel d) (T.origin root) := by
          cases hstage : s.stage with
          | grow j =>
            simp only [TrialState.update, hstage]
            split
            · exact hnext.resetLayer
            · exact hnext
          | search j =>
            simp only [TrialState.update, hstage]
            split <;> exact hnext
          | marked j => simp [TrialState.choose, hstage] at hsel
        simpa only [P, twoPhasePolicy, hsel, hget] using hupdate

/-- A concrete history observes the oriented trace at the successive continuing perimeters. -/
def ObservesCycleTrace {σ : Type*} (P : Policy σ) (T : Triangulation) :
    ℕ → ℕ → List OrientedJump → Prop
  | _, _, [] => True
  | n, p, e :: trace =>
    (∃ (c : List T.Dart) (d : T.Dart), c.length = p ∧
      P.selected (P.run T n).1 (P.run T n).2 = some (c, d) ∧
      event d (after d c) = finiteIntervalEvent p e) ∧
    ObservesCycleTrace P T (n + 1) (nextCyclePerimeter p e) trace

/-- On a concrete continuing-chain prefix, the exact history mass is its initial
history mass times the ordered finite-cycle path weight. -/
theorem boltzmann_cycle_history_mass {σ : Type*} (P : Policy σ)
    (T : Triangulation) [Finite T.Dart] {n p : ℕ} {trace : List OrientedJump}
    (hsteps : ∀ j < n, (P.selected (P.run T j).1 (P.run T j).2).isSome)
    (htrace : ObservesCycleTrace P T n p trace) :
    boltzmann T.perimeter {U | P.SameHistory T U (n + trace.length)} =
      boltzmann T.perimeter {U | P.SameHistory T U n} * finiteCycleTraceWeight p trace := by
  induction trace generalizing n p with
  | nil => simp [finiteCycleTraceWeight]
  | cons e t ih =>
    obtain ⟨⟨c, d, hp, hd, he⟩, ht⟩ := htrace
    have hh (j : ℕ) (hj : j < n + 1) : (P.selected (P.run T j).1 (P.run T j).2).isSome := by
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
      · exact hsteps j hj'
      · simp [hd]
    rw [List.length_cons, show n + (t.length + 1) = n + 1 + t.length by omega,
      ih hh ht, P.boltzmann_history_succ T hh, Policy.selectedWeight, hd]
    dsimp only
    rw [he, hp,
      finiteCycleTraceWeight, mul_assoc]

/-- Every stopped or running trial state supplies a low vertex of the continuing
contour with an exposed path within the current depth budget. -/
theorem twoPhasePolicy_restart (limits : TrialLimits) (hbar : 3 ≤ limits.barrier)
    {T : Triangulation} {i : ℕ} {root : T.Dart} (hi : T.boundary[i]? = some root)
    (n : ℕ) :
    let run := (twoPhasePolicy limits i).run T n
    ∃ c : List T.Dart, run.1.holes[run.2.contour.hole]? = some c ∧
      ∃ (j : ℕ) (d : T.Dart), c[j]? = some d ∧
        ∃ k ≤ run.2.contour.depth, RevealedPath run.1 (T.origin root) k (T.origin d) := by
  obtain ⟨c, f, hc, hl, hlow, _, hcert⟩ := twoPhasePolicy_valid limits hbar hi n
  rw [hl, List.map_map] at hlow
  obtain ⟨d, hd, hf⟩ := List.mem_map.mp hlow
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hd
  refine ⟨c, hc, j, d, hj, ?_⟩
  have hh := hcert (T.origin d)
  change f (T.origin d) = Label.low at hf
  rwa [hf] at hh

private theorem keep_length (labels : List Label) (j : ℕ) :
    (retainOrActivate labels j).length = labels.length := by
  unfold retainOrActivate
  split <;> simp

/-- At every admissible nonclosing step the largest retained contour has at least
half the previous perimeter, including at a tie. -/
theorem IntervalState.advance_half (s : IntervalState) (p : Position) {e : Event}
    (he : Admissible s.labels.length e) (hne : e ≠ .close) :
    s.labels.length ≤ 2 * (s.advance p e).labels.length := by
  unfold IntervalState.advance
  cases h : s.labels.rotate p.2 with
  | nil =>
    change s.labels.length ≤ 2 * s.labels.length
    omega
  | cons a t =>
    have hl := congrArg List.length h
    simp only [List.length_rotate, List.length_cons] at hl
    cases e with
    | close => exact False.elim (hne rfl)
    | grow =>
      dsimp only
      rw [(finishLayer_counts _).1]
      simp only [List.length_cons]
      omega
    | split k =>
      change k < s.labels.length at he
      dsimp only
      split
      · rename_i hh
        rw [(finishLayer_counts _).1, keep_length]
        simp only [List.length_cons, List.length_take]
        simp only [List.length_drop] at hh
        omega
      · rename_i hh
        rw [(finishLayer_counts _).1, keep_length]
        simp only [List.length_cons, List.length_drop]
        simp only [List.length_drop] at hh
        omega

/-- Relabeling for phase two does not affect the largest-child perimeter bound. -/
theorem TrialState.update_half {limits : TrialLimits} {s : TrialState} (p : Position)
    {e : Event} (he : Admissible s.contour.labels.length e) (hne : e ≠ .close) :
    s.contour.labels.length ≤ 2 * (s.update limits p e).contour.labels.length := by
  have hh := s.contour.advance_half p he hne
  cases h : s.stage with
  | grow k =>
    simp only [TrialState.update, h]
    split
    · simpa only [IntervalState.resetLayer, List.length_map] using hh
    · exact hh
  | search k =>
    simp only [TrialState.update, h]
    split <;> exact hh
  | marked j =>
    simp only [TrialState.update, h]
    omega

/-- Stopping on the perimeter barrier leaves at least half the barrier in the
continuing contour of a trial that starts above the barrier. -/
theorem twoPhasePolicy_reservoir_size (limits : TrialLimits) (hbar : 3 ≤ limits.barrier)
    {T : Triangulation} {i : ℕ} {root : T.Dart} (hi : T.boundary[i]? = some root)
    (hstart : limits.barrier ≤ T.perimeter) (n : ℕ) :
    let run := (twoPhasePolicy limits i).run T n
    ∃ c : List T.Dart, run.1.holes[run.2.contour.hole]? = some c ∧
      limits.barrier ≤ 2 * c.length := by
  let P := twoPhasePolicy limits i
  have hx (n : ℕ) : limits.barrier ≤ 2 * (P.run T n).2.contour.labels.length := by
    induction n with
    | zero =>
      have hh : (P.run T 0).2.contour.labels.length = T.perimeter := by
        simp [P, Policy.run, twoPhasePolicy]
      rw [hh]
      omega
    | succ n ih =>
      have hv := twoPhasePolicy_valid limits hbar hi n
      change (P.run T n).2.contour.ValidAt (P.run T n).1 (T.origin root) at hv
      rw [Policy.run]
      cases hr : P.run T n with
      | mk H s =>
        rw [hr] at hv ih
        cases hc : s.choose limits with
        | none => simpa only [P, twoPhasePolicy, hc] using ih
        | some p =>
          cases hpos : atPosition H p with
          | none => simpa only [P, twoPhasePolicy, hc, hpos] using ih
          | some cd =>
            obtain ⟨a, d⟩ := cd
            obtain ⟨c, _, hci, hl, _, _, _⟩ := hv
            obtain ⟨a', ha', hz⟩ := Option.bind_eq_some_iff.mp hpos
            obtain ⟨_, _, hpair⟩ := Option.map_eq_some_iff.mp hz
            have heq : a' = a := congrArg Prod.fst hpair
            subst a'
            rw [(TrialState.choose_low hc).1] at ha'
            have hac : a = c := Option.some.inj (ha'.symm.trans hci)
            subst a
            have hd := (StatefulPeeling.atPosition_mem hpos).2
            have hE := event_admissible hd
            have hlen : s.contour.labels.length = c.length := by
              simpa only [List.length_map] using congrArg List.length hl
            have hsz := TrialState.choose_barrier hc
            have hne : event d (after d c) ≠ .close := by
              intro h
              rw [h] at hE
              change c.length = 2 at hE
              omega
            have hEvent : Admissible s.contour.labels.length (event d (after d c)) := by
              rwa [hlen]
            simpa only [P, twoPhasePolicy, hc, hpos] using
              hsz.trans (TrialState.update_half p hEvent hne)
  obtain ⟨c, _, hc, hl, _, _, _⟩ := twoPhasePolicy_valid limits hbar hi n
  have hh : (P.run T n).2.contour.labels.length = c.length := by
    simpa only [List.length_map] using congrArg List.length hl
  exact ⟨c, hc, hh ▸ hx n⟩

end LemmaF
end PlanarMapsGrowthFragmentations
