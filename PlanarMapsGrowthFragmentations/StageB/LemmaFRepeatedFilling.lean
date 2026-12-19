/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFRepeatedGeometry
public import PlanarMapsGrowthFragmentations.StageB.LemmaFRepeatedCylinders
public import PlanarMapsGrowthFragmentations.StageB.LemmaFCylinderComposition

/-!
# Completing a marked side before the next round starts
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open StatefulPeeling PeelingD2 Proposition3Finite WithHoles

/-- The restarted update acts on the resumed configuration. -/
theorem repeatedTrialPolicy_update (limits : TrialLimits) (index total : ℕ)
    (s : RepeatedTrialState) (q : List ℕ) (p : Position) (e : Event) :
    (repeatedTrialPolicy limits index total).update s q p e =
      {s.resume limits with current :=
        (s.resume limits).current.advance (limits.atDepth (s.resume limits).base) p e} := rfl

/-- While the side block is nonempty, the repeated policy peels its first dart,
keeps the round number, and retains the exterior prefix and suffix of holes. -/
theorem repeatedTrialPolicy_filling_step (limits : TrialLimits) (index total : ℕ)
    (T : Triangulation) {n rounds base : ℕ} (hr : 0 < rounds)
    {b : SideBlock} {s : IntervalState} {L R : List (List T.Dart)}
    (hw : b.width ≠ 0)
    (hs : let P := repeatedTrialPolicy limits index total
      (P.run T n).2 = ⟨rounds, base, .filling b s⟩)
    (hb : b.ValidAt ((repeatedTrialPolicy limits index total).run T n).1 L R) :
    let P := repeatedTrialPolicy limits index total
    (P.selected (P.run T n).1 (P.run T n).2).isSome ∧
      ∃ b' s', (P.run T (n + 1)).2 = ⟨rounds, base, .filling b' s'⟩ ∧
        b'.ValidAt (P.run T (n + 1)).1 L R := by
  let P := repeatedTrialPolicy limits index total
  let X := P.run T n
  have hc : b.choose = some (b.first, 0) := by simp [SideBlock.choose, hw]
  have hresume : X.2.resume limits = ⟨rounds, base, .filling b s⟩ := by
    change X.2 = _ at hs
    rw [hs]
    simp [RepeatedTrialState.resume, FillingTrialState.choose, hc]
  have hchoose : P.choose X.2 (X.1.holes.map List.length) = some (b.first, 0) := by
    change (if (X.2.resume limits).rounds = 0 then none else _) = _
    rw [hresume]
    simpa only [hr.ne', ite_false, FillingTrialState.choose] using hc
  obtain ⟨c, d, hpos⟩ := b.atPosition (P.run_reachable T n) hb hw
  change atPosition X.1 (b.first, 0) = some (c, d) at hpos
  have hsel : P.selected X.1 X.2 = some (c, d) := by
    simp [Policy.selected, hchoose, hpos]
  let e := event d (after d c)
  have heq : P.run T (n + 1) = (X.1.peel d, ⟨rounds, base,
      .filling (b.advance e) (b.shiftContinuing s e)⟩) := by
    rw [Policy.run]
    change (match P.choose X.2 (X.1.holes.map List.length) with
      | none => X
      | some p => match atPosition X.1 p with
        | none => X
        | some (c, d) => (X.1.peel d, P.update X.2 (X.1.holes.map List.length) p
          (event d (after d c)))) = _
    rw [hchoose]
    dsimp only
    rw [hpos]
    simp only [P, repeatedTrialPolicy]
    rw [show ((repeatedTrialPolicy limits index total).run T n).2.resume limits =
      ⟨rounds, base, .filling b s⟩ from hresume]
    rfl
  change (P.selected X.1 X.2).isSome ∧ ∃ b' s',
    (P.run T (n + 1)).2 = ⟨rounds, base, .filling b' s'⟩ ∧
      b'.ValidAt (P.run T (n + 1)).1 L R
  rw [hsel, heq]
  exact ⟨rfl, _, _, rfl, SideBlock.advance_valid (P.run_reachable T n) hb hw hpos⟩

/-- A marked block finishes no later than the terminal time, with its round
number unchanged and only the holes outside the block remaining. -/
theorem repeatedTrialPolicy_filling_completed (limits : TrialLimits) (index total : ℕ)
    (T : Triangulation) {n k rounds base : ℕ} (hr : 0 < rounds)
    {b : SideBlock} {s : IntervalState} {L R : List (List T.Dart)}
    (hs : let P := repeatedTrialPolicy limits index total
      (P.run T n).2 = ⟨rounds, base, .filling b s⟩)
    (hb : b.ValidAt ((repeatedTrialPolicy limits index total).run T n).1 L R)
    (hstop : let P := repeatedTrialPolicy limits index total
      P.selected (P.run T (n + k)).1 (P.run T (n + k)).2 = none) :
    let P := repeatedTrialPolicy limits index total
    ∃ j, n ≤ j ∧ j ≤ n + k ∧ (P.run T j).2.rounds = rounds ∧
      (P.run T j).1.holes = L ++ R := by
  let P := repeatedTrialPolicy limits index total
  induction k generalizing n b s with
  | zero =>
    by_cases hw : b.width = 0
    · obtain ⟨_, M, hM, hh⟩ := hb
      have hnil := List.length_eq_zero_iff.mp (hM.trans hw)
      exact ⟨n, le_rfl, le_rfl, congrArg RepeatedTrialState.rounds hs, by simpa [hnil] using hh⟩
    · have hstep := (repeatedTrialPolicy_filling_step limits index total T hr hw hs hb).1
      change (P.selected (P.run T n).1 (P.run T n).2).isSome at hstep
      change P.selected (P.run T n).1 (P.run T n).2 = none at hstop
      simp [hstop] at hstep
  | succ k ih =>
    by_cases hw : b.width = 0
    · obtain ⟨_, M, hM, hh⟩ := hb
      have hnil := List.length_eq_zero_iff.mp (hM.trans hw)
      exact ⟨n, le_rfl, by omega, congrArg RepeatedTrialState.rounds hs,
        by simpa [hnil] using hh⟩
    · obtain ⟨_, b', s', hs', hb'⟩ :=
        repeatedTrialPolicy_filling_step limits index total T hr hw hs hb
      have ht : n + 1 + k = n + (k + 1) := by omega
      obtain ⟨j, hnj, hj, hjr, hholes⟩ := ih hs' hb' (ht.symm ▸ hstop)
      exact ⟨j, by omega, by omega, hjr, hholes⟩

/-- A favorable filling of an observed marked side produces a count certificate
during that same round, within its distance cap. -/
theorem repeatedTrialPolicy_certifies_filling (limits : TrialLimits) (i total : ℕ)
    (T : Triangulation) [Finite T.Dart] {n terminal rounds base side : ℕ} (hr : 0 < rounds)
    {s : IntervalState} {c : List T.Dart} {t : Triangulation} {x : T.Vertex} {r b : ℕ}
    (hn : n ≤ terminal)
    (hs : let P := repeatedTrialPolicy limits i total
      (P.run T n).2 = ⟨rounds, base, .filling (SideBlock.start side) s⟩)
    (hc : ((repeatedTrialPolicy limits i total).run T n).1.holes[side]? = some c)
    (hstop : let P := repeatedTrialPolicy limits i total
      P.selected (P.run T terminal).1 (P.run T terminal).2 = none)
    (hf : T.IsFilling c t) (hlarge : limits.scale ^ 4 < t.innerVertices)
    (hh : ∀ v, t.height v ≤ b)
    (hboundary : ∀ v ∈ c.map T.origin, ∃ d ≤ r,
      RevealedPath ((repeatedTrialPolicy limits i total).run T n).1 x d v) :
    let P := repeatedTrialPolicy limits i total
    ∃ j, n ≤ j ∧ j ≤ terminal ∧ (P.run T j).2.rounds = rounds ∧
      limits.scale ^ 4 < {v ∈ (P.run T j).1.vertices |
        ∃ d ≤ r + b, RevealedPath (P.run T j).1 x d v}.ncard := by
  let P := repeatedTrialPolicy limits i total
  let H := (P.run T n).1
  let L := H.holes.take side
  let R := H.holes.drop (side + 1)
  have hterminal : n + (terminal - n) = terminal := Nat.add_sub_of_le hn
  obtain ⟨j, hnj, hj, hrj, hholes⟩ := repeatedTrialPolicy_filling_completed limits i total T
    hr hs (block_start_valid hc) (hterminal.symm ▸ hstop)
  have hb (d : T.Dart) (hd : d ∈ c) :
      ∃ e ≤ r, RevealedPath (P.run T j).1 x e (T.origin d) := by
    obtain ⟨e, he, hp⟩ := hboundary _ (List.mem_map_of_mem hd)
    exact ⟨e, he, hp.mono_faces (P.run_faces_mono T hnj)⟩
  have hsplit : H.holes = L ++ c :: R := by
    obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hc
    have hh := List.take_append_drop side H.holes
    rw [List.drop_eq_getElem_cons hi, he] at hh
    exact hh.symm
  exact ⟨j, hnj, hterminal ▸ hj, hrj,
    removed_side_certifies (P.run_reachable T n) (P.run_reachable T j) hsplit hholes
      (P.run_faces_mono T hnj) hf hlarge hh hb⟩

/-- The observed search word ends with a peel of its continuing contour, which
marks the side within the search depth budget. -/
theorem repeated_search_mark_at_step {limits : TrialLimits} {i total rounds base n k : ℕ}
    (hround : 0 < rounds) {T : Triangulation} {s : IntervalState} {u : List OrientedJump}
    (hR : RefinesTrial limits rounds base ⟨s, .search k⟩
      ((repeatedTrialPolicy limits i total).run T n).2)
    (hper : (((repeatedTrialPolicy limits i total).run T n).1.holes.map List.length)[s.hole]? =
      some s.labels.length)
    (hu : PhaseTwoReady (limits.atDepth base) k s u)
    (hobs : (repeatedTrialPolicy limits i total).observes T n (cycleEvents s.labels.length u)) :
    let P := repeatedTrialPolicy limits i total
    ∃ (j side : ℕ) (t : TrialState) (pos : Position) (c : List T.Dart) (d : T.Dart),
      j + 1 = n + (cycleEvents s.labels.length u).length ∧
      (P.run T (j + 1)).2 = embedTrial rounds base
        (t.update (limits.atDepth base) pos (event d (after d c))) ∧
      ((P.run T j).2.resume limits = ⟨rounds, base, .trying t⟩) ∧
      t.contour.depth < base + limits.searchDepth ∧
      t.choose (limits.atDepth base) = some pos ∧
      atPosition (P.run T j).1 pos = some (c, d) ∧
      (t.update (limits.atDepth base) pos (event d (after d c))).stage = .marked side := by
  let P := repeatedTrialPolicy limits i total
  let B := limits.atDepth base
  induction u generalizing n k s with
  | nil => exact False.elim hu
  | cons e u ih =>
    obtain ⟨hl, hbar, hn, hd, he, ht⟩ := hu
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hl
    have hidx := (List.findIdx?_eq_some_iff_getElem.mp hj).choose
    let pos := (s.hole, j)
    let p := s.labels.length
    let E := finiteIntervalEvent p e
    let t := s.advance pos E
    let Z := (P.run T n).1.holes.map List.length
    have hq := finiteCycle_config hper hidx he
    change t.labels.length = nextCyclePerimeter p e ∧
      (Policy.replaceAt Z s.hole p E)[t.hole]? = some t.labels.length at hq
    have hchoose : (TrialState.mk s (.search k)).choose B = some pos := by
      simp [TrialState.choose, hj, hbar, hn, hd, pos, B]
    have hRstep := refinesTrial_step hround i total _ _ Z pos E hR hchoose
    have hE : P.observedEvent T n = some E := hobs.1
    have hc := P.run_config_succ hRstep.1 hper hidx hE
    have hresume : (P.run T n).2.resume limits = embedTrial rounds base ⟨s, .search k⟩ := by
      have hh := hR.eq_of_not_grow (by simp)
      rw [hh]
      simp [embedTrial, beginFilling, RepeatedTrialState.resume, FillingTrialState.choose, hchoose,
        B]
    have hmem : (P.run T (n + 1)).2 =
        embedTrial rounds base ((TrialState.mk s (.search k)).update B pos E) := by
      rw [hc.1]
      rw [repeatedTrialPolicy_update, hresume]
      rfl
    have hper' : ((P.run T (n + 1)).1.holes.map List.length)[t.hole]? =
        some t.labels.length := by rw [hc.2]; exact hq.2
    have hobs' : P.observes T (n + 1) (cycleEvents t.labels.length u) := by
      rw [hq.1]
      exact hobs.2
    change (if (activeSideIndex s (s.hole, (outgoingLowEdge s.labels).getD 0)
      limits.scale E).isSome then u = [] else PhaseTwoReady B (k + 1)
        (phaseOneAdvance s e) u) at ht
    rw [hj, Option.getD_some] at ht
    change (if (activeSideIndex s pos limits.scale E).isSome then _ else _) at ht
    have hup : (TrialState.mk s (.search k)).update B pos E =
        (match activeSideIndex s pos limits.scale E with
          | some side => ⟨t, .marked side⟩ | none => ⟨t, .search (k + 1)⟩) := rfl
    cases hm : activeSideIndex s pos limits.scale E with
    | none =>
      rw [hup, hm] at hmem
      have hnext : PhaseTwoReady B (k + 1) t u := by
        simpa [hm, phaseOneAdvance, hj, t, pos, E, p] using ht
      obtain ⟨j', side, v, p', c, d, heq, hrest⟩ :=
        ih (Or.inl hmem) hper' hnext hobs'
      refine ⟨j', side, v, p', c, d, ?_, hrest⟩
      change j' + 1 = n + (E :: cycleEvents (nextCyclePerimeter p e) u).length
      rw [← hq.1, List.length_cons]
      omega
    | some side =>
      have hnil : u = [] := by simpa [hm] using ht
      subst u
      obtain ⟨⟨c, d⟩, hsel, hEvent⟩ := Option.map_eq_some_iff.mp hE
      obtain ⟨p', hp', hpos⟩ := Option.bind_eq_some_iff.mp hsel
      change P.choose (P.run T n).2 Z = some p' at hp'
      have hpp := Option.some.inj (hRstep.1.symm.trans hp')
      subst p'
      change event d (after d c) = E at hEvent
      refine ⟨n, side, ⟨s, .search k⟩, pos, c, d, rfl, ?_, hresume, hd,
        hchoose, hpos, ?_⟩
      · rwa [hEvent]
      · rw [hEvent, hup, hm]

end LemmaF
end PlanarMapsGrowthFragmentations
