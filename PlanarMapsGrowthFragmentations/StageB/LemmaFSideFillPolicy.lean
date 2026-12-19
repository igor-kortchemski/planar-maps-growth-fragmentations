/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFMarkedSide

/-!
# Revealing a marked filling without touching the continuing contour
-/

@[expose] public section

open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open WithHoles PeelingD2 StatefulPeeling Proposition3Finite

/-- Descendants of the selected side occupy one contiguous block of the ordered holes. -/
structure SideBlock where
  first : ℕ
  width : ℕ

/-- The block initially consists of just the side polygon. -/
def SideBlock.start (side : ℕ) : SideBlock := ⟨side, 1⟩

/-- Peel dart zero of the first remaining hole of the side block. -/
def SideBlock.choose (b : SideBlock) : Option Position :=
  if b.width = 0 then none else some (b.first, 0)

/-- Only the number of descendant holes changes at a block peel. -/
def SideBlock.advance (b : SideBlock) (e : Event) : SideBlock :=
  {b with width := b.width - 1 + (replacementPerimeters 0 e).length}

/-- The fixed prefix and suffix of holes lie outside the current side block. -/
def SideBlock.ValidAt {T : RootedMap} (b : SideBlock) (H : WithHoles T)
    (L R : List (List T.Dart)) : Prop :=
  b.first = L.length ∧ ∃ M : List (List T.Dart), M.length = b.width ∧ H.holes = L ++ M ++ R

/-- A nonempty side block supplies an actual dart on its first hole. -/
theorem SideBlock.atPosition {T : Triangulation} {H : WithHoles T.toRootedMap}
    (hH : H.Reachable) {L R : List (List T.Dart)} {b : SideBlock}
    (hb : b.ValidAt H L R) (hw : b.width ≠ 0) :
    ∃ c : List T.Dart, ∃ d : T.Dart, atPosition H (b.first, 0) = some (c, d) := by
  obtain ⟨hf, M, hm, hh⟩ := hb
  have hM : M ≠ [] := fun h => hw (by simpa [h] using hm.symm)
  obtain ⟨c, M', rfl⟩ := List.exists_cons_of_ne_nil hM
  have hc : c ∈ H.holes := by rw [hh]; simp
  obtain ⟨d, D, hd⟩ := List.exists_cons_of_ne_nil ((valid_of_reachable hH).nonempty c hc)
  refine ⟨c, d, ?_⟩
  have hidx : H.holes[b.first]? = some c := by
    rw [hh, List.append_assoc, hf, List.getElem?_append_right le_rfl]
    simp
  simp [StatefulPeeling.atPosition, hidx, hd]

/-- Every block peel replaces a descendant in place and retains the fixed prefix and suffix. -/
theorem SideBlock.advance_valid {T : Triangulation} {H : WithHoles T.toRootedMap}
    (hH : H.Reachable) {b : SideBlock} {L R : List (List T.Dart)}
    (hb : b.ValidAt H L R) (hw : b.width ≠ 0) {c : List T.Dart} {d : T.Dart}
    (hsel : StatefulPeeling.atPosition H (b.first, 0) = some (c, d)) :
    (b.advance (event d (after d c))).ValidAt (H.peel d) L R := by
  obtain ⟨hf, M, hm, hh⟩ := hb
  obtain ⟨c', hc', h⟩ := Option.bind_eq_some_iff.mp hsel
  obtain ⟨_, _, hcd⟩ := Option.map_eq_some_iff.mp h
  have hcc : c' = c := congrArg Prod.fst hcd
  have hdd : d ∈ c := (StatefulPeeling.atPosition_mem hsel).2
  subst c'
  cases M with
  | nil => exact False.elim (hw (by simpa using hm.symm))
  | cons a t =>
    have hfirst : H.holes[b.first]? = some a := by
      rw [hh, List.append_assoc, hf, List.getElem?_append_right le_rfl]
      simp
    have he : a = c := Option.some.inj (hfirst.symm.trans hc')
    subst a
    obtain ⟨_, hR⟩ := reachableRegions T H hH
    have hstart : H.holes = L ++ c :: (t ++ R) := by simpa [List.append_assoc] using hh
    let N := peelHole d (after d c)
    have hN : N.length = (replacementPerimeters 0 (event d (after d c))).length := by
      have h := congrArg List.length (replacement_perimeters T.toRootedMap hdd _ rfl)
      cases he : event d (after d c) <;> simpa [N, he, replacementPerimeters] using h
    refine ⟨hf, N ++ t, ?_, ?_⟩
    · simp only [List.length_append, SideBlock.advance]
      rw [hN, ← hm, List.length_cons]
      omega
    · rw [peel_holes_append hR hstart hdd]
      simp [N, List.append_assoc]

/-- Once a side is marked, store its block and the continuing contour. -/
inductive FillingTrialState
  | trying (s : TrialState)
  | filling (b : SideBlock) (contour : IntervalState)

/-- Enter the filling stage when a trial finds a marked side. -/
def beginFilling (s : TrialState) : FillingTrialState :=
  match s.stage with
  | .marked j =>
    .filling (SideBlock.start j) s.contour
  | _ => .trying s

/-- Each peel of the selected side leaves the continuing labels and depth intact.
When the continuing hole is after the side block, its index moves with the block length. -/
def SideBlock.shiftContinuing (b : SideBlock) (s : IntervalState) (e : Event) : IntervalState :=
  if s.hole < b.first then s
  else {s with hole := s.hole - b.width + (b.advance e).width}

/-- After a mark this policy exposes only descendants of the selected side, and
halts once that entire block is gone. -/
def fillingTrialPolicy (limits : TrialLimits) (index : ℕ) : Policy FillingTrialState where
  initial p := .trying ((twoPhasePolicy limits index).initial p)
  choose s _ :=
    match s with
    | .trying t => t.choose limits
    | .filling b _ => b.choose
  update s _ p e :=
    match s with
    | .trying t => beginFilling (t.update limits p e)
    | .filling b t => .filling (b.advance e) (b.shiftContinuing t e)

/-- Following entry to the filling stage, every subsequent state preserves the
unchanged holes outside the side block. -/
theorem fillingTrialPolicy_block (limits : TrialLimits) (index : ℕ) (T : Triangulation)
    {n : ℕ} {b : SideBlock} {s : IntervalState} {L R : List (List T.Dart)}
    (hstage : ((fillingTrialPolicy limits index).run T n).2 = .filling b s)
    (hblock : b.ValidAt ((fillingTrialPolicy limits index).run T n).1 L R) (k : ℕ) :
    let run := (fillingTrialPolicy limits index).run T (n + k)
    ∃ b' s', run.2 = .filling b' s' ∧ b'.ValidAt run.1 L R ∧
      s'.labels = s.labels ∧ s'.depth = s.depth := by
  let P := fillingTrialPolicy limits index
  change (P.run T n).2 = .filling b s at hstage
  change b.ValidAt (P.run T n).1 L R at hblock
  change ∃ b' s', (P.run T (n + k)).2 = .filling b' s' ∧
    b'.ValidAt (P.run T (n + k)).1 L R ∧ s'.labels = s.labels ∧ s'.depth = s.depth
  induction k with
  | zero => exact ⟨b, s, hstage, hblock, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨a, t, hstage', hblock', hl, ht⟩ := ih
    let j := n + k
    have hr : P.run T j = ((P.run T j).1, .filling a t) := Prod.ext rfl hstage'
    change ∃ b' s', (P.run T (j + 1)).2 = .filling b' s' ∧
      b'.ValidAt (P.run T (j + 1)).1 L R ∧ s'.labels = s.labels ∧ s'.depth = s.depth
    by_cases hw : a.width = 0
    · have hrun : P.run T (j + 1) = P.run T j := by
        rw [Policy.run, hr]
        simp [P, fillingTrialPolicy, SideBlock.choose, hw]
      rw [hrun]
      exact ⟨a, t, hstage', hblock', hl, ht⟩
    · obtain ⟨c, d, hpos⟩ := a.atPosition (P.run_reachable T j) hblock' hw
      let e := event d (after d c)
      have hnext := SideBlock.advance_valid (P.run_reachable T j) hblock' hw hpos
      have hcan : P.choose (.filling a t) ((P.run T j).1.holes.map List.length) =
          some (a.first, 0) := by
        change a.choose = _
        simp [SideBlock.choose, hw]
      have hrun : P.run T (j + 1) =
          ((P.run T j).1.peel d, .filling (a.advance e) (a.shiftContinuing t e)) := by
        rw [Policy.run, hr]
        simp only [hcan, hpos]
        rfl
      have hshiftl : (a.shiftContinuing t e).labels = t.labels := by
        unfold SideBlock.shiftContinuing
        split <;> rfl
      have hshiftd : (a.shiftContinuing t e).depth = t.depth := by
        unfold SideBlock.shiftContinuing
        split <;> rfl
      rw [hrun]
      exact ⟨a.advance e, a.shiftContinuing t e, rfl, hnext, hshiftl.trans hl, hshiftd.trans ht⟩

/-- When the extended policy stops in the filling stage, exactly the two lists of
holes outside the side block remain. -/
theorem fillingTrialPolicy_completed (limits : TrialLimits) (index : ℕ) (T : Triangulation)
    {n : ℕ} {b : SideBlock} {s : IntervalState} {L R : List (List T.Dart)}
    (hstage : ((fillingTrialPolicy limits index).run T n).2 = .filling b s)
    (hblock : b.ValidAt ((fillingTrialPolicy limits index).run T n).1 L R) {k : ℕ}
    (hstop : let P := fillingTrialPolicy limits index
      P.selected (P.run T (n + k)).1 (P.run T (n + k)).2 = none) :
    ((fillingTrialPolicy limits index).run T (n + k)).1.holes = L ++ R := by
  let P := fillingTrialPolicy limits index
  obtain ⟨b', s', hstage', hblock', _, _⟩ :=
    fillingTrialPolicy_block limits index T hstage hblock k
  change (P.run T (n + k)).2 = .filling b' s' at hstage'
  change P.selected (P.run T (n + k)).1 (P.run T (n + k)).2 = none at hstop
  by_cases hw : b'.width = 0
  · obtain ⟨_, M, hM, hh⟩ := hblock'
    have hnil : M = [] := List.length_eq_zero_iff.mp (hM.trans hw)
    simpa [hnil] using hh
  · obtain ⟨c, d, hpos⟩ := b'.atPosition (P.run_reachable T (n + k)) hblock' hw
    unfold Policy.selected at hstop
    rw [hstage'] at hstop
    change b'.choose.bind (StatefulPeeling.atPosition (P.run T (n + k)).1) = none at hstop
    simp [SideBlock.choose, hw, hpos] at hstop

/-- Before the marked side is investigated, the two-phase policy and its filling
extension have exactly the same explored map. -/
theorem fillingTrialPolicy_prefix (limits : TrialLimits) (index : ℕ) (T : Triangulation)
    {n : ℕ}
    (hsteps : ∀ j < n, let P := twoPhasePolicy limits index
      (P.selected (P.run T j).1 (P.run T j).2).isSome) :
    let run := (twoPhasePolicy limits index).run T n
    (fillingTrialPolicy limits index).run T n = (run.1, beginFilling run.2) := by
  let P := twoPhasePolicy limits index
  let Q := fillingTrialPolicy limits index
  change ∀ j < n, (P.selected (P.run T j).1 (P.run T j).2).isSome at hsteps
  change Q.run T n = ((P.run T n).1, beginFilling (P.run T n).2)
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp := ih (fun j hj => hsteps j (hj.trans (Nat.lt_succ_self _)))
    have hd := hsteps n (Nat.lt_succ_self _)
    cases hr : P.run T n with
    | mk H s =>
      rw [hr] at hp hd
      have hb : beginFilling s = .trying s := by
        cases hs : s.stage with
        | grow k => simp [beginFilling, hs]
        | search k => simp [beginFilling, hs]
        | marked side => simp [P, twoPhasePolicy, Policy.selected, TrialState.choose, hs] at hd
      rw [Policy.run, Policy.run, hp, hr, hb]
      change _ = _
      cases hc : s.choose limits with
      | none => simp [P, twoPhasePolicy, Policy.selected, hc] at hd
      | some p =>
        cases hpos : atPosition H p with
        | none => simp [P, twoPhasePolicy, Policy.selected, hc, hpos] at hd
        | some cd =>
          obtain ⟨c, d⟩ := cd
          simp [P, Q, fillingTrialPolicy, twoPhasePolicy, hc, hpos]

/-- At the end of a marked trial the filling extension exposes the whole side and
halts, leaving all other holes as they were at the mark. -/
theorem fillingTrialPolicy_terminal (limits : TrialLimits) (index : ℕ)
    (T : Triangulation) [Finite T.Dart] {n side : ℕ}
    (hsteps : ∀ j < n, let P := twoPhasePolicy limits index
      (P.selected (P.run T j).1 (P.run T j).2).isSome)
    (hmark : ((twoPhasePolicy limits index).run T n).2.stage = .marked side)
    {c : List T.Dart} (hc : ((twoPhasePolicy limits index).run T n).1.holes[side]? = some c) :
    let H := ((twoPhasePolicy limits index).run T n).1
    let Q := fillingTrialPolicy limits index
    ∃ k, (Q.selected (Q.run T (n + k)).1 (Q.run T (n + k)).2 = none) ∧
      (Q.run T (n + k)).1.holes = H.holes.take side ++ H.holes.drop (side + 1) ∧
      H.faces ⊆ (Q.run T (n + k)).1.faces := by
  let P := twoPhasePolicy limits index
  let Q := fillingTrialPolicy limits index
  let H := (P.run T n).1
  let L := H.holes.take side
  let R := H.holes.drop (side + 1)
  change (P.run T n).2.stage = .marked side at hmark
  change H.holes[side]? = some c at hc
  have he := fillingTrialPolicy_prefix limits index T hsteps
  change Q.run T n = (H, beginFilling (P.run T n).2) at he
  rw [show beginFilling (P.run T n).2 =
    .filling (SideBlock.start side) (P.run T n).2.contour by simp [beginFilling, hmark]] at he
  have hstage : (Q.run T n).2 =
      .filling (SideBlock.start side) (P.run T n).2.contour := congrArg Prod.snd he
  have hmap : (Q.run T n).1 = H := congrArg Prod.fst he
  have hvalid : (SideBlock.start side).ValidAt (Q.run T n).1 L R := by
    rw [hmap]
    obtain ⟨hs, hc'⟩ := List.getElem?_eq_some_iff.mp hc
    have hh := List.take_append_drop side H.holes
    rw [List.drop_eq_getElem_cons hs, hc'] at hh
    exact ⟨by simp [SideBlock.start, L, Nat.min_eq_left hs.le], [c], rfl,
      by simpa [L, R, List.append_assoc] using hh.symm⟩
  obtain ⟨m, hm, _⟩ := Q.exists_first_stop T
  have hge : m ≤ n + m := by omega
  have hlast := Q.run_eq_after_stop T hm (n + m - m)
  rw [show m + (n + m - m) = n + m by omega] at hlast
  have hstop : Q.selected (Q.run T (n + m)).1 (Q.run T (n + m)).2 = none := by rwa [hlast]
  refine ⟨m, hstop, fillingTrialPolicy_completed limits index T hstage hvalid hstop, ?_⟩
  change H.faces ⊆ (Q.run T (n + m)).1.faces
  rw [← hmap]
  exact Q.run_faces_mono T (Nat.le_add_right _ _)

/-- Increasing the explored face set preserves every revealed path. -/
theorem RevealedPath.mono_faces {T : RootedMap} {H J : WithHoles T}
    (hHJ : H.faces ⊆ J.faces) {x y : T.Vertex} {n : ℕ} (h : RevealedPath H x n y) :
    RevealedPath J x n y := by
  have hsides : H.sides ⊆ J.sides := fun _ hz => hHJ hz
  induction h with
  | start => exact .start
  | step _ hs ih => exact .step ih (hs.imp (fun h => hsides h) (fun h => hsides h))

/-- The filling extension produces an exposed-volume certificate whenever the
marked contour is certified and its filling is large and of bounded height. -/
theorem fillingTrialPolicy_certifies_side (limits : TrialLimits) (index : ℕ)
    (T : Triangulation) [Finite T.Dart] {n side : ℕ}
    (hsteps : ∀ j < n, let P := twoPhasePolicy limits index
      (P.selected (P.run T j).1 (P.run T j).2).isSome)
    (hmark : ((twoPhasePolicy limits index).run T n).2.stage = .marked side)
    {c : List T.Dart} (hc : ((twoPhasePolicy limits index).run T n).1.holes[side]? = some c)
    {t : Triangulation} (hf : T.IsFilling c t) {s r b : ℕ} {x : T.Vertex}
    (hlarge : s ^ 4 < t.innerVertices) (hh : ∀ v, t.height v ≤ b)
    (hboundary : ∀ d ∈ c, ∃ j ≤ r,
      RevealedPath ((twoPhasePolicy limits index).run T n).1 x j (T.origin d)) :
    let P := fillingTrialPolicy limits index
    ∃ k, P.selected (P.run T (n + k)).1 (P.run T (n + k)).2 = none ∧
      s ^ 4 < {v ∈ (P.run T (n + k)).1.vertices |
        ∃ j ≤ r + b, RevealedPath (P.run T (n + k)).1 x j v}.ncard := by
  let P := twoPhasePolicy limits index
  let Q := fillingTrialPolicy limits index
  let H := (P.run T n).1
  obtain ⟨k, hstop, hholes, hmono⟩ := fillingTrialPolicy_terminal limits index T hsteps hmark hc
  obtain ⟨hi, hc'⟩ := List.getElem?_eq_some_iff.mp hc
  have hstart : H.holes = H.holes.take side ++ c :: H.holes.drop (side + 1) := by
    have h := List.take_append_drop side H.holes
    rw [List.drop_eq_getElem_cons hi, hc'] at h
    exact h.symm
  refine ⟨k, hstop, removed_side_certifies (P.run_reachable T n)
    (Q.run_reachable T (n + k)) hstart hholes hmono hf hlarge hh ?_⟩
  intro d hd
  obtain ⟨j, hj, hpath⟩ := hboundary d hd
  exact ⟨j, hj, hpath.mono_faces hmono⟩

end LemmaF
end PlanarMapsGrowthFragmentations
