/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFRepeatedPerimeter

/-!
# Certified contour and side filling in the restarted exploration
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open StatefulPeeling PeelingD2 Proposition3Finite WithHoles

/-- A hole with the same boundary retains the contour certificate after exposing
additional faces, even if its position in the hole list changes. -/
theorem IntervalState.ValidAt.move_hole {T : RootedMap} {H J : WithHoles T}
    {x : T.Vertex} {s : IntervalState} (hs : s.ValidAt H x)
    {c : List T.Dart} (hc : H.holes[s.hole]? = some c) {i : ℕ}
    (hi : J.holes[i]? = some c) (hfaces : H.faces ⊆ J.faces) :
    ({s with hole := i} : IntervalState).ValidAt J x := by
  obtain ⟨a, f, ha, hl, hlow, harc, hp⟩ := hs
  have he := Option.some.inj (ha.symm.trans hc)
  subst c
  refine ⟨a, f, hi, hl, hlow, harc, fun v => ?_⟩
  have hh := hp v
  cases h : f v <;> rw [h] at hh
  · trivial
  all_goals obtain ⟨n, hn, hpath⟩ := hh; exact ⟨n, hn, hpath.mono_faces hfaces⟩

/-- Replacing the side block preserves the ordered hole supporting the continuing
contour at its shifted index. -/
theorem SideBlock.shiftContinuing_lookup {T : RootedMap} {H J : WithHoles T}
    {b : SideBlock} {L R : List (List T.Dart)} {s : IntervalState} {e : Event}
    (h : b.ValidAt H L R) (h' : (b.advance e).ValidAt J L R)
    (hout : s.hole < b.first ∨ b.first + b.width ≤ s.hole) :
    J.holes[(b.shiftContinuing s e).hole]? = H.holes[s.hole]? := by
  obtain ⟨hf, M, hm, hH⟩ := h
  obtain ⟨hf', N, hn, hJ⟩ := h'
  rw [hH, hJ]
  unfold SideBlock.shiftContinuing
  rcases hout with hh | hh
  · rw [ite_eq_left hh, List.append_assoc, List.append_assoc]
    have hL : s.hole < L.length := hf ▸ hh
    rw [List.getElem?_append_left hL, List.getElem?_append_left hL]
  · have hh' : ¬ s.hole < b.first := by omega
    rw [ite_eq_right hh', List.getElem?_append_right, List.getElem?_append_right]
    · simp only [List.length_append]
      congr 1
      omega
    · simp only [List.length_append]
      omega
    · change (L ++ N).length ≤ s.hole - b.width + (b.advance e).width
      simp only [List.length_append]
      omega

/-- The selected continuing peel preserves the distance certificate and, if it
records a side, certifies its full boundary at the pre-peel depth plus one. -/
theorem TrialState.update_geometry {limits : TrialLimits} (hbar : 3 ≤ limits.barrier)
    {T : Triangulation} {H : WithHoles T.toRootedMap} (hH : H.Reachable)
    {s : TrialState} {x : T.Vertex} (hs : s.contour.ValidAt H x)
    {pos : Position} (hchoose : s.choose limits = some pos)
    {c : List T.Dart} {d : T.Dart} (hpos : atPosition H pos = some (c, d)) :
    let e := event d (after d c)
    let t := s.update limits pos e
    t.contour.ValidAt (H.peel d) x ∧
      ∀ side, t.stage = .marked side →
        ∃ a : List T.Dart, (H.peel d).holes[side]? = some a ∧
          limits.scale ^ 2 ≤ a.length ∧ a.length ≤ 3 * limits.scale ^ 2 ∧
          ∀ v ∈ a.map T.origin, ∃ n ≤ s.contour.depth + 1, RevealedPath (H.peel d) x n v := by
  obtain ⟨hpos₁, hlow⟩ := TrialState.choose_low hchoose
  have hj : s.contour.labels[pos.2]? = some .low := TrialState.choose_label hchoose
  have hp : pos = (s.contour.hole, pos.2) := Prod.ext hpos₁ rfl
  have hsize := hbar.trans (TrialState.choose_barrier hchoose)
  obtain ⟨c', hc, hh⟩ := Option.bind_eq_some_iff.mp hpos
  obtain ⟨d', hd, heq⟩ := Option.map_eq_some_iff.mp hh
  have he₁ := congrArg Prod.fst heq
  have he₂ := congrArg Prod.snd heq
  change c' = c at he₁
  change d' = d at he₂
  subst c' d'
  rw [hpos₁] at hc
  have hgeom := hs
  obtain ⟨C, f, hC, hlabel, hlow', _, _⟩ := hgeom
  have heC := Option.some.inj (hC.symm.trans hc)
  subst C
  have hlen : s.contour.labels.length = c.length := by simp [hlabel]
  have hdm := (atPosition_mem hpos).2
  let e := event d (after d c)
  have he : Admissible s.contour.labels.length e := by
    rw [hlen]
    exact event_admissible hdm
  have hne : e ≠ .close := by
    intro ht
    rw [ht] at he
    change s.contour.labels.length = 2 at he
    omega
  have hv := advance_valid hH hs hc hd hlow
  have hz := advance_ne_nil hlow' pos hne
  rw [← hp] at hv
  have hvalid : (s.contour.advance pos e).ValidAt (H.peel d) x := hv.resolve_left hz
  change (s.update limits pos e).contour.ValidAt (H.peel d) x ∧
    ∀ side, (s.update limits pos e).stage = .marked side → _
  cases ht : s.stage with
  | grow k =>
    simp only [TrialState.update, ht]
    split
    · exact ⟨hvalid.resetLayer, by simp⟩
    · exact ⟨hvalid, by simp⟩
  | search k =>
    simp only [TrialState.update, ht]
    cases hside : activeSideIndex s.contour pos limits.scale e with
    | some side =>
      refine ⟨hvalid, fun a ha => ?_⟩
      have ha' := TrialStage.marked.inj ha
      subst a
      rw [hp] at hside
      exact activeSideIndex_certificate hH hs hc hd hj hside
    | none =>
      exact ⟨hvalid, by simp⟩
  | marked a => simp [TrialState.choose, ht] at hchoose

/-- The continuing contour is certified and a marked side is explored in a
contiguous block of its descendants. -/
def FillingTrialState.Geometry {T : Triangulation} (s : FillingTrialState)
    (H : WithHoles T.toRootedMap) (x : T.Vertex) : Prop :=
  s.continuing.ValidAt H x ∧ match s with
    | .trying _ => True
    | .filling b _ => ∃ L R, b.ValidAt H L R

private theorem restart_geometry {T : Triangulation} {H : WithHoles T.toRootedMap}
    (hH : H.Reachable) {x : T.Vertex} {limits : TrialLimits} {s : RepeatedTrialState}
    (hs : s.current.Geometry H x) :
    (s.resume limits).current.Geometry H x := by
  rcases s.resume_spec limits with hh | ⟨j, hj, _, _, hh⟩
  · rwa [hh]
  · have hv := RepeatedTrialState.resume_valid limits hH hs.1
    rw [hh] at hv ⊢
    exact ⟨hv, trivial⟩

/-- The descendants of a new side start in a block of width one. -/
theorem block_start_valid {T : RootedMap} {H : WithHoles T} {side : ℕ}
    {c : List T.Dart} (hc : H.holes[side]? = some c) :
    (SideBlock.start side).ValidAt H (H.holes.take side) (H.holes.drop (side + 1)) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hc
  have hh := List.take_append_drop side H.holes
  rw [List.drop_eq_getElem_cons hi, he] at hh
  exact ⟨by simp [SideBlock.start, Nat.min_eq_left hi.le], [c], rfl,
    by simpa [List.append_assoc] using hh.symm⟩

/-- A block peel preserves the certified contour and its block decomposition. -/
theorem round_advance_geometry {limits : TrialLimits} (hbar : 3 ≤ limits.barrier)
    {T : Triangulation} {H : WithHoles T.toRootedMap} (hH : H.Reachable)
    {s : FillingTrialState} {x : T.Vertex} (hs : s.Geometry H x)
    (hi : s.PerimeterInvariant (H.holes.map List.length) limits.barrier)
    {pos : Position} (hc : s.choose limits = some pos)
    {c : List T.Dart} {d : T.Dart} (hpos : atPosition H pos = some (c, d)) :
    (s.advance limits pos (event d (after d c))).Geometry (H.peel d) x := by
  cases s with
  | trying t =>
    obtain ⟨hv, hm⟩ := TrialState.update_geometry hbar hH hs.1 hc hpos
    let v := t.update limits pos (event d (after d c))
    change (beginFilling v).Geometry (H.peel d) x
    cases hstage : v.stage with
    | grow k | search k =>
      simp only [beginFilling, hstage]
      exact ⟨hv, trivial⟩
    | marked side =>
      obtain ⟨a, ha, _, _, _⟩ := hm side hstage
      simp only [beginFilling, hstage]
      exact ⟨hv, _, _, block_start_valid ha⟩
  | filling b t =>
    change b.choose = some pos at hc
    have hw : b.width ≠ 0 := by
      intro hz
      simp [SideBlock.choose, hz] at hc
    have he : pos = (b.first, 0) := (Option.some.inj
      (by simpa only [SideBlock.choose, ite_eq_right hw] using hc)).symm
    subst pos
    obtain ⟨L, R, hblock⟩ := hs.2
    have hnext := SideBlock.advance_valid hH hblock hw hpos
    let e := event d (after d c)
    have hshift := SideBlock.shiftContinuing_lookup hblock hnext hi.2.2
    have hv : t.ValidAt H x := hs.1
    obtain ⟨a, f, ha, hl, hlow, harc, hcert⟩ := hv
    have hnew := hshift.trans ha
    refine ⟨?_, L, R, hnext⟩
    have hfaces : H.faces ⊆ (H.peel d).faces := by
      intro F hF
      exact Set.mem_insert_of_mem _ hF
    have htrans := IntervalState.ValidAt.move_hole (s := t) hs.1 ha hnew hfaces
    change (b.shiftContinuing t e).ValidAt (H.peel d) x
    by_cases hlt : t.hole < b.first
    · simpa only [SideBlock.shiftContinuing, ite_eq_left hlt] using htrans
    · simpa only [SideBlock.shiftContinuing, ite_eq_right hlt] using htrans

/-- Throughout the repeated run, the current low labels are certified from the
original boundary vertex, and every open side block has its declared shape. -/
theorem repeatedTrialPolicy_geometry (limits : TrialLimits) (index rounds : ℕ)
    (hbar : 3 ≤ limits.barrier) {T : Triangulation} (hstart : limits.barrier ≤ T.perimeter)
    {d₀ : T.Dart} (hd₀ : T.boundary[index]? = some d₀) (n : ℕ) :
    let P := repeatedTrialPolicy limits index rounds
    let X := P.run T n
    X.2.current.Geometry X.1 (T.origin d₀) := by
  let P := repeatedTrialPolicy limits index rounds
  induction n with
  | zero => exact ⟨initial_valid hd₀, trivial⟩
  | succ n ih =>
    let X := P.run T n
    let Y := X.2.resume limits
    let Q := X.1.holes.map List.length
    have hreach : X.1.Reachable := P.run_reachable T n
    have hv : Y.current.Geometry X.1 (T.origin d₀) := restart_geometry hreach ih
    have hi : Y.current.PerimeterInvariant Q (limits.atDepth Y.base).barrier :=
      restart_perimeter_invariant (repeatedTrialPolicy_perimeter limits index rounds hbar hstart n)
    change (P.run T (n + 1)).2.current.Geometry (P.run T (n + 1)).1 (T.origin d₀)
    rw [Policy.run]
    change (match P.choose X.2 Q with
      | none => X
      | some p => match atPosition X.1 p with
        | none => X
        | some (c, d) => (X.1.peel d, P.update X.2 Q p (event d (after d c)))).2.current.Geometry
      (match P.choose X.2 Q with
        | none => X
        | some p => match atPosition X.1 p with
          | none => X
          | some (c, d) => (X.1.peel d, P.update X.2 Q p (event d (after d c)))).1 (T.origin d₀)
    cases hchoice : P.choose X.2 Q with
    | none => exact ih
    | some pos =>
      dsimp only
      cases hpos : atPosition X.1 pos with
      | none => exact ih
      | some cd =>
        obtain ⟨c, d⟩ := cd
        have hchoose : Y.current.choose (limits.atDepth Y.base) = some pos := by
          change (if Y.rounds = 0 then none else _) = _ at hchoice
          split at hchoice
          · contradiction
          · exact hchoice
        exact round_advance_geometry (limits := limits.atDepth Y.base)
          hbar hreach hv hi hchoose hpos

end LemmaF
end PlanarMapsGrowthFragmentations
