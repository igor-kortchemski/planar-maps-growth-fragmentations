/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFRepeatedPolicy

/-!
# The continuing-hole perimeter during restarted trials
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open StatefulPeeling PeelingD2 Proposition3Finite WithHoles

private theorem finishLayer_hole (s : IntervalState) :
    (finishLayer s).hole = s.hole := by
  unfold finishLayer
  split <;> rfl

private theorem retainOrActivate_length (l : List Label) (j : ℕ) :
    (retainOrActivate l j).length = l.length := by
  unfold retainOrActivate
  split <;> simp

/-- At every admissible continuing peel, including a tie, the tracked
perimeter is the largest child of the peeled hole. -/
theorem IntervalState.advance_largest_config {s : IntervalState} {j : ℕ} {q : List ℕ}
    (hq : q[s.hole]? = some s.labels.length) (hp : 0 < s.labels.length) {e : Event}
    (he : Admissible s.labels.length e) (hne : e ≠ .close) :
    let p := s.labels.length
    let t := s.advance (s.hole, j) e
    t.labels.length = (replacementPerimeters p e).foldr max 0 ∧
      (Policy.replaceAt q s.hole p e)[t.hole]? = some t.labels.length ∧
      ∀ scale side, activeSideIndex s (s.hole, j) scale e = some side → t.hole ≠ side := by
  have hidx := (List.getElem?_eq_some_iff.mp hq).1
  have htake : (q.take s.hole).length = s.hole := by simp [Nat.min_eq_left hidx.le]
  have hn : s.labels.rotate j ≠ [] :=
    fun h => (List.rotate_eq_nil_iff.mp h ▸ hp).ne' rfl
  obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hn
  have hh := congrArg List.length hl
  simp only [List.length_rotate, List.length_cons] at hh
  have hlookup (L : List ℕ) (k : ℕ) :
      (q.take s.hole ++ L ++ q.drop (s.hole + 1))[s.hole + k]? =
        (L ++ q.drop (s.hole + 1))[k]? := by
    rw [List.append_assoc, List.getElem?_append_right (by rw [htake]; omega), htake]
    simp
  dsimp only
  unfold IntervalState.advance
  rw [hl]
  cases e with
  | close => exact False.elim (hne rfl)
  | grow =>
    simp only [finishLayer_hole, (finishLayer_counts _).1, List.length_cons,
      replacementPerimeters, List.foldr_cons, List.foldr_nil, Nat.max_zero,
      Policy.replaceAt]
    rw [show l.length + 1 + 1 = s.labels.length + 1 by omega]
    exact ⟨rfl, hlookup [s.labels.length + 1] 0, by simp [activeSideIndex]⟩
  | split k =>
    change k < s.labels.length at he
    dsimp only
    have hcut : (l.drop k).length ≤ k ↔ s.labels.length - k ≤ k + 1 := by
      simp only [List.length_drop]
      omega
    by_cases hfirst : s.labels.length - k ≤ k + 1
    · rw [ite_eq_left (hcut.mpr hfirst)]
      simp only [finishLayer_hole, (finishLayer_counts _).1, retainOrActivate_length,
        List.length_cons, List.length_take, replacementPerimeters, List.foldr_cons,
        List.foldr_nil, Nat.max_zero, Nat.max_eq_left hfirst, Policy.replaceAt]
      rw [Nat.min_eq_left (by omega : k ≤ l.length)]
      refine ⟨rfl, hlookup [k + 1, s.labels.length - k] 0, ?_⟩
      intro scale side hm
      unfold activeSideIndex at hm
      dsimp only at hm
      rw [ite_eq_right (by omega : ¬ 2 * k + 1 < s.labels.length)] at hm
      split at hm
      · split at hm
        · have hs := Option.some.inj hm
          omega
        · contradiction
      · contradiction
    · rw [ite_eq_right (mt hcut.mp hfirst)]
      simp only [finishLayer_hole, (finishLayer_counts _).1, retainOrActivate_length,
        List.length_cons, List.length_drop, replacementPerimeters, List.foldr_cons,
        List.foldr_nil, Nat.max_zero, Nat.max_eq_right (le_of_not_ge hfirst), Policy.replaceAt]
      rw [show l.length - k + 1 = s.labels.length - k by omega, hlookup]
      refine ⟨rfl, rfl, ?_⟩
      intro scale side hm
      unfold activeSideIndex at hm
      dsimp only at hm
      rw [ite_eq_left (by omega : 2 * k + 1 < s.labels.length)] at hm
      split at hm
      · have hs := Option.some.inj hm
        omega
      · contradiction

/-- Compatibility of a round memory with the ordered perimeters. A filling
can change the hole index of the continuing contour but cannot peel that hole. -/
def FillingTrialState.PerimeterInvariant (s : FillingTrialState) (q : List ℕ)
    (barrier : ℕ) : Prop :=
  q[s.continuing.hole]? = some s.continuing.labels.length ∧
  barrier ≤ 2 * s.continuing.labels.length ∧
  match s with
  | .trying t => ∀ j, t.stage ≠ .marked j
  | .filling b t => t.hole < b.first ∨ b.first + b.width ≤ t.hole

/-- Installing a pending restart preserves the ordered-perimeter invariant. -/
theorem restart_perimeter_invariant {limits : TrialLimits} {s : RepeatedTrialState}
    {q : List ℕ} (h : s.current.PerimeterInvariant q limits.barrier) :
    (s.resume limits).current.PerimeterInvariant q limits.barrier := by
  rcases s.resume_spec limits with hsame | ⟨j, _, _, _, hrestart⟩
  · rwa [hsame]
  · rw [hrestart]
    refine ⟨?_, ?_, by simp⟩
    · simpa [FillingTrialState.continuing, IntervalState.restartAt] using h.1
    · simpa [FillingTrialState.continuing, IntervalState.restartAt] using h.2.1

private theorem replaceAt_shiftContinuing {q : List ℕ} {b : SideBlock} {s : IntervalState}
    {p : ℕ} {e : Event}
    (hfirst : b.first < q.length) (hwidth : b.width ≠ 0)
    (hout : s.hole < b.first ∨ b.first + b.width ≤ s.hole) :
    let t := b.shiftContinuing s e
    (Policy.replaceAt q b.first p e)[t.hole]? = q[s.hole]? ∧
      t.labels = s.labels ∧
      (t.hole < b.first ∨ b.first + (b.advance e).width ≤ t.hole) := by
  have hpref : (q.take b.first).length = b.first := by simp [Nat.min_eq_left hfirst.le]
  have hlen : (replacementPerimeters p e).length = (replacementPerimeters 0 e).length := by
    cases e <;> rfl
  dsimp only
  rcases hout with hh | hh
  · rw [SideBlock.shiftContinuing, ite_eq_left hh]
    refine ⟨?_, rfl, Or.inl hh⟩
    unfold Policy.replaceAt
    rw [List.append_assoc, List.getElem?_append_left (show s.hole < (q.take b.first).length by
      rwa [hpref]), List.getElem?_take_of_lt hh]
  · have hnot : ¬ s.hole < b.first := by omega
    let j := s.hole - b.width + (b.advance e).width
    have hj : j = s.hole - 1 + (replacementPerimeters p e).length := by
      dsimp only [j, SideBlock.advance]
      rw [hlen]
      omega
    have hj₁ : b.first + (replacementPerimeters p e).length ≤ j := by omega
    rw [SideBlock.shiftContinuing, ite_eq_right hnot]
    refine ⟨?_, rfl, Or.inr (show b.first + (b.advance e).width ≤ j by dsimp [j]; omega)⟩
    change (Policy.replaceAt q b.first p e)[j]? = q[s.hole]?
    unfold Policy.replaceAt
    rw [List.getElem?_append_right (by simp only [List.length_append, hpref]; exact hj₁),
      List.length_append, hpref, List.getElem?_drop]
    congr 1
    omega

private theorem trial_update_contour_size {limits : TrialLimits} {s : TrialState}
    {pos : Position} {e : Event} (h : ∀ j, s.stage ≠ .marked j) :
    let t := s.update limits pos e
    t.contour.hole = (s.contour.advance pos e).hole ∧
    t.contour.labels.length = (s.contour.advance pos e).labels.length ∧
    ∀ a, t.stage = .marked a → activeSideIndex s.contour pos limits.scale e = some a := by
  cases hs : s.stage with
  | marked a => exact False.elim (h a hs)
  | grow k =>
    simp only [TrialState.update, hs]
    split <;> simp [IntervalState.resetLayer]
  | search k =>
    simp only [TrialState.update, hs]
    split <;> simp_all

private theorem round_advance_perimeter {limits : TrialLimits} {s : FillingTrialState}
    {q : List ℕ} {pos : Position} {e : Event} {p : ℕ}
    (hbar : 3 ≤ limits.barrier) (hs : s.PerimeterInvariant q limits.barrier)
    (hpos : s.choose limits = some pos) (hp : q[pos.1]? = some p)
    (he : Admissible p e) :
    (s.advance limits pos e).PerimeterInvariant (Policy.replaceAt q pos.1 p e)
      limits.barrier := by
  cases s with
  | trying t =>
    change t.choose limits = some pos at hpos
    have hpos' := (TrialState.choose_low hpos).1
    have hbar' := TrialState.choose_barrier hpos
    have hq : q[t.contour.hole]? = some t.contour.labels.length := hs.1
    have hp' : p = t.contour.labels.length := by
      rw [hpos', hq] at hp
      exact (Option.some.inj hp).symm
    subst p
    have hne : e ≠ .close := by
      intro hh
      subst e
      change t.contour.labels.length = 2 at he
      omega
    have hv := IntervalState.advance_largest_config (j := pos.2) hq (by omega) he hne
    have hpos₀ : pos = (t.contour.hole, pos.2) := Prod.ext hpos' rfl
    rw [← hpos₀] at hv
    let v := t.update limits pos e
    let Q := Policy.replaceAt q pos.1 t.contour.labels.length e
    have hu := trial_update_contour_size (limits := limits) (pos := pos) (e := e) hs.2.2
    have hlook : Q[v.contour.hole]? = some v.contour.labels.length := by
      change _[ (t.update limits pos e).contour.hole]? = _
      rw [hu.1, hu.2.1]
      simpa only [Q, hpos'] using hv.2.1
    have hhalf := hbar'.trans (TrialState.update_half (limits := limits) pos he hne)
    change (beginFilling v).PerimeterInvariant Q limits.barrier
    cases hstage : v.stage with
    | grow k | search k =>
      simp only [beginFilling, hstage]
      exact ⟨hlook, hhalf, by simp [hstage]⟩
    | marked a =>
      simp only [beginFilling, hstage]
      have hmark : activeSideIndex t.contour pos limits.scale e = some a := hu.2.2 a hstage
      have hdistinct := hv.2.2 _ _ hmark
      change Q[v.contour.hole]? = some v.contour.labels.length ∧
        limits.barrier ≤ 2 * v.contour.labels.length ∧
        (v.contour.hole < a ∨ a + 1 ≤ v.contour.hole)
      refine ⟨hlook, hhalf, ?_⟩
      change (t.update limits pos e).contour.hole < a ∨ a + 1 ≤ (t.update limits pos e).contour.hole
      rw [hu.1]
      omega
  | filling b t =>
    change b.choose = some pos at hpos
    have hw : b.width ≠ 0 := by
      intro hzero
      simp [SideBlock.choose, hzero] at hpos
    have hpos' : pos = (b.first, 0) := (Option.some.inj
      (by simpa only [SideBlock.choose, ite_eq_right hw] using hpos)).symm
    subst pos
    have hlook := replaceAt_shiftContinuing (p := p) (e := e)
      (List.getElem?_eq_some_iff.mp hp).1 hw hs.2.2
    exact ⟨hlook.1.trans (hlook.2.1.symm ▸ hs.1), hlook.2.1.symm ▸ hs.2.1, hlook.2.2⟩

/-- Throughout the repeated run, the continuing hole exists and retains at
least half the barrier perimeter, including after any side-filling peels. -/
theorem repeatedTrialPolicy_perimeter (limits : TrialLimits) (index rounds : ℕ)
    (hbar : 3 ≤ limits.barrier) {T : Triangulation}
    (hstart : limits.barrier ≤ T.perimeter) (n : ℕ) :
    let P := repeatedTrialPolicy limits index rounds
    let X := P.run T n
    X.2.current.PerimeterInvariant (X.1.holes.map List.length) limits.barrier := by
  let P := repeatedTrialPolicy limits index rounds
  induction n with
  | zero =>
    change ((P.initial T.perimeter).current).PerimeterInvariant
      ((WithHoles.start T.toRootedMap).holes.map List.length) limits.barrier
    have hh : (WithHoles.start T.toRootedMap).holes = [T.boundary] := rfl
    have hlen : T.boundary.length = T.perimeter := length_boundary T.toRootedMap
    refine ⟨?_, ?_, by simp [P, repeatedTrialPolicy, twoPhasePolicy]⟩
    · simp [P, repeatedTrialPolicy, twoPhasePolicy, FillingTrialState.continuing, hh, hlen]
    · simpa [P, repeatedTrialPolicy, twoPhasePolicy, FillingTrialState.continuing] using
        (show limits.barrier ≤ 2 * T.perimeter by omega)
  | succ n ih =>
    let X := P.run T n
    let Y := X.2.resume limits
    let q := X.1.holes.map List.length
    have hY : Y.current.PerimeterInvariant q (limits.atDepth Y.base).barrier :=
      restart_perimeter_invariant ih
    change (P.run T (n + 1)).2.current.PerimeterInvariant
      ((P.run T (n + 1)).1.holes.map List.length) limits.barrier
    by_cases h : (P.selected X.1 X.2).isSome
    · obtain ⟨⟨c, d⟩, hsel⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨pos, hchoice, hpos⟩ := Option.bind_eq_some_iff.mp hsel
      change P.choose X.2 q = some pos at hchoice
      have hround : Y.rounds ≠ 0 := by
        intro hz
        change (if Y.rounds = 0 then none else _) = _ at hchoice
        simp [hz] at hchoice
      have hchoose : Y.current.choose (limits.atDepth Y.base) = some pos := by
        change (if Y.rounds = 0 then none else _) = _ at hchoice
        rwa [ite_eq_right hround] at hchoice
      obtain ⟨a, ha, hp⟩ := Option.bind_eq_some_iff.mp hpos
      obtain ⟨u, hu, heq⟩ := Option.map_eq_some_iff.mp hp
      have hac : a = c := congrArg Prod.fst heq
      have hud : u = d := congrArg Prod.snd heq
      subst a u
      have hP : q[pos.1]? = some c.length := by simp [q, ha]
      have hJ : pos.2 < c.length := (List.getElem?_eq_some_iff.mp hu).1
      let e := event d (after d c)
      have hE : Admissible c.length e := event_admissible (atPosition_mem hpos).2
      have hobs : P.observedEvent T n = some e := by
        change (P.selected X.1 X.2).map _ = _
        rw [hsel]
        rfl
      have hcfg := P.run_config_succ hchoice hP hJ hobs
      rw [hcfg.1, hcfg.2]
      exact round_advance_perimeter hbar hY hchoose hP hE
    · have hsel : P.selected X.1 X.2 = none := by
        cases hh : P.selected X.1 X.2 <;> simp_all
      have heq : P.run T (n + 1) = X := by
        rw [Policy.run]
        change (match P.choose X.2 q with | none => X | some pos => _) = X
        cases hc : P.choose X.2 q with
        | none => rfl
        | some pos =>
          have hn : atPosition X.1 pos = none := by
            simpa [Policy.selected, q, hc] using hsel
          dsimp only
          rw [show atPosition (P.run T n).1 pos = none from hn]
      rw [heq]
      exact ih

/-- The restarted exploration supplies a continuing hole of at least half the
barrier at the terminal transcript time. -/
theorem repeatedTrialPolicy_terminal_perimeter (limits : TrialLimits) (L index rounds : ℕ)
    (hbar : 3 ≤ limits.barrier) (hstart : limits.barrier ≤ L)
    (T : Triangulation) (hp : T.perimeter = L) :
    let P := repeatedTrialPolicy limits index rounds
    let X := P.run T (transcriptTerminalTime P L T)
    ∃ C : List T.Dart, X.1.holes[X.2.current.continuing.hole]? = some C ∧
      limits.barrier ≤ 2 * C.length := by
  let P := repeatedTrialPolicy limits index rounds
  let X := P.run T (transcriptTerminalTime P L T)
  have hh := repeatedTrialPolicy_perimeter limits index rounds hbar (hp.symm ▸ hstart)
    (transcriptTerminalTime P L T)
  have hlookup := hh.1
  rw [List.getElem?_map] at hlookup
  obtain ⟨C, hC, hlen⟩ := Option.map_eq_some_iff.mp hlookup
  refine ⟨C, hC, ?_⟩
  have hb := (repeatedTrialPolicy_perimeter limits index rounds hbar (hp.symm ▸ hstart)
    (transcriptTerminalTime P L T)).2.1
  rwa [hlen]

/-- Above the perimeter barrier, the terminal retained hole supplies the
reservoir whenever its required scale is at most half the barrier. -/
noncomputable def repeatedTrialReservoir_of_barrier (limits : TrialLimits)
    (L i R rounds : ℕ) (c : ℝ)
    (hrounds : 0 < rounds) (hsteps : 0 < limits.growthSteps)
    (hdepth : 0 < limits.growthDepth) (hi : i < L) (hper : limits.barrier ≤ L)
    (hbar : 3 ≤ limits.barrier)
    (hc : 2 * (c * (limits.scale : ℝ) ^ 2) ≤ limits.barrier) :
    ReservoirExploration L i R limits.scale c :=
  repeatedTrialReservoir limits L i R rounds c hrounds hsteps hdepth hi hper fun T _ hp => by
    obtain ⟨C, hC, hlen⟩ := repeatedTrialPolicy_terminal_perimeter limits L i rounds hbar hper T hp
    have hh : (limits.barrier : ℝ) ≤ 2 * C.length := by exact_mod_cast hlen
    exact ⟨C, hC, by linarith⟩

/-- For an observed step, the resumed memory determines whether the peel
is charged to the continuing chain. It selects the tracked perimeter on
a continuing step and keeps the perimeter fixed on a filling step. -/
theorem repeatedTrialPolicy_observed_perimeter (limits : TrialLimits) (index rounds : ℕ)
    (hbar : 3 ≤ limits.barrier) {T : Triangulation} (hstart : limits.barrier ≤ T.perimeter)
    {n : ℕ} {e : Event}
    (hobs : (repeatedTrialPolicy limits index rounds).observedEvent T n = some e) :
    let P := repeatedTrialPolicy limits index rounds
    let X := P.run T n
    let Y := X.2.resume limits
    let p := X.2.current.continuing.labels.length
    let q := (P.run T (n + 1)).2.current.continuing.labels.length
    match Y.current with
    | .trying t =>
      p = t.contour.labels.length ∧ limits.barrier ≤ p ∧ Admissible p e ∧
      q = (replacementPerimeters p e).foldr max 0
    | .filling _ _ => q = p := by
  let P := repeatedTrialPolicy limits index rounds
  let X := P.run T n
  let Y := X.2.resume limits
  let Q := X.1.holes.map List.length
  have hresume : Y.current.continuing.labels.length = X.2.current.continuing.labels.length := by
    rcases X.2.resume_spec limits with hsame | ⟨j, _, _, _, hj⟩
    · change (X.2.resume limits).current.continuing.labels.length = _
      rw [hsame]
    · change (X.2.resume limits).current.continuing.labels.length = _
      rw [hj]
      simp [FillingTrialState.continuing, IntervalState.restartAt]
  have hi := repeatedTrialPolicy_perimeter limits index rounds hbar hstart n
  have hY : Y.current.PerimeterInvariant Q (limits.atDepth Y.base).barrier :=
    restart_perimeter_invariant hi
  obtain ⟨⟨c, d⟩, hsel, heq⟩ := Option.map_eq_some_iff.mp hobs
  obtain ⟨pos, hchoice, hpos⟩ := Option.bind_eq_some_iff.mp hsel
  change P.choose X.2 Q = some pos at hchoice
  have hround : Y.rounds ≠ 0 := by
    intro hz
    change (if Y.rounds = 0 then none else _) = _ at hchoice
    simp [hz] at hchoice
  have hchoose : Y.current.choose (limits.atDepth Y.base) = some pos := by
    change (if Y.rounds = 0 then none else _) = _ at hchoice
    rwa [ite_eq_right hround] at hchoice
  obtain ⟨a, ha, hp⟩ := Option.bind_eq_some_iff.mp hpos
  obtain ⟨u, hu, hcd⟩ := Option.map_eq_some_iff.mp hp
  have hac : a = c := congrArg Prod.fst hcd
  have hud : u = d := congrArg Prod.snd hcd
  subst a u
  change X.1.holes[pos.1]? = some c at ha
  have hP : Q[pos.1]? = some c.length := by simp [Q, ha]
  have hJ : pos.2 < c.length := (List.getElem?_eq_some_iff.mp hu).1
  have hE : Admissible c.length e := heq ▸ event_admissible (atPosition_mem hpos).2
  have hcfg := (P.run_config_succ hchoice hP hJ hobs).1
  change _ = {Y with current := Y.current.advance (limits.atDepth Y.base) pos e} at hcfg
  dsimp only
  change (match Y.current with | .trying t => _ | .filling b t => _)
  rw [hcfg]
  cases hy : Y.current with
  | trying t =>
    rw [hy] at hY hchoose hresume
    have hc := (TrialState.choose_low hchoose).1
    have hb := TrialState.choose_barrier hchoose
    change limits.barrier ≤ t.contour.labels.length at hb
    have hper : Q[t.contour.hole]? = some t.contour.labels.length := hY.1
    have hlen : c.length = t.contour.labels.length := by
      rw [hc, hper] at hP
      exact (Option.some.inj hP).symm
    rw [hlen] at hE
    have hne : e ≠ .close := by
      intro hh
      rw [hh] at hE
      change t.contour.labels.length = 2 at hE
      omega
    have hh := IntervalState.advance_largest_config (j := pos.2) hper (by omega) hE hne
    have hpos₀ : pos = (t.contour.hole, pos.2) := Prod.ext hc rfl
    rw [← hpos₀] at hh
    have hu := trial_update_contour_size (limits := limits.atDepth Y.base)
      (pos := pos) (e := e) hY.2.2
    refine ⟨hresume.symm, hresume ▸ hb, hresume ▸ hE, ?_⟩
    have hbegin (v : TrialState) : (beginFilling v).continuing = v.contour := by
      unfold beginFilling
      split <;> rfl
    change (beginFilling (t.update (limits.atDepth Y.base) pos e)).continuing.labels.length = _
    rw [hbegin, hu.2.1, hh.1]
    exact congrArg (fun p => (replacementPerimeters p e).foldr max 0) hresume
  | filling b t =>
    rw [hy] at hresume
    change (b.shiftContinuing t e).labels.length = _
    rw [← hresume]
    unfold SideBlock.shiftContinuing
    split <;> rfl

/-- The selected hole of a continuing peel has the stored continuing perimeter. -/
theorem repeatedTrialPolicy_charged_perimeter (limits : TrialLimits) (index rounds : ℕ)
    (hbar : 3 ≤ limits.barrier) {T : Triangulation} (hstart : limits.barrier ≤ T.perimeter)
    {n : ℕ} {t : TrialState} {c : List T.Dart} {d : T.Dart}
    (hstage : (((repeatedTrialPolicy limits index rounds).run T n).2.resume limits).current =
      .trying t)
    (hsel : let P := repeatedTrialPolicy limits index rounds
      P.selected (P.run T n).1 (P.run T n).2 = some (c, d)) :
    c.length =
      ((repeatedTrialPolicy limits index rounds).run T n).2.current.continuing.labels.length := by
  let P := repeatedTrialPolicy limits index rounds
  let X := P.run T n
  let Y := X.2.resume limits
  let q := X.1.holes.map List.length
  have hh : Y.current.PerimeterInvariant q limits.barrier :=
    restart_perimeter_invariant (repeatedTrialPolicy_perimeter limits index rounds hbar hstart n)
  obtain ⟨pos, hc, hpos⟩ := Option.bind_eq_some_iff.mp hsel
  have hchoose : t.choose (limits.atDepth Y.base) = some pos := by
    change (if Y.rounds = 0 then none else _) = _ at hc
    split at hc
    · contradiction
    · rwa [hstage] at hc
  obtain ⟨x, hx, hout⟩ := Option.bind_eq_some_iff.mp hpos
  obtain ⟨u, hu, he⟩ := Option.map_eq_some_iff.mp hout
  have he' : x = c := congrArg Prod.fst he
  subst x
  change X.1.holes[pos.1]? = some c at hx
  have hq : q[pos.1]? = some c.length := by simp [q, hx]
  have hev : q[t.contour.hole]? = some t.contour.labels.length := by
    rw [hstage] at hh
    exact hh.1
  rw [(TrialState.choose_low hchoose).1, hev] at hq
  have hlen : c.length = t.contour.labels.length := (Option.some.inj hq).symm
  have hresume : Y.current.continuing.labels.length = X.2.current.continuing.labels.length := by
    rcases X.2.resume_spec limits with hsame | ⟨j, _, _, _, hj⟩
    · change (X.2.resume limits).current.continuing.labels.length = _
      rw [hsame]
    · change (X.2.resume limits).current.continuing.labels.length = _
      rw [hj]
      simp [FillingTrialState.continuing, IntervalState.restartAt]
  rw [hstage] at hresume
  exact hlen.trans hresume

end LemmaF
end PlanarMapsGrowthFragmentations
