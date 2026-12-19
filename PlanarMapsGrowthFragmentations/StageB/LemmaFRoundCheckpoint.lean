/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFRoundMass
public import PlanarMapsGrowthFragmentations.StageB.LemmaFRepeatedBudget

/-!
# Round checkpoints and the filtration of unsuccessful trials
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open StatefulPeeling PeelingD2

/-- Volume is already certified at this explored state. -/
def TrialVolumeAt (limits : TrialLimits) (i total radius : ℕ) (T : Triangulation)
    (n : ℕ) : Prop :=
  ∃ d : T.Dart, T.boundary[i]? = some d ∧
    let H := ((repeatedTrialPolicy limits i total).run T n).1
    limits.scale ^ 4 < {v ∈ H.vertices |
      ∃ k ≤ radius, RevealedPath H (T.origin d) k v}.ncard

/-- A checkpoint is time zero or the end of the indicated round, reached
without a barrier crossing or a volume certificate. -/
def TrialCheckpoint (limits : TrialLimits) (i total radius m : ℕ) (T : Triangulation)
    (j n : ℕ) : Prop :=
  let P := repeatedTrialPolicy limits i total
  let X := P.run T n
  (∀ k < n, (P.selected (P.run T k).1 (P.run T k).2).isSome) ∧
  (∀ k ≤ n, m < (P.run T k).2.current.continuing.labels.length) ∧
  ¬ TrialVolumeAt limits i total radius T n ∧
  ((j = 0 ∧ n = 0) ∨
    (0 < j ∧ j ≤ total ∧ X.2.rounds = total + 1 - j ∧
      X.2.current.choose (limits.atDepth X.2.base) = none))

/-- The survivor event after the indicated number of completed rounds. -/
def trialSurvives (limits : TrialLimits) (L i total radius m j : ℕ) : Set Triangulation :=
  {T | Finite T.Dart ∧ T.perimeter = L ∧ ∃ n, TrialCheckpoint limits i total radius m T j n}

/-- Once volume is certified, further peels preserve the certificate. -/
theorem TrialVolumeAt.mono {limits : TrialLimits} {i total radius : ℕ}
    {T : Triangulation} [Finite T.Dart] {n k : ℕ} (hn : n ≤ k)
    (h : TrialVolumeAt limits i total radius T n) : TrialVolumeAt limits i total radius T k := by
  let P := repeatedTrialPolicy limits i total
  let _ : Finite T.Vertex := Quotient.finite _
  obtain ⟨d, hd, hcount⟩ := h
  refine ⟨d, hd, hcount.trans_le ?_⟩
  apply Set.ncard_le_ncard _ (Set.toFinite _)
  rintro v ⟨hv, ell, hell, hp⟩
  have hm := P.run_faces_mono T hn
  obtain ⟨a, ha, rfl⟩ := hv
  exact ⟨⟨a, hm ha, rfl⟩, ell, hell, hp.mono_faces hm⟩

private theorem restart_ready {limits : TrialLimits} {s : RepeatedTrialState}
    (hstop : s.current.choose (limits.atDepth s.base) = none)
    (hround : 1 < s.rounds) (hper : limits.barrier ≤ s.current.continuing.labels.length)
    (hlow : Label.low ∈ s.current.continuing.labels) :
    ∃ j, outgoingLowEdge s.current.continuing.labels = some j ∧
      s.resume limits = ⟨s.rounds - 1, s.current.continuing.depth,
        .trying ⟨s.current.continuing.restartAt j, .grow 0⟩⟩ := by
  have hsome : (outgoingLowEdge s.current.continuing.labels).isSome := by
    rw [outgoingLowEdge, List.findIdx?_isSome, List.any_eq_true]
    exact ⟨.low, hlow, rfl⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨j, hj, by simp [RepeatedTrialState.resume, hstop, hround, hper, hj]⟩

/-- A checkpoint above the barrier with a further round available restarts at
a certified singleton, and the next peel has already charged the new round. -/
theorem checkpoint_restart {limits : TrialLimits} {T : Triangulation}
    {i total n : ℕ} (hbar : 3 ≤ limits.barrier) (hstart : limits.barrier ≤ T.perimeter)
    {d₀ : T.Dart} (hd₀ : T.boundary[i]? = some d₀)
    (hsteps : 0 < limits.growthSteps) (hdepth : 0 < limits.growthDepth) :
    let P := repeatedTrialPolicy limits i total
    let X := P.run T n
    X.2.current.choose (limits.atDepth X.2.base) = none →
    1 < X.2.rounds → limits.barrier ≤ X.2.current.continuing.labels.length →
    ∃ x : IntervalState,
      X.2.resume limits = ⟨X.2.rounds - 1, x.depth, .trying ⟨x, .grow 0⟩⟩ ∧
      x.labels.length = X.2.current.continuing.labels.length ∧
      (X.1.holes.map List.length)[x.hole]? = some x.labels.length ∧
      EncodesInterval x.labels [false] ∧
      (P.selected X.1 X.2).isSome ∧
      (P.run T (n + 1)).2.rounds = X.2.rounds - 1 := by
  let P := repeatedTrialPolicy limits i total
  let X := P.run T n
  change X.2.current.choose (limits.atDepth X.2.base) = none →
    1 < X.2.rounds → limits.barrier ≤ X.2.current.continuing.labels.length → _
  intro hstop hround hper
  have hg := repeatedTrialPolicy_geometry limits i total hbar hstart hd₀ n
  obtain ⟨c, f, hc, hlabels, hlo, _, _⟩ := hg.1
  obtain ⟨j, hj, hresume⟩ := restart_ready (limits := limits) hstop hround hper hlo
  let x := X.2.current.continuing.restartAt j
  have hlen : x.labels.length = X.2.current.continuing.labels.length := by
    simp [x, IntervalState.restartAt]
  have hidx := (List.findIdx?_eq_some_iff_getElem.mp hj).choose
  have henc : EncodesInterval x.labels [false] := singleton_encoding hidx
  have hper' : (X.1.holes.map List.length)[x.hole]? = some x.labels.length := by
    change X.1.holes[X.2.current.continuing.hole]? = some c at hc
    change X.2.current.continuing.labels = _ at hlabels
    simp [x, IntervalState.restartAt, hc, hlabels]
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (henc.outgoingLow_isSome (by simp))
  have haidx := (List.findIdx?_eq_some_iff_getElem.mp ha).choose
  have hchoose : (TrialState.mk x (.grow 0)).choose (limits.atDepth x.depth) = some (x.hole, a) :=
    phaseOne_choose_eq ha (hlen.symm ▸ hper) hsteps
      (by change x.depth < x.depth + limits.growthDepth; omega)
  change X.2.resume limits = ⟨X.2.rounds - 1, x.depth, .trying ⟨x, .grow 0⟩⟩ at hresume
  have hc' : P.choose X.2 (X.1.holes.map List.length) = some (x.hole, a) := by
    change (if (X.2.resume limits).rounds = 0 then none else _) = _
    rw [hresume]
    dsimp only
    rw [ite_eq_right (by omega : X.2.rounds - 1 ≠ 0)]
    exact hchoose
  obtain ⟨c', d, _, hsel⟩ := P.run_selected_position hc' hper' haidx
  have hobs : P.observedEvent T n = some (event d (WithHoles.after d c')) := by
    simp [Policy.observedEvent, hsel]
  have hup := (P.run_config_succ hc' hper' haidx hobs).1
  have hround' : (P.run T (n + 1)).2.rounds = X.2.rounds - 1 := by
    rw [hup, repeatedTrialPolicy_update]
    change (X.2.resume limits).rounds = _
    rw [hresume]
  have hhsel : (P.selected X.1 X.2).isSome := Option.isSome_iff_exists.mpr ⟨_, hsel⟩
  exact ⟨x, hresume, hlen, hper', henc, hhsel, hround'⟩

private theorem rounds_after_selected {limits : TrialLimits} {i total n : ℕ} {T : Triangulation}
    (h : let P := repeatedTrialPolicy limits i total
      (P.selected (P.run T n).1 (P.run T n).2).isSome) :
    let P := repeatedTrialPolicy limits i total
    (P.run T (n + 1)).2.rounds = ((P.run T n).2.resume limits).rounds := by
  let P := repeatedTrialPolicy limits i total
  let X := P.run T n
  obtain ⟨⟨c, d⟩, hsel⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨pos, hc, hpos⟩ := Option.bind_eq_some_iff.mp hsel
  change P.choose X.2 (X.1.holes.map List.length) = some pos at hc
  change atPosition X.1 pos = some (c, d) at hpos
  have hh : (P.run T (n + 1)).2 =
      P.update X.2 (X.1.holes.map List.length) pos (event d (WithHoles.after d c)) := by
    rw [Policy.run]
    change (match P.choose X.2 (X.1.holes.map List.length) with
      | none => X
      | some p => match atPosition X.1 p with
        | none => X
        | some (c, d) => (X.1.peel d, P.update X.2 (X.1.holes.map List.length) p
          (event d (WithHoles.after d c)))).2 = _
    rw [hc]
    dsimp only
    rw [hpos]
  change (P.run T (n + 1)).2.rounds = _
  rw [hh, repeatedTrialPolicy_update]

private theorem rounds_drop_of_completed {limits : TrialLimits} {i total n : ℕ}
    {T : Triangulation} (h : let P := repeatedTrialPolicy limits i total
      (P.selected (P.run T n).1 (P.run T n).2).isSome)
    (hc : let X := (repeatedTrialPolicy limits i total).run T n
      X.2.current.choose (limits.atDepth X.2.base) = none) :
    let P := repeatedTrialPolicy limits i total
    (P.run T (n + 1)).2.rounds + 1 = (P.run T n).2.rounds := by
  let P := repeatedTrialPolicy limits i total
  let X := P.run T n
  have hh := rounds_after_selected h
  change (P.run T (n + 1)).2.rounds + 1 = X.2.rounds
  rw [hh]
  rcases X.2.resume_spec limits with hs | ⟨_, _, hr, _, hs⟩
  · have hn : P.choose X.2 (X.1.holes.map List.length) = none := by
      change (if (X.2.resume limits).rounds = 0 then none else _) = _
      rw [hs]
      rw [hc]
      split <;> rfl
    change (P.selected X.1 X.2).isSome at h
    simp [Policy.selected, hn] at h
  · rw [hs]
    dsimp only
    omega

/-- Each survivor has a unique checkpoint for its completed-round count. -/
theorem TrialCheckpoint.unique {limits : TrialLimits} {i total radius m j n n' : ℕ}
    {T : Triangulation}
    (h : TrialCheckpoint limits i total radius m T j n)
    (h' : TrialCheckpoint limits i total radius m T j n') : n = n' := by
  let P := repeatedTrialPolicy limits i total
  have hlt : ∀ {a b}, TrialCheckpoint limits i total radius m T j a →
      TrialCheckpoint limits i total radius m T j b → a < b → False := by
    intro a b ha hb hab
    rcases ha.2.2.2 with ⟨hzero, ha⟩ | ⟨hj, _, ha, hc⟩
    · rcases hb.2.2.2 with ⟨_, hb⟩ | ⟨hj, _⟩ <;> omega
    · rcases hb.2.2.2 with ⟨hz, _⟩ | ⟨_, _, hb', _⟩
      · omega
      have hh := rounds_drop_of_completed (hb.1 a hab) hc
      have hm := repeatedTrialPolicy_rounds_antitone limits i total T (show a + 1 ≤ b by omega)
      change (P.run T b).2.rounds ≤ (P.run T (a + 1)).2.rounds at hm
      change (P.run T (a + 1)).2.rounds + 1 = (P.run T a).2.rounds at hh
      change (P.run T a).2.rounds = total + 1 - j at ha
      change (P.run T b).2.rounds = total + 1 - j at hb'
      omega
  rcases lt_trichotomy n n' with hh | hh | hh
  · exact False.elim (hlt h h' hh)
  · exact hh
  · exact False.elim (hlt h' h hh)

/-- The next checkpoint contains a predecessor checkpoint. -/
theorem TrialCheckpoint.previous {limits : TrialLimits} {i total radius m j n : ℕ}
    {T : Triangulation} [Finite T.Dart]
    (h : TrialCheckpoint limits i total radius m T (j + 1) n) :
    ∃ k ≤ n, TrialCheckpoint limits i total radius m T j k := by
  let P := repeatedTrialPolicy limits i total
  by_cases hj : j = 0
  · subst j
    exact ⟨0, Nat.zero_le _, by simp, fun _ hk => h.2.1 _ (hk.trans (Nat.zero_le _)),
      fun hv => h.2.2.1 (hv.mono (Nat.zero_le _)), Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨_, hjtotal, hnround, _⟩ := h.2.2.2.resolve_left (by simp)
  change (P.run T n).2.rounds = total + 1 - (j + 1) at hnround
  have he : ∃ t, (P.run T t).2.rounds ≤ total - j := ⟨n, by omega⟩
  let t := Nat.find he
  have ht₀ := Nat.find_spec he
  have htn : t ≤ n := Nat.find_min' he (by omega)
  have ht : 0 < t := by
    by_contra! hzero
    have hz : t = 0 := by omega
    change (P.run T t).2.rounds ≤ total - j at ht₀
    rw [hz] at ht₀
    change total ≤ total - j at ht₀
    omega
  let k := t - 1
  have hkt : k + 1 = t := by omega
  have hkn : k < n := by omega
  have hbefore := Nat.find_min he (show k < t by omega)
  have hnext := (repeatedTrialPolicy_step_budget limits i total T k).2.2
  change ¬ (P.run T k).2.rounds ≤ total - j at hbefore
  change (P.run T t).2.rounds ≤ total - j at ht₀
  change (P.run T k).2.rounds ≤ (P.run T (k + 1)).2.rounds + 1 at hnext
  rw [hkt] at hnext
  have hkround : (P.run T k).2.rounds = total + 1 - j := by omega
  refine ⟨k, hkn.le, fun l hl => h.1 l (hl.trans hkn),
    fun l hl => h.2.1 l (hl.trans hkn.le), fun hv => h.2.2.1 (hv.mono hkn.le),
    Or.inr ⟨by omega, by omega, hkround, ?_⟩⟩
  cases hc : (P.run T k).2.current.choose (limits.atDepth (P.run T k).2.base) with
  | none => rfl
  | some pos =>
    have hh := rounds_after_selected (h.1 k hkn)
    have hsame : (P.run T k).2.resume limits = (P.run T k).2 := by
      simp [RepeatedTrialState.resume, hc]
    change (P.run T (k + 1)).2.rounds = ((P.run T k).2.resume limits).rounds at hh
    rw [hsame, hkt] at hh
    omega

/-- A checkpoint failing the volume test cannot coexist with a volume
certificate obtained during its completed round. -/
theorem TrialCheckpoint.excludes_roundWitness {limits : TrialLimits}
    {L i total radius m j n : ℕ} {T : Triangulation} [Finite T.Dart]
    (h : TrialCheckpoint limits i total radius m T (j + 1) n) :
    T ∉ roundWitness limits L i total (total - j) radius := by
  let P := repeatedTrialPolicy limits i total
  obtain ⟨_, _, hr, hc⟩ := h.2.2.2.resolve_left (by simp)
  rintro ⟨_, _, k, d, hd, hk, hcount⟩
  have hv : TrialVolumeAt limits i total radius T k := ⟨d, hd, hcount⟩
  apply h.2.2.1
  by_cases hkn : k ≤ n
  · exact hv.mono hkn
  cases hsel : P.selected (P.run T n).1 (P.run T n).2 with
  | none =>
    have hh := P.run_eq_after_stop T hsel (k - n)
    rw [show n + (k - n) = k by omega] at hh
    change limits.scale ^ 4 < {v ∈ (P.run T k).1.vertices |
      ∃ l ≤ radius, RevealedPath (P.run T k).1 (T.origin d) l v}.ncard at hcount
    exact ⟨d, hd, by simpa only [hh] using hcount⟩
  | some cd =>
    have hp : (P.selected (P.run T n).1 (P.run T n).2).isSome := by simp [hsel]
    have hh := rounds_drop_of_completed hp hc
    have hle := repeatedTrialPolicy_rounds_antitone limits i total T (show n + 1 ≤ k by omega)
    change (P.run T k).2.rounds ≤ (P.run T (n + 1)).2.rounds at hle
    change (P.run T (n + 1)).2.rounds + 1 = (P.run T n).2.rounds at hh
    change (P.run T n).2.rounds = total + 1 - (j + 1) at hr
    change (P.run T k).2.rounds = total - j at hk
    omega

end LemmaF
end PlanarMapsGrowthFragmentations
