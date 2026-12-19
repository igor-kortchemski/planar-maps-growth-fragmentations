/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFExposedIso

/-!
# Reservoir certificates read from the completed transcript
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open StatefulPeeling PeelingD2 Proposition3Finite Counting

/-- Finite maps have a stopping time for every stateful policy. -/
theorem finite_stop_exists {σ : Type*} (P : Policy σ)
    (T : Triangulation) (h : Finite T.Dart) :
    ∃ n, P.selected (P.run T n).1 (P.run T n).2 = none := by
  let := h
  obtain ⟨n, hn, _⟩ := P.exists_first_stop T
  exact ⟨n, hn⟩

/-- On the required finite support, take the first stopping time of the policy.
The default time outside that support is zero. -/
noncomputable def transcriptTerminalTime {σ : Type*} (P : Policy σ)
    (L : ℕ) (T : Triangulation) : ℕ :=
  if h : Finite T.Dart ∧ T.perimeter = L then Nat.find (finite_stop_exists P T h.1) else 0

/-- The selected policy has stopped at its first terminal time on the finite support. -/
theorem transcriptTerminalTime_spec {σ : Type*} (P : Policy σ) {L : ℕ} {T : Triangulation}
    (h : Finite T.Dart ∧ T.perimeter = L) :
    let n := transcriptTerminalTime P L T
    P.selected (P.run T n).1 (P.run T n).2 = none ∧
      ∀ j < n, (P.selected (P.run T j).1 (P.run T j).2).isSome := by
  simp only [transcriptTerminalTime, dite_eq_left h]
  refine ⟨Nat.find_spec (finite_stop_exists P T h.1), ?_⟩
  intro j hj
  cases hsel : P.selected (P.run T j).1 (P.run T j).2 with
  | none => exact False.elim (Nat.find_min (finite_stop_exists P T h.1) hj hsel)
  | some cd => simp

/-- A performed history has one transcript entry for each peel. -/
theorem transcript_length {σ : Type*} (P : Policy σ) (T : Triangulation)
    (n : ℕ) (hsteps : ∀ j < n, (P.selected (P.run T j).1 (P.run T j).2).isSome) :
    (P.transcript T n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨⟨c, d⟩, h⟩ := Option.isSome_iff_exists.mp (hsteps n (Nat.lt_succ_self _))
    simp [Policy.transcript, Policy.observedEvent, h,
      ih (fun j hj => hsteps j (hj.trans (Nat.lt_succ_self _)))]

/-- At the terminal transcript, suppress the reservoir index if the exposed volume
certificate already holds. The empty transcript is reserved for maps off support. -/
noncomputable def transcriptReservoirIndex {σ : Type*} (P : Policy σ)
    (keep : σ → ℕ) (L i R s : ℕ) (state : σ × List Event) : Option ℕ :=
  if state.2 = [] ∨ transcriptCertifies P L i R s state.2 then none else some (keep state.1)

private theorem transcriptTerminalTime_iso {σ : Type*} (P : Policy σ) {L : ℕ}
    {T U : Triangulation} (e : MapIso T.toRootedMap U.toRootedMap)
    (hT : Finite T.Dart ∧ T.perimeter = L) :
    transcriptTerminalTime P L T = transcriptTerminalTime P L U := by
  let := hT.1
  have hU : Finite U.Dart ∧ U.perimeter = L :=
    ⟨Finite.of_equiv _ e.darts, e.perimeter ▸ hT.2⟩
  rw [transcriptTerminalTime, dite_eq_left hT, transcriptTerminalTime, dite_eq_left hU]
  apply Nat.find_congr'
  intro n
  obtain ⟨hf, hm⟩ := P.run_iso e n
  rw [← hm, P.selected_iso hf]
  simp

/-- Attach a measurable success verdict and a reservoir index to a terminating
policy. The input specifies the perimeter bound of the designated remaining
hole on the finite support, and a first peel on that support. -/
noncomputable def certifiedTranscriptReservoir {σ : Type} (P : Policy σ)
    (keep : σ → ℕ) (L i R s : ℕ) (c : ℝ)
    (hfirst : ∀ T : Triangulation, Finite T.Dart → T.perimeter = L →
      (P.selected (P.run T 0).1 (P.run T 0).2).isSome)
    (hkeep : ∀ T : Triangulation, Finite T.Dart → T.perimeter = L →
      let X := P.run T (transcriptTerminalTime P L T)
      ∃ C : List T.Dart, X.1.holes[keep X.2]? = some C ∧ c * (s : ℝ) ^ 2 ≤ C.length) :
    ReservoirExploration L i R s c where
  Memory := σ × List Event
  policy := P.recorded
  terminalTime := transcriptTerminalTime P L
  reservoir := fun state _ => transcriptReservoirIndex P keep L i R s state
  failureMeasurable := by
    let B := {T : Triangulation |
      (transcriptReservoirIndex P keep L i R s
        (P.recorded.run T (transcriptTerminalTime P L T)).2).isSome}
    change MeasurableSet B
    have hB : B = {T | Finite T.Dart ∧ T.perimeter = L ∧ T ∈ B} := by
      ext T
      by_cases h : Finite T.Dart ∧ T.perimeter = L
      · simp [h.1, h.2]
      · have hb : T ∉ B := by
          simp [B, transcriptTerminalTime, h, Policy.run, Policy.recorded, transcriptReservoirIndex]
        exact iff_of_false hb (fun h' => h ⟨h'.1, h'.2.1⟩)
    rw [hB]
    apply measurable_finite_event L
    intro T U hIso hT
    by_cases hTs : Finite T.Dart ∧ T.perimeter = L
    · obtain ⟨e⟩ := Counting.iso_mapIso hIso
      have ht := transcriptTerminalTime_iso P e hTs
      have he := ((P.recorded).run_iso e (transcriptTerminalTime P L U)).2
      change (transcriptReservoirIndex P keep L i R s
        (P.recorded.run T (transcriptTerminalTime P L T)).2).isSome at hT
      change (transcriptReservoirIndex P keep L i R s
        (P.recorded.run U (transcriptTerminalTime P L U)).2).isSome
      rwa [ht, he] at hT
    · exact False.elim (hTs ⟨(hB ▸ hT).1, (hB ▸ hT).2.1⟩)
  stopped := by
    intro T hT hp
    have hs := transcriptTerminalTime_spec P ⟨hT, hp⟩
    refine ⟨?_, fun k hk => ?_⟩
    · rw [P.recorded_run]
      exact hs.1
    · rw [P.recorded_run]
      exact hs.2 k hk
  certifies := by
    intro T hT hp d hd
    let := hT
    let n := transcriptTerminalTime P L T
    have hs := transcriptTerminalTime_spec P ⟨hT, hp⟩
    change P.selected (P.run T n).1 (P.run T n).2 = none ∧ _ at hs
    have hn : n ≠ 0 := by
      intro hn'
      have h := hfirst T hT hp
      rw [← hn', hs.1] at h
      contradiction
    have hw := transcript_length P T n hs.2
    have hword : P.transcript T n ≠ [] := by
      intro hn'
      rw [hn', List.length_nil] at hw
      exact hn hw.symm
    change (match transcriptReservoirIndex P keep L i R s (P.recorded.run T n).2 with
      | none => s ^ 4 < {v ∈ (P.recorded.run T n).1.vertices |
          ∃ j ≤ R, RevealedPath (P.recorded.run T n).1 (T.origin d) j v}.ncard
      | some j => ∃ C : List T.Dart, (P.recorded.run T n).1.holes[j]? = some C ∧
          c * (s : ℝ) ^ 2 ≤ C.length)
    rw [P.recorded_run]
    dsimp only [transcriptReservoirIndex]
    by_cases he : transcriptCertifies P L i R s (P.transcript T n)
    · rw [ite_eq_left (Or.inr he)]
      have hh := he.sound hp hd (by rw [hw])
      rwa [hw] at hh
    · rw [ite_eq_right (fun h => h.elim hword he)]
      exact hkeep T hT hp

end LemmaF
end PlanarMapsGrowthFragmentations
