/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFSurvival

/-!
# Relating the terminal reservoir verdict to the two failure events
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open StatefulPeeling PeelingD2

private theorem current_choice_has_dart {limits : TrialLimits} {T : Triangulation}
    {H : WithHoles T.toRootedMap} (hH : H.Reachable) {x : T.Vertex}
    {s : FillingTrialState} (hv : s.Geometry H x)
    {pos : Position} (hpos : s.choose limits = some pos) :
    (atPosition H pos).isSome := by
  cases s with
  | trying t =>
    have hh := TrialState.choose_low hpos
    obtain ⟨c, f, hc, hlabels, _, _, _⟩ := hv.1
    change H.holes[t.contour.hole]? = some c at hc
    change t.contour.labels = _ at hlabels
    have hi := Finset.mem_range.mp (Finset.mem_filter.mp hh.2).1
    have hi' : pos.2 < c.length := by simpa [hlabels] using hi
    have hpos' : atPosition H pos = some (c, c[pos.2]) := by
      simp [atPosition, hh.1, hc, List.getElem?_eq_getElem hi']
    simp [hpos']
  | filling b t =>
    change b.choose = some pos at hpos
    have hw : b.width ≠ 0 := by
      intro hz
      simp [SideBlock.choose, hz] at hpos
    have he : pos = (b.first, 0) := (Option.some.inj
      (by simpa only [SideBlock.choose, ite_eq_right hw] using hpos)).symm
    subst pos
    obtain ⟨L, R, hb⟩ := hv.2
    obtain ⟨c, d, hh⟩ := b.atPosition hH hb hw
    simp [hh]

/-- At the terminal time the current round has completed. If another round is
available and the perimeter stays above the threshold, the policy cannot stop. -/
theorem repeatedTrialPolicy_terminal_round {limits : TrialLimits} {i total n : ℕ}
    (hbar : 3 ≤ limits.barrier) (hr : 0 < total)
    (hsteps : 0 < limits.growthSteps) (hdepth : 0 < limits.growthDepth)
    {T : Triangulation} (hstart : limits.barrier ≤ T.perimeter)
    {d₀ : T.Dart} (hd₀ : T.boundary[i]? = some d₀)
    (hstop : let P := repeatedTrialPolicy limits i total
      P.selected (P.run T n).1 (P.run T n).2 = none)
    (hper : limits.barrier ≤
      ((repeatedTrialPolicy limits i total).run T n).2.current.continuing.labels.length) :
    let X := (repeatedTrialPolicy limits i total).run T n
    X.2.rounds = 1 ∧ X.2.current.choose (limits.atDepth X.2.base) = none := by
  let P := repeatedTrialPolicy limits i total
  let X := P.run T n
  have hn : 0 < X.2.rounds := (repeatedTrialPolicy_depth limits i total hr T n).1
  have hgeo := repeatedTrialPolicy_geometry limits i total hbar hstart hd₀ n
  have hc : X.2.current.choose (limits.atDepth X.2.base) = none := by
    cases hh : X.2.current.choose (limits.atDepth X.2.base) with
    | none => rfl
    | some pos =>
      have hresume : X.2.resume limits = X.2 := by simp [RepeatedTrialState.resume, hh]
      have hp : P.choose X.2 (X.1.holes.map List.length) = some pos := by
        change (if (X.2.resume limits).rounds = 0 then none else _) = _
        rw [hresume, ite_eq_right (Nat.ne_of_gt hn)]
        exact hh
      have hSome := current_choice_has_dart (P.run_reachable T n) hgeo hh
      change P.selected X.1 X.2 = none at hstop
      rw [Policy.selected, hp, Option.bind_some] at hstop
      change (atPosition X.1 pos).isSome = true at hSome
      rw [hstop] at hSome
      contradiction
  change X.2.rounds = 1 ∧ _
  refine ⟨?_, hc⟩
  by_contra hn'
  have hr' : 1 < X.2.rounds := by omega
  obtain ⟨_, _, _, _, _, hp, _⟩ := checkpoint_restart hbar hstart hd₀ hsteps hdepth hc hr' hper
  simp [hstop] at hp

/-- On a failure of the actual reservoir verdict, there was either a comparison
barrier crossing or no volume certificate at the last round checkpoint. -/
theorem repeatedTrialReservoir_failure_subset (limits : TrialLimits) (L i R total m : ℕ)
    (c : ℝ) (hr : 0 < total) (hsteps : 0 < limits.growthSteps) (hdepth : 0 < limits.growthDepth)
    (hi : i < L) (hper : limits.barrier ≤ L) (hbar : 3 ≤ limits.barrier)
    (hc : 2 * (c * (limits.scale : ℝ) ^ 2) ≤ limits.barrier) (hm : limits.barrier ≤ m) :
    (repeatedTrialReservoir_of_barrier limits L i R total c
      hr hsteps hdepth hi hper hbar hc).failure ⊆
      repeatedTrialBarrier limits L i total m ∪ trialSurvives limits L i total R m total := by
  let P := repeatedTrialPolicy limits i total
  intro T hT
  change (transcriptReservoirIndex P (fun s => s.current.continuing.hole)
    L i R limits.scale (P.recorded.run T (transcriptTerminalTime P L T)).2).isSome at hT
  have hF : Finite T.Dart ∧ T.perimeter = L := by
    by_contra hn
    simp [transcriptTerminalTime, hn, Policy.run, Policy.recorded, transcriptReservoirIndex] at hT
  let := hF.1
  let n := transcriptTerminalTime P L T
  have hs := transcriptTerminalTime_spec P hF
  change P.selected (P.run T n).1 (P.run T n).2 = none ∧ _ at hs
  by_cases h : T ∈ repeatedTrialBarrier limits L i total m
  · exact Or.inl h
  right
  have hp (k : ℕ) (hk : k ≤ n) : m < (P.run T k).2.current.continuing.labels.length := by
    by_contra! hle
    exact h ⟨hF.1, hF.2, k, fun j hj => hs.2 j (hj.trans_le hk), hle⟩
  have hnvolume : ¬ TrialVolumeAt limits i total R T n := by
    rintro ⟨d, hd, hcount⟩
    have hword := transcript_length P T n hs.2
    have hcert : transcriptCertifies P L i R limits.scale (P.transcript T n) := by
      refine ⟨T, d, hF.1, hF.2, hd, ?_, ?_, ?_⟩
      · rw [hword]
        exact hs.2
      · rw [hword]
      · rw [hword]
        exact hcount
    change (transcriptReservoirIndex P (fun s => s.current.continuing.hole)
      L i R limits.scale (P.recorded.run T n).2).isSome at hT
    rw [P.recorded_run] at hT
    have hh : (P.transcript T n = [] ∨
      transcriptCertifies P L i R limits.scale (P.transcript T n)) := Or.inr hcert
    simp only [transcriptReservoirIndex, ite_eq_left hh, Option.isSome_none,
      Bool.false_eq_true] at hT
  let d := T.boundary[i]'(by simpa [length_boundary, hF.2] using hi)
  have hd : T.boundary[i]? = some d := List.getElem?_eq_some_iff.mpr ⟨_, rfl⟩
  obtain ⟨hr', hstop⟩ := repeatedTrialPolicy_terminal_round hbar hr hsteps hdepth
    (hF.2.symm ▸ hper) hd hs.1 (hm.trans (hp n le_rfl).le)
  exact ⟨hF.1, hF.2, n, hs.2, hp, hnvolume, Or.inr ⟨hr, le_rfl, by simpa using hr', hstop⟩⟩

end LemmaF
end PlanarMapsGrowthFragmentations
