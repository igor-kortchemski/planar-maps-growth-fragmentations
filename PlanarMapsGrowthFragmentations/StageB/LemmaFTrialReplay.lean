/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFTrialEndpoints
public import PlanarMapsGrowthFragmentations.StageB.StatefulPeelingPlanTransport

/-!
# Terminal memories on the realized growth and search cylinders
-/

@[expose] public section

open scoped Classical List

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open StatefulPeeling PeelingD2

private theorem resetLayer_count_high (s : IntervalState) :
    s.resetLayer.labels.count .high = 0 := by
  apply List.count_eq_zero.mpr
  intro h
  change Label.high ∈ s.labels.map (fun a => if a.active then .low else .inactive) at h
  obtain ⟨a, _, he⟩ := List.mem_map.mp h
  cases a <;> contradiction

/-- A realized nonempty growth prefix enters search at the next layer with
a large active arc, no high labels, and the certified finite endpoint perimeter. -/
theorem phaseOne_replay_end {limits : TrialLimits} {i k : ℕ} {q : List ℕ}
    {s : IntervalState} {flags : List Bool} {trace : List OrientedJump}
    (h : PhaseOneReady limits k s flags trace) (hne : trace ≠ [])
    (henc : EncodesInterval s.labels flags)
    (hper : q[s.hole]? = some s.labels.length) :
    let P := twoPhasePolicy limits i
    let out := P.replayConfig ⟨s, .grow k⟩ q (cycleEvents s.labels.length trace)
    ∃ (t : IntervalState) (f : List Bool), out.1 = ⟨t, .search 0⟩ ∧
      out.2[t.hole]? = some t.labels.length ∧
      t.labels.length = endCyclePerimeter s.labels.length trace ∧
      limits.target ≤ f.length ∧ EncodesInterval t.labels (List.replicate f.length false) ∧
      t.labels.count .high = 0 ∧ t.depth ≤ limits.growthDepth + 1 := by
  let P := twoPhasePolicy limits i
  induction trace generalizing q k s flags with
  | nil => exact False.elim (hne rfl)
  | cons e u ih =>
    obtain ⟨_, hlow, hbar, hn, hd, he, ht⟩ := h
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (henc.outgoingLow_isSome hlow)
    have hidx := (List.findIdx?_eq_some_iff_getElem.mp hj).choose
    let p := s.labels.length
    let pos := (s.hole, j)
    let E := finiteIntervalEvent p e
    let t := s.advance pos E
    let f := idealStep flags (phaseOneOffset s flags) e
    have hstep := phaseOne_actual_step henc hj e he
    have henc' : EncodesInterval t.labels f := hstep.1
    have ht' : PhaseOneReady limits (k + 1) t f u := by
      simpa only [phaseOneAdvance, hj, Option.getD_some] using ht
    let q' := Policy.replaceAt q s.hole p E
    have hq := finiteCycle_config hper hidx (he.imp_right And.right)
    change t.labels.length = nextCyclePerimeter p e ∧
      q'[t.hole]? = some t.labels.length at hq
    have hchoose : P.choose ⟨s, .grow k⟩ q = some pos :=
      phaseOne_choose_eq hj hbar hn hd
    change ∃ (v : IntervalState) (f' : List Bool),
      let out := P.replayConfig ⟨s, .grow k⟩ q (E :: cycleEvents (nextCyclePerimeter p e) u)
      out.1 = ⟨v, .search 0⟩ ∧ out.2[v.hole]? = some v.labels.length ∧
      v.labels.length = endCyclePerimeter (nextCyclePerimeter p e) u ∧
      limits.target ≤ f'.length ∧ EncodesInterval v.labels (List.replicate f'.length false) ∧
      v.labels.count .high = 0 ∧ v.depth ≤ limits.growthDepth + 1
    simp only [Policy.replayConfig, hchoose, pos, hper, Option.getD_some]
    change ∃ (v : IntervalState) (f' : List Bool),
      let out := P.replayConfig (if limits.target ≤ t.labels.countP Label.active
        then ⟨t.resetLayer, .search 0⟩ else ⟨t, .grow (k + 1)⟩) q'
        (cycleEvents (nextCyclePerimeter p e) u)
      out.1 = ⟨v, .search 0⟩ ∧ out.2[v.hole]? = some v.labels.length ∧
      v.labels.length = endCyclePerimeter (nextCyclePerimeter p e) u ∧
      limits.target ≤ f'.length ∧ EncodesInterval v.labels (List.replicate f'.length false) ∧
      v.labels.count .high = 0 ∧ v.depth ≤ limits.growthDepth + 1
    rw [← hq.1]
    cases u with
    | nil =>
      have hhit : limits.target ≤ t.labels.countP Label.active := by
        rw [henc'.active_count]
        exact ht'
      rw [ite_eq_left hhit]
      have hdepth : t.depth ≤ limits.growthDepth := by
        have hδ := hstep.2.1
        change t.depth = _ at hδ
        unfold layerIncrement at hδ
        split at hδ <;> omega
      refine ⟨t.resetLayer, f, rfl, ?_,
        by simp [IntervalState.resetLayer, endCyclePerimeter], ht', henc'.resetLayer,
        resetLayer_count_high t, Nat.succ_le_succ hdepth⟩
      simpa [IntervalState.resetLayer, cycleEvents, Policy.replayConfig] using hq.2
    | cons a u =>
      have hmiss : ¬limits.target ≤ t.labels.countP Label.active := by
        rw [henc'.active_count]
        exact Nat.not_le_of_lt ht'.1
      rw [ite_eq_right hmiss]
      exact ih ht' (by simp) henc' hq.2

/-- A realized search prefix ends in the actual marked stage, with the
continuing perimeter calculated by the ordered finite-cycle path. -/
theorem phaseTwo_replay_end {limits : TrialLimits} {i k : ℕ} {q : List ℕ}
    {s : IntervalState} {trace : List OrientedJump}
    (h : PhaseTwoReady limits k s trace)
    (hper : q[s.hole]? = some s.labels.length) :
    let P := twoPhasePolicy limits i
    let out := P.replayConfig ⟨s, .search k⟩ q (cycleEvents s.labels.length trace)
    ∃ t side, out.1 = ⟨t, .marked side⟩ ∧
      out.2[t.hole]? = some t.labels.length ∧
      t.labels.length = endCyclePerimeter s.labels.length trace := by
  let P := twoPhasePolicy limits i
  induction trace generalizing q k s with
  | nil => exact False.elim h
  | cons e u ih =>
    obtain ⟨hl, hbar, hn, hd, he, ht⟩ := h
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hl
    have hidx := (List.findIdx?_eq_some_iff_getElem.mp hj).choose
    let p := s.labels.length
    let pos := (s.hole, j)
    let E := finiteIntervalEvent p e
    let t := s.advance pos E
    let q' := Policy.replaceAt q s.hole p E
    have hq := finiteCycle_config hper hidx he
    change t.labels.length = nextCyclePerimeter p e ∧
      q'[t.hole]? = some t.labels.length at hq
    have hchoose : P.choose ⟨s, .search k⟩ q = some pos := by
      change TrialState.choose limits ⟨s, .search k⟩ = some pos
      simp [TrialState.choose, hj, hbar, hn, hd, pos]
    change (if (activeSideIndex s (s.hole, (outgoingLowEdge s.labels).getD 0)
      limits.scale E).isSome then u = [] else PhaseTwoReady limits (k + 1)
        (phaseOneAdvance s e) u) at ht
    rw [hj, Option.getD_some] at ht
    change (if (activeSideIndex s pos limits.scale E).isSome then _ else _) at ht
    change ∃ v side,
      let out := P.replayConfig ⟨s, .search k⟩ q (E :: cycleEvents (nextCyclePerimeter p e) u)
      out.1 = ⟨v, .marked side⟩ ∧ out.2[v.hole]? = some v.labels.length ∧
      v.labels.length = endCyclePerimeter (nextCyclePerimeter p e) u
    simp only [Policy.replayConfig, hchoose, pos, hper, Option.getD_some]
    change ∃ v side,
      let out := P.replayConfig (match activeSideIndex s pos limits.scale E with
        | some side => ⟨t, .marked side⟩ | none => ⟨t, .search (k + 1)⟩) q'
        (cycleEvents (nextCyclePerimeter p e) u)
      out.1 = ⟨v, .marked side⟩ ∧ out.2[v.hole]? = some v.labels.length ∧
      v.labels.length = endCyclePerimeter (nextCyclePerimeter p e) u
    rw [← hq.1]
    cases hmark : activeSideIndex s pos limits.scale E with
    | none =>
      have hnxt : PhaseTwoReady limits (k + 1) t u := by
        simpa [hmark, phaseOneAdvance, hj, t, pos, E, p] using ht
      exact ih hnxt hq.2
    | some side =>
      have hnil : u = [] := by simpa [hmark] using ht
      subst u
      exact ⟨t, side, rfl, hq.2, rfl⟩

end LemmaF
end PlanarMapsGrowthFragmentations
