/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFPhaseTwoTransfer

/-!
# Terminal memories on the realized growth and search cylinders
-/

@[expose] public section

open scoped Classical List

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open StatefulPeeling PeelingD2

private def resetLabel (a : Label) : Label := if a.active then .low else .inactive

/-- Resetting the layer retains the active arc, with every active label low. -/
theorem EncodesInterval.resetLayer {s : IntervalState} {flags : List Bool}
    (h : EncodesInterval s.labels flags) :
    EncodesInterval s.resetLayer.labels (List.replicate flags.length false) := by
  obtain ⟨g, hg⟩ := h
  have hm := hg.map resetLabel
  rw [List.map_append, List.map_replicate, List.map_map] at hm
  have hfn : resetLabel ∘ activeLabel = fun _ => .low := by
    funext b
    cases b <;> rfl
  rw [hfn, List.map_const'] at hm
  refine ⟨g, ?_⟩
  change List.map resetLabel s.labels ~r _
  simpa [activeLabel, show resetLabel .inactive = .inactive from rfl] using hm

private theorem resetLayer_count_high (s : IntervalState) :
    s.resetLayer.labels.count .high = 0 := by
  apply List.count_eq_zero.mpr
  intro h
  change .high ∈ s.labels.map resetLabel at h
  obtain ⟨a, _, he⟩ := List.mem_map.mp h
  cases a <;> contradiction

/-- A realized nonempty growth prefix enters search at the next layer with
a large active arc, no high labels, and the certified finite endpoint perimeter. -/
theorem phaseOne_ready_end {limits : TrialLimits} {i n k : ℕ} {T : Triangulation}
    {s : IntervalState} {flags : List Bool} {trace : List OrientedJump}
    (h : PhaseOneReady limits k s flags trace) (hne : trace ≠ [])
    (henc : EncodesInterval s.labels flags)
    (hstart : ((twoPhasePolicy limits i).run T n).2 = ⟨s, .grow k⟩)
    (hper : (((twoPhasePolicy limits i).run T n).1.holes.map List.length)[s.hole]? =
      some s.labels.length)
    (hobs : (twoPhasePolicy limits i).observes T n (cycleEvents s.labels.length trace)) :
    let P := twoPhasePolicy limits i
    let j := n + trace.length
    ∃ (t : IntervalState) (f : List Bool), (P.run T j).2 = ⟨t, .search 0⟩ ∧
      ((P.run T j).1.holes.map List.length)[t.hole]? = some t.labels.length ∧
      t.labels.length = endCyclePerimeter s.labels.length trace ∧
      limits.target ≤ f.length ∧ EncodesInterval t.labels (List.replicate f.length false) ∧
      t.labels.count .high = 0 ∧ t.depth ≤ limits.growthDepth + 1 := by
  let P := twoPhasePolicy limits i
  induction trace generalizing n k s flags with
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
    have hq := finiteCycle_config hper hidx (he.imp_right And.right)
    change t.labels.length = nextCyclePerimeter p e ∧
      (Policy.replaceAt ((P.run T n).1.holes.map List.length) s.hole p E)[t.hole]? =
        some t.labels.length at hq
    have hchoose : P.choose (P.run T n).2 ((P.run T n).1.holes.map List.length) = some pos := by
      rw [hstart]
      exact phaseOne_choose_eq hj hbar hn hd
    have hobs₀ : P.observedEvent T n = some E := hobs.1
    have hobs₁ : P.observes T (n + 1) (cycleEvents t.labels.length u) := by
      rw [hq.1]
      exact hobs.2
    have hc := P.run_config_succ hchoose hper hidx hobs₀
    rw [hstart] at hc
    have hper' : ((P.run T (n + 1)).1.holes.map List.length)[t.hole]? =
        some t.labels.length := by rw [hc.2]; exact hq.2
    have hstate := hc.1
    change (P.run T (n + 1)).2 = (if limits.target ≤ t.labels.countP Label.active
      then ⟨t.resetLayer, .search 0⟩ else ⟨t, .grow (k + 1)⟩) at hstate
    change ∃ (v : IntervalState) (f' : List Bool),
      (P.run T (n + (e :: u).length)).2 = ⟨v, .search 0⟩ ∧ _
    rw [List.length_cons, show n + (u.length + 1) = n + 1 + u.length by omega]
    change ∃ (v : IntervalState) (f' : List Bool), (P.run T (n + 1 + u.length)).2 = ⟨v, .search 0⟩ ∧
      ((P.run T (n + 1 + u.length)).1.holes.map List.length)[v.hole]? =
        some v.labels.length ∧
      v.labels.length = endCyclePerimeter (nextCyclePerimeter p e) u ∧
      limits.target ≤ f'.length ∧
      EncodesInterval v.labels (List.replicate f'.length false) ∧
      v.labels.count .high = 0 ∧ v.depth ≤ limits.growthDepth + 1
    rw [← hq.1]
    cases u with
    | nil =>
      have hhit : limits.target ≤ t.labels.countP Label.active := by
        rw [henc'.active_count]
        exact ht'
      rw [ite_eq_left hhit] at hstate
      have hdepth : t.depth ≤ limits.growthDepth := by
        have hδ := hstep.2.1
        change t.depth = _ at hδ
        unfold layerIncrement at hδ
        split at hδ <;> omega
      exact ⟨t.resetLayer, f, hstate, by simpa [IntervalState.resetLayer] using hper',
        by simp [IntervalState.resetLayer, endCyclePerimeter], ht', henc'.resetLayer,
        resetLayer_count_high t, Nat.succ_le_succ hdepth⟩
    | cons a u =>
      have hmiss : ¬limits.target ≤ t.labels.countP Label.active := by
        rw [henc'.active_count]
        exact Nat.not_le_of_lt ht'.1
      rw [ite_eq_right hmiss] at hstate
      exact ih ht' (by simp) henc' hstate hper' hobs₁

/-- A realized search prefix ends in the actual marked stage, with the
continuing perimeter calculated by the ordered finite-cycle path. -/
theorem phaseTwo_ready_end {limits : TrialLimits} {i n k : ℕ} {T : Triangulation}
    {s : IntervalState} {trace : List OrientedJump}
    (h : PhaseTwoReady limits k s trace)
    (hstart : ((twoPhasePolicy limits i).run T n).2 = ⟨s, .search k⟩)
    (hper : (((twoPhasePolicy limits i).run T n).1.holes.map List.length)[s.hole]? =
      some s.labels.length)
    (hobs : (twoPhasePolicy limits i).observes T n (cycleEvents s.labels.length trace)) :
    let P := twoPhasePolicy limits i
    let j := n + trace.length
    ∃ t side, (P.run T j).2 = ⟨t, .marked side⟩ ∧
      ((P.run T j).1.holes.map List.length)[t.hole]? = some t.labels.length ∧
      t.labels.length = endCyclePerimeter s.labels.length trace := by
  let P := twoPhasePolicy limits i
  induction trace generalizing n k s with
  | nil => exact False.elim h
  | cons e u ih =>
    obtain ⟨hl, hbar, hn, hd, he, ht⟩ := h
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hl
    have hidx := (List.findIdx?_eq_some_iff_getElem.mp hj).choose
    let p := s.labels.length
    let pos := (s.hole, j)
    let E := finiteIntervalEvent p e
    let t := s.advance pos E
    have hq := finiteCycle_config hper hidx he
    change t.labels.length = nextCyclePerimeter p e ∧
      (Policy.replaceAt ((P.run T n).1.holes.map List.length) s.hole p E)[t.hole]? =
        some t.labels.length at hq
    have hchoose : P.choose (P.run T n).2 ((P.run T n).1.holes.map List.length) = some pos := by
      rw [hstart]
      change TrialState.choose limits ⟨s, .search k⟩ = some pos
      simp [TrialState.choose, hj, hbar, hn, hd, pos]
    have hobs₀ : P.observedEvent T n = some E := hobs.1
    have hobs₁ : P.observes T (n + 1) (cycleEvents t.labels.length u) := by
      rw [hq.1]
      exact hobs.2
    have hc := P.run_config_succ hchoose hper hidx hobs₀
    rw [hstart] at hc
    have hper' : ((P.run T (n + 1)).1.holes.map List.length)[t.hole]? =
        some t.labels.length := by rw [hc.2]; exact hq.2
    have hm := hc.1
    change (P.run T (n + 1)).2 = (match activeSideIndex s pos limits.scale E with
      | some side => ⟨t, .marked side⟩ | none => ⟨t, .search (k + 1)⟩) at hm
    change (if (activeSideIndex s (s.hole, (outgoingLowEdge s.labels).getD 0)
      limits.scale E).isSome then u = [] else PhaseTwoReady limits (k + 1)
        (phaseOneAdvance s e) u) at ht
    rw [hj, Option.getD_some] at ht
    change (if (activeSideIndex s pos limits.scale E).isSome then _ else _) at ht
    change ∃ v side, (P.run T (n + (e :: u).length)).2 = ⟨v, .marked side⟩ ∧ _
    rw [List.length_cons, show n + (u.length + 1) = n + 1 + u.length by omega]
    change ∃ v side, (P.run T (n + 1 + u.length)).2 = ⟨v, .marked side⟩ ∧
      ((P.run T (n + 1 + u.length)).1.holes.map List.length)[v.hole]? =
        some v.labels.length ∧ v.labels.length = endCyclePerimeter (nextCyclePerimeter p e) u
    rw [← hq.1]
    cases hmark : activeSideIndex s pos limits.scale E with
    | none =>
      rw [hmark] at hm
      have hnxt : PhaseTwoReady limits (k + 1) t u := by
        simpa [hmark, phaseOneAdvance, hj, t, pos, E, p] using ht
      exact ih hnxt hm hper' hobs₁
    | some side =>
      rw [hmark] at hm
      have hnil : u = [] := by simpa [hmark] using ht
      subst u
      exact ⟨t, side, hm, hper', rfl⟩

end LemmaF
end PlanarMapsGrowthFragmentations
