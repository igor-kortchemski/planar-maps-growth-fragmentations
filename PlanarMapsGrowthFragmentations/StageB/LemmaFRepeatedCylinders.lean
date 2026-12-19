/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFTrialReplay
public import PlanarMapsGrowthFragmentations.StageB.LemmaFRepeatedPerimeter

/-!
# Transferring trial cylinders to the restarted policy
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open StatefulPeeling PeelingD2

/-- The restarted memory after processing a stage transition of one round. -/
def embedTrial (rounds base : ℕ) (s : TrialState) : RepeatedTrialState :=
  ⟨rounds, base, beginFilling s⟩

/-- A trial may begin at a pending restart, or at an already active round. -/
def RefinesTrial (limits : TrialLimits) (rounds base : ℕ)
    (t : TrialState) (s : RepeatedTrialState) : Prop :=
  s = embedTrial rounds base t ∨ s.resume limits = embedTrial rounds base t

/-- The repeated policy implements the choices and transitions of a running trial. -/
theorem refinesTrial_step {limits : TrialLimits} {rounds base : ℕ}
    (hr : 0 < rounds) (i total : ℕ)
    (t : TrialState) (s : RepeatedTrialState) (q : List ℕ) (pos : Position) (e : Event)
    (h : RefinesTrial limits rounds base t s)
    (hc : (twoPhasePolicy (limits.atDepth base) i).choose t q = some pos) :
    (repeatedTrialPolicy limits i total).choose s q = some pos ∧
      RefinesTrial limits rounds base
        ((twoPhasePolicy (limits.atDepth base) i).update t q pos e)
        ((repeatedTrialPolicy limits i total).update s q pos e) := by
  change t.choose (limits.atDepth base) = some pos at hc
  have ht : beginFilling t = .trying t := by
    cases hs : t.stage with
    | grow k | search k => simp [beginFilling, hs]
    | marked a => simp [TrialState.choose, hs] at hc
  have he : s.resume limits = embedTrial rounds base t := by
    rcases h with h | h
    · rw [h]
      simp [RepeatedTrialState.resume, embedTrial, ht, FillingTrialState.choose, hc]
    · exact h
  simp only [repeatedTrialPolicy, he, embedTrial, ht, hr.ne', ite_false,
    FillingTrialState.choose, hc, FillingTrialState.advance, twoPhasePolicy, RefinesTrial]
  exact ⟨trivial, Or.inl trivial⟩

/-- A search or mark endpoint is already installed in the repeated memory.
The only new memory a pending restart can create is a grow-stage memory. -/
theorem RefinesTrial.eq_of_not_grow {limits : TrialLimits} {rounds base : ℕ}
    {t : TrialState} {s : RepeatedTrialState} (h : RefinesTrial limits rounds base t s)
    (hg : t.stage ≠ .grow 0) : s = embedTrial rounds base t := by
  rcases h with h | h
  · exact h
  · rcases s.resume_spec limits with hh | ⟨j, _, _, _, hh⟩
    · rwa [hh] at h
    · rw [hh] at h
      have he := congrArg RepeatedTrialState.current h
      change FillingTrialState.trying ⟨_, .grow 0⟩ = beginFilling t at he
      cases ht : t.stage with
      | grow k =>
        simp only [beginFilling, ht, FillingTrialState.trying.injEq] at he
        exact False.elim (hg (congrArg TrialState.stage he).symm)
      | search k =>
        simp only [beginFilling, ht, FillingTrialState.trying.injEq] at he
        have hstage := congrArg TrialState.stage he
        rw [ht] at hstage
        contradiction
      | marked a => simp [beginFilling, ht] at he

/-- Transfer a lower bound for the independent controlled phase-one event to the
concrete two-phase policy above a finite reference history. -/
theorem boltzmann_repeated_growth_cylinders :
    ∃ c : ℝ, 0 < c ∧
      ∀ (limits : TrialLimits) (i total rounds base : ℕ) (T : Triangulation) [Finite T.Dart]
        {n N J : ℕ} {M : ℝ} {s : IntervalState},
        let P := repeatedTrialPolicy limits i total
        let B := limits.atDepth base
        0 < rounds → RefinesTrial limits rounds base ⟨s, .grow 0⟩ (P.run T n).2 →
        ((P.run T n).1.holes.map List.length)[s.hole]? = some s.labels.length →
        EncodesInterval s.labels [false] →
        0 < M → (limits.target : ℝ) + 5 * M + 1 < s.labels.length →
        (limits.barrier : ℝ) ≤ s.labels.length - M →
        N ≤ limits.growthSteps → s.depth + J ≤ B.growthDepth →
        (∀ j < n, (P.selected (P.run T j).1 (P.run T j).2).isSome) →
        boltzmann T.perimeter {U | P.SameHistory T U n} ≠ 0 →
        (boltzmann T.perimeter {U | P.SameHistory T U n}) * ENNReal.ofReal c *
          (idealTraceLaw N).toMeasure (phaseOneGood limits.target N J M s) ≤
          boltzmann T.perimeter (cycleCylinderUnion P T n s.labels.length
            (phaseOneLeaves B s N M)) := by
  obtain ⟨c, hc, htransfer⟩ := boltzmann_cycleCylinderUnion_lower (A := 2) (by norm_num)
  refine ⟨c, hc, ?_⟩
  intro limits i total rounds base T _ n N J M s P B hround hstate hper henc hM hlarge
    hbar hn hd hsteps hS
  have hp : 1 ≤ s.labels.length := by
    have hp' : (0 : ℝ) < s.labels.length := by
      linarith [show (0 : ℝ) ≤ limits.target by positivity]
    exact Nat.one_le_of_lt (by exact_mod_cast hp')
  let W := phaseOneLeaves B s N M
  have hw (u : List OrientedJump) (hu : u ∈ W) :
      u.length ≤ N ∧ FiniteCycleTrace s.labels.length u ∧
      1 ≤ endCyclePerimeter s.labels.length u ∧
      (endCyclePerimeter s.labels.length u : ℝ) ≤ 2 * s.labels.length ∧
      P.Plan (P.run T n).2 ((P.run T n).1.holes.map List.length)
        (cycleEvents s.labels.length u) (finiteCycleTraceWeight s.labels.length u) := by
    obtain ⟨hr, hlen, hend, _⟩ := hu
    have hcycle := hr.cycle_trace hp henc
    have hpos : 0 < endCyclePerimeter s.labels.length u := by
      have hh (p : ℕ) (u : List OrientedJump) (h : FiniteCycleTrace p u) :
          0 < endCyclePerimeter p u := by
        induction u generalizing p with
        | nil => exact h
        | cons a u ih => exact ih _ h.2.2
      exact hh _ _ hcycle
    exact ⟨hlen, hcycle, hpos, hend, (phaseOne_ready_plan henc hper hr).transport hstate
        (refinesTrial_step hround i total)⟩
  have hmono : phaseOneGood limits.target N J M s ⊆ {t | ∃ u ∈ W, u <+: t} :=
    fun _ ht => phaseOneGood_has_leaf (limits := B) hM henc hlarge hbar hn hd ht
  refine (show _ ≤ boltzmann T.perimeter {U | P.SameHistory T U n} * ENNReal.ofReal c *
      (idealTraceLaw N).toMeasure {t | ∃ u ∈ W, u <+: t} by
    gcongr).trans ?_
  exact htransfer P T W hp hsteps hS hw
    (fun _ hu _ hv hpre => PhaseOneReady.prefix_eq hu.1 hv.1 hpre)

/-- A finite search history with a large active arc has a uniform mass of
executable prefixes ending at the first marked side. -/
theorem boltzmann_repeated_search_cylinders :
    ∃ a ε : ℝ, 0 < a ∧ 0 < ε ∧
      ∀ (limits : TrialLimits) (i total rounds base : ℕ) (T : Triangulation) [Finite T.Dart]
        {n : ℕ} {s : IntervalState} {flags : List Bool},
        let P := repeatedTrialPolicy limits i total
        let B := limits.atDepth base
        let N := ⌈a * (limits.scale : ℝ) ^ 3⌉₊
        0 < rounds → RefinesTrial limits rounds base ⟨s, .search 0⟩ (P.run T n).2 →
        ((P.run T n).1.holes.map List.length)[s.hole]? = some s.labels.length →
        1 ≤ limits.scale → 8 * limits.scale ^ 2 ≤ s.labels.length →
        limits.barrier + limits.scale ^ 2 ≤ s.labels.length →
        EncodesInterval s.labels flags → false ∈ flags →
        8 * limits.scale ^ 2 ≤ s.labels.countP Label.active →
        4 * limits.scale ^ 2 * s.depth + s.labels.count .high + N ≤
          4 * limits.scale ^ 2 * B.searchDepth →
        N ≤ limits.searchSteps →
        (∀ j < n, (P.selected (P.run T j).1 (P.run T j).2).isSome) →
        boltzmann T.perimeter {U | P.SameHistory T U n} ≠ 0 →
        (boltzmann T.perimeter {U | P.SameHistory T U n}) * ENNReal.ofReal ε ≤
          boltzmann T.perimeter (cycleCylinderUnion P T n s.labels.length
            (phaseTwoLeaves B s N)) := by
  obtain ⟨a, δ, ha, hδ, hsuccess⟩ := idealTraceLaw_phaseTwo_from_finite
  obtain ⟨c, hc, htransfer⟩ := boltzmann_cycleCylinderUnion_lower (A := 2) (by norm_num)
  refine ⟨a, c * δ, ha, mul_pos hc hδ, ?_⟩
  intro limits i total rounds base T _ n s flags P B N hround hstate hper hs hp hb henc hlow
    hactive hd ht hsteps hS
  have hm := Nat.one_le_pow 2 _ hs
  have hpos : 1 ≤ s.labels.length := by omega
  let W := phaseTwoLeaves B s N
  have hw (u : List OrientedJump) (hu : u ∈ W) :
      u.length ≤ N ∧ FiniteCycleTrace s.labels.length u ∧
      1 ≤ endCyclePerimeter s.labels.length u ∧
      (endCyclePerimeter s.labels.length u : ℝ) ≤ 2 * s.labels.length ∧
      P.Plan (P.run T n).2 ((P.run T n).1.holes.map List.length)
        (cycleEvents s.labels.length u) (finiteCycleTraceWeight s.labels.length u) := by
    obtain ⟨hr, hlen, hend⟩ := hu
    have hc' := hr.cycle_trace
    have hpos' (p : ℕ) (v : List OrientedJump) (hv : FiniteCycleTrace p v) :
        0 < endCyclePerimeter p v := by
      induction v generalizing p with
      | nil => exact hv
      | cons a v ih => exact ih _ hv.2.2
    exact ⟨hlen, hc', hpos' _ _ hc', hend, (phaseTwo_ready_plan hper hr).transport hstate
        (refinesTrial_step hround i total)⟩
  have hμ := hsuccess hs hp (phaseTwoOrientation s limits.scale)
  have hμ' := hμ.trans (phaseTwo_prefix_event_le (limits := B) hs hp hb henc hlow hactive hd ht)
  rw [ENNReal.ofReal_mul hc.le, ← mul_assoc]
  refine (show _ ≤ boltzmann T.perimeter {U | P.SameHistory T U n} * ENNReal.ofReal c *
      (idealTraceLaw N).toMeasure {t | ∃ u ∈ W, u <+: t} by gcongr).trans ?_
  exact htransfer P T W hpos hsteps hS hw
    (fun _ hu _ hv hpre => PhaseTwoReady.prefix_eq hu.1 hv.1 hpre)


/-- Realizing a ready growth prefix in the restarted policy installs the search
memory, including the reset active labels and the absolute depth bound. -/
theorem repeated_growth_endpoint {limits : TrialLimits} {i total rounds base n : ℕ}
    (hround : 0 < rounds) {T : Triangulation} {s : IntervalState} {flags : List Bool}
    {u : List OrientedJump}
    (hR : RefinesTrial limits rounds base ⟨s, .grow 0⟩
      ((repeatedTrialPolicy limits i total).run T n).2)
    (hper : (((repeatedTrialPolicy limits i total).run T n).1.holes.map List.length)[s.hole]? =
      some s.labels.length)
    (henc : EncodesInterval s.labels flags)
    (hu : PhaseOneReady (limits.atDepth base) 0 s flags u) (hne : u ≠ [])
    (hobs : (repeatedTrialPolicy limits i total).observes T n (cycleEvents s.labels.length u)) :
    let P := repeatedTrialPolicy limits i total
    let j := n + (cycleEvents s.labels.length u).length
    ∃ (t : IntervalState) (f : List Bool),
      (P.run T j).2 = embedTrial rounds base ⟨t, .search 0⟩ ∧
      ((P.run T j).1.holes.map List.length)[t.hole]? = some t.labels.length ∧
      t.labels.length = endCyclePerimeter s.labels.length u ∧
      limits.target ≤ f.length ∧ EncodesInterval t.labels (List.replicate f.length false) ∧
      t.labels.count .high = 0 ∧ t.depth ≤ base + limits.growthDepth + 1 := by
  let P := repeatedTrialPolicy limits i total
  let Q := twoPhasePolicy (limits.atDepth base) i
  have hp : Q.Plan ⟨s, .grow 0⟩ ((P.run T n).1.holes.map List.length)
      (cycleEvents s.labels.length u) (finiteCycleTraceWeight s.labels.length u) :=
    phaseOne_ready_plan henc hper hu
  obtain ⟨t, f, ht, hq, hl, hf, he, hh, hd⟩ :=
    phaseOne_replay_end (i := i) hu hne henc hper
  have hs := hp.replay_transport hR (refinesTrial_step hround i total)
  have heq := (hp.transport hR (refinesTrial_step hround i total)).replay_realized rfl rfl hobs
  have hfirst := congrArg Prod.fst heq
  have hsecond := congrArg Prod.snd heq
  dsimp only at hsecond
  rw [← hfirst, ht] at hs
  refine ⟨t, f, hs.1.eq_of_not_grow (by simp), ?_, hl, hf, he, hh, hd⟩
  rw [show _ = _ from hsecond.trans hs.2.symm]
  exact hq

/-- Realizing a ready search prefix installs the marked side block. -/
theorem repeated_search_endpoint {limits : TrialLimits} {i total rounds base n : ℕ}
    (hround : 0 < rounds) {T : Triangulation} {s : IntervalState} {u : List OrientedJump}
    (hR : RefinesTrial limits rounds base ⟨s, .search 0⟩
      ((repeatedTrialPolicy limits i total).run T n).2)
    (hper : (((repeatedTrialPolicy limits i total).run T n).1.holes.map List.length)[s.hole]? =
      some s.labels.length)
    (hu : PhaseTwoReady (limits.atDepth base) 0 s u)
    (hobs : (repeatedTrialPolicy limits i total).observes T n (cycleEvents s.labels.length u)) :
    let P := repeatedTrialPolicy limits i total
    let j := n + (cycleEvents s.labels.length u).length
    ∃ t side, (P.run T j).2 = ⟨rounds, base, .filling (SideBlock.start side) t⟩ ∧
      ((P.run T j).1.holes.map List.length)[t.hole]? = some t.labels.length ∧
      t.labels.length = endCyclePerimeter s.labels.length u := by
  let P := repeatedTrialPolicy limits i total
  let Q := twoPhasePolicy (limits.atDepth base) i
  have hp : Q.Plan ⟨s, .search 0⟩ ((P.run T n).1.holes.map List.length)
      (cycleEvents s.labels.length u) (finiteCycleTraceWeight s.labels.length u) :=
    phaseTwo_ready_plan hper hu
  obtain ⟨t, side, ht, hq, hl⟩ := phaseTwo_replay_end (i := i) hu hper
  have hs := hp.replay_transport hR (refinesTrial_step hround i total)
  have heq := (hp.transport hR (refinesTrial_step hround i total)).replay_realized rfl rfl hobs
  have hfirst := congrArg Prod.fst heq
  have hsecond := congrArg Prod.snd heq
  dsimp only at hsecond
  rw [← hfirst, ht] at hs
  refine ⟨t, side, hs.1.eq_of_not_grow (by simp), ?_, hl⟩
  rw [show _ = _ from hsecond.trans hs.2.symm]
  exact hq

end LemmaF
end PlanarMapsGrowthFragmentations
