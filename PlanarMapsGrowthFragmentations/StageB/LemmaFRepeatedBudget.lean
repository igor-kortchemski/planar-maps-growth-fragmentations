/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFBarrierComparison
public import PlanarMapsGrowthFragmentations.StageB.LemmaFRepeatedFilling

/-!
# Accounting for continuing peels and depth across restarts
-/

@[expose] public section

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open MeasureTheory Set
open scoped Classical ENNReal

open StatefulPeeling PeelingD2 Proposition3Finite

/-- Per-round depth allowance, including the reset between phases. -/
def TrialLimits.depthBudget (limits : TrialLimits) : ℕ :=
  max (limits.growthDepth + 1) limits.searchDepth

/-- Per-round allowance for continuing peels. -/
def TrialLimits.peelBudget (limits : TrialLimits) : ℕ :=
  limits.growthSteps + limits.searchSteps

/-- Remaining continuing peels of the current round. -/
def FillingTrialState.peelsLeft (limits : TrialLimits) : FillingTrialState → ℕ
  | .trying t => match t.stage with
    | .grow k => limits.growthSteps - k + limits.searchSteps
    | .search k => limits.searchSteps - k
    | .marked _ => 0
  | .filling _ _ => 0

/-- Remaining continuing peels across the repeated exploration. -/
def RepeatedTrialState.peelsLeft (limits : TrialLimits) (s : RepeatedTrialState) : ℕ :=
    (s.rounds - 1) * limits.peelBudget + s.current.peelsLeft limits

private theorem current_can_peel {limits : TrialLimits} {t : TrialState} {pos : Position}
    (h : t.choose limits = some pos) :
    (∃ k, t.stage = .grow k ∧ k < limits.growthSteps ∧ t.contour.depth < limits.growthDepth) ∨
      (∃ k, t.stage = .search k ∧ k < limits.searchSteps ∧
        t.contour.depth < limits.searchDepth) := by
  cases hs : t.stage with
  | grow k =>
    left
    refine ⟨k, rfl, ?_⟩
    simp only [TrialState.choose, hs] at h
    split at h
    · rename_i hh
      exact hh.2
    · contradiction
  | search k =>
    right
    refine ⟨k, rfl, ?_⟩
    simp only [TrialState.choose, hs] at h
    split at h
    · rename_i hh
      exact hh.2
    · contradiction
  | marked a => simp [TrialState.choose, hs] at h

private theorem advance_depth_le (s : IntervalState) (p : Position) (e : Event) :
    (s.advance p e).depth ≤ s.depth + 1 := by
  have hf (t : IntervalState) : (finishLayer t).depth ≤ t.depth + 1 := by
    unfold finishLayer
    split <;> simp
  unfold IntervalState.advance
  cases s.labels.rotate p.2 <;> cases e <;> dsimp only
  all_goals first | omega | exact hf _ | (split <;> exact hf _)

private def peelCharge : FillingTrialState → ℕ
  | .trying _ => 1
  | .filling _ _ => 0

private theorem round_budget_update {limits : TrialLimits} {s : FillingTrialState}
    {pos : Position} {e : Event} (hc : s.choose limits = some pos) :
    (s.advance limits pos e).peelsLeft limits + peelCharge s ≤ s.peelsLeft limits := by
  cases s with
  | filling b t => exact le_rfl
  | trying t =>
    change (beginFilling (t.update limits pos e)).peelsLeft limits + 1 ≤ _
    rcases current_can_peel hc with ⟨k, hk, hs, _⟩ | ⟨k, hk, hs, _⟩
    · have hstage : (FillingTrialState.trying t).peelsLeft limits =
          limits.growthSteps - k + limits.searchSteps := by
        simp only [FillingTrialState.peelsLeft, hk]
      rw [hstage, TrialState.update, hk]
      dsimp only
      by_cases hhit : limits.target ≤ (t.contour.advance pos e).labels.countP Label.active
      · rw [ite_eq_left hhit]
        change limits.searchSteps - 0 + 1 ≤ _
        omega
      · rw [ite_eq_right hhit]
        change limits.growthSteps - (k + 1) + limits.searchSteps + 1 ≤ _
        omega
    · have hstage : (FillingTrialState.trying t).peelsLeft limits =
          limits.searchSteps - k := by simp only [FillingTrialState.peelsLeft, hk]
      rw [hstage, TrialState.update, hk]
      dsimp only
      cases hm : activeSideIndex t.contour pos limits.scale e with
      | some side => change 0 + 1 ≤ _; omega
      | none => change limits.searchSteps - (k + 1) + 1 ≤ _; omega


private theorem resume_rounds {limits : TrialLimits} {s : RepeatedTrialState} :
    (s.resume limits).rounds ≤ s.rounds ∧ s.rounds ≤ (s.resume limits).rounds + 1 := by
  rcases s.resume_spec limits with hh | ⟨_, _, hr, _, hh⟩
  · rw [hh]
    omega
  · rw [hh]
    dsimp only
    omega

private theorem resume_budget {limits : TrialLimits} {s : RepeatedTrialState} :
    (s.resume limits).peelsLeft limits ≤ s.peelsLeft limits := by
  rcases s.resume_spec limits with hh | ⟨_, _, hr, _, hh⟩
  · rw [hh]
  · rw [hh]
    simp only [RepeatedTrialState.peelsLeft, FillingTrialState.peelsLeft, Nat.sub_zero]
    have h : s.rounds - 1 = (s.rounds - 1 - 1) + 1 := by omega
    conv_rhs => rw [h, Nat.add_mul, one_mul]
    unfold TrialLimits.peelBudget
    omega

/-- The selected peel charges one unit against the budget exactly when the
resumed state is in a continuing-chain stage. -/
theorem repeatedTrialPolicy_step_budget (limits : TrialLimits) (i rounds : ℕ)
    (T : Triangulation) (n : ℕ) :
    let P := repeatedTrialPolicy limits i rounds
    let X := P.run T n
    let Y := P.run T (n + 1)
    Y.2.peelsLeft limits + (if (P.selected X.1 X.2).isSome ∧ X.2.charged limits then 1 else 0) ≤
      X.2.peelsLeft limits ∧ Y.2.rounds ≤ X.2.rounds ∧ X.2.rounds ≤ Y.2.rounds + 1 := by
  let P := repeatedTrialPolicy limits i rounds
  let X := P.run T n
  let S := X.2.resume limits
  let Q := X.1.holes.map List.length
  have hx : P.run T (n + 1) =
      match P.choose X.2 Q with
      | none => X
      | some p => match atPosition X.1 p with
        | none => X
        | some (c, d) => (X.1.peel d, P.update X.2 Q p (event d (WithHoles.after d c))) := rfl
  change (P.run T (n + 1)).2.peelsLeft limits +
      (if (P.selected X.1 X.2).isSome ∧ X.2.charged limits then 1 else 0) ≤
        X.2.peelsLeft limits ∧ (P.run T (n + 1)).2.rounds ≤ X.2.rounds ∧
        X.2.rounds ≤ (P.run T (n + 1)).2.rounds + 1
  rw [hx]
  cases hc : P.choose X.2 Q with
  | none =>
    have hn : P.selected X.1 X.2 = none := by simp [Policy.selected, Q, hc]
    simp [hn]
  | some pos =>
    dsimp only
    cases hpos : atPosition X.1 pos with
    | none =>
      have hn : P.selected X.1 X.2 = none := by simp [Policy.selected, Q, hc, hpos]
      simp [hn]
    | some cd =>
      obtain ⟨c, d⟩ := cd
      have hsel : P.selected X.1 X.2 = some (c, d) := by
        simp [Policy.selected, Q, hc, hpos]
      have hchoose : S.current.choose (limits.atDepth S.base) = some pos := by
        change (if S.rounds = 0 then none else _) = _ at hc
        split at hc
        · contradiction
        · exact hc
      let e := event d (WithHoles.after d c)
      have hs := round_budget_update (e := e) hchoose
      have hat (v : FillingTrialState) : v.peelsLeft (limits.atDepth S.base) =
          v.peelsLeft limits := by
        cases v with
        | trying t => cases t.stage <;> rfl
        | filling => rfl
      rw [hat, hat] at hs
      dsimp only
      rw [repeatedTrialPolicy_update, hsel]
      refine ⟨?_, resume_rounds⟩
      have hh := Nat.add_le_add_left hs ((S.rounds - 1) * limits.peelBudget)
      refine (show _ ≤ S.peelsLeft limits from ?_).trans resume_budget
      have hcharge : (if (some (c, d)).isSome ∧ X.2.charged limits then 1 else 0) =
          peelCharge S.current := by
        cases hstage : S.current with
        | trying t => simp [RepeatedTrialState.charged, peelCharge,
            show (X.2.resume limits).current = .trying t from hstage]
        | filling b t => simp [RepeatedTrialState.charged, peelCharge,
            show (X.2.resume limits).current = .filling b t from hstage]
      change (S.rounds - 1) * limits.peelBudget +
        (S.current.advance (limits.atDepth S.base) pos e).peelsLeft limits +
        (if (some (c, d)).isSome ∧ X.2.charged limits then 1 else 0) ≤ _
      rw [hcharge, Nat.add_assoc]
      exact hh

/-- Every finite run uses at most the initial budget of continuing peels. -/
theorem repeatedTrialPolicy_bounded_hit (limits : TrialLimits) (i rounds m : ℕ)
    (T : Triangulation) {n k : ℕ}
    (hj : let P := repeatedTrialPolicy limits i rounds
      (P.run T (n + k)).2.current.continuing.labels.length ≤ m)
    (hsteps : ∀ j < k, let P := repeatedTrialPolicy limits i rounds
      (P.selected (P.run T (n + j)).1 (P.run T (n + j)).2).isSome) :
    let P := repeatedTrialPolicy limits i rounds
    BoundedTrialHit limits i rounds m T k n ((P.run T n).2.peelsLeft limits) := by
  let P := repeatedTrialPolicy limits i rounds
  have mono {k n A B : ℕ} (h : A ≤ B)
      (hh : BoundedTrialHit limits i rounds m T k n A) :
      BoundedTrialHit limits i rounds m T k n B := by
    induction k generalizing n A B with
    | zero => exact hh
    | succ k ih =>
      rcases hh with hh | ⟨hsel, hnext⟩
      · exact Or.inl hh
      · refine Or.inr ⟨hsel, ?_⟩
        by_cases hc : ((repeatedTrialPolicy limits i rounds).run T n).2.charged limits = true
        · rw [ite_eq_left hc] at hnext ⊢
          exact ⟨hnext.1.trans_le h, ih (by omega) hnext.2⟩
        · rw [ite_eq_right hc] at hnext ⊢
          exact ih h hnext
  induction k generalizing n with
  | zero => exact hj
  | succ k ih =>
    have hh := repeatedTrialPolicy_step_budget limits i rounds T n
    have hsel := hsteps 0 (Nat.zero_lt_succ _)
    change (P.selected (P.run T n).1 (P.run T n).2).isSome at hsel
    have hj' : (P.run T (n + 1 + k)).2.current.continuing.labels.length ≤ m := by
      rw [show n + 1 + k = n + (k + 1) by omega]
      exact hj
    have hs' (j : ℕ) (hj : j < k) :
        (P.selected (P.run T (n + 1 + j)).1 (P.run T (n + 1 + j)).2).isSome := by
      rw [show n + 1 + j = n + (j + 1) by omega]
      exact hsteps (j + 1) (by omega)
    have hnext := ih (n := n + 1) hj' hs'
    refine Or.inr ⟨hsel, ?_⟩
    change (if (P.run T n).2.charged limits then _ else _)
    have hh := hh.1
    change (P.run T (n + 1)).2.peelsLeft limits +
      (if (P.selected (P.run T n).1 (P.run T n).2).isSome ∧
        (P.run T n).2.charged limits then 1 else 0) ≤ (P.run T n).2.peelsLeft limits at hh
    by_cases hc : (P.run T n).2.charged limits = true
    · rw [ite_eq_left hc]
      have hpos : (P.selected (P.run T n).1 (P.run T n).2).isSome ∧
          (P.run T n).2.charged limits = true := ⟨hsel, hc⟩
      have hbudget : (P.run T (n + 1)).2.peelsLeft limits + 1 ≤
          (P.run T n).2.peelsLeft limits := by
        rw [ite_eq_left hpos] at hh
        exact hh
      exact ⟨Nat.zero_lt_of_lt (lt_of_lt_of_le (Nat.lt_succ_self _) hbudget),
        mono (Nat.le_sub_of_add_le hbudget) hnext⟩
    · rw [ite_eq_right hc]
      have hnot : ¬ ((P.selected (P.run T n).1 (P.run T n).2).isSome ∧
          (P.run T n).2.charged limits = true) := fun h => hc h.2
      rw [ite_eq_right hnot, Nat.add_zero] at hh
      exact mono hh hnext

/-- The event that a finite performed prefix crosses the comparison barrier. -/
def repeatedTrialBarrier (limits : TrialLimits) (L i rounds m : ℕ) : Set Triangulation :=
  {T | Finite T.Dart ∧ T.perimeter = L ∧ ∃ n,
    let P := repeatedTrialPolicy limits i rounds
    (∀ j < n, (P.selected (P.run T j).1 (P.run T j).2).isSome) ∧
    (P.run T n).2.current.continuing.labels.length ≤ m}

/-- Side-filling peels do not affect the largest-chain bound on the barrier event. -/
theorem boltzmann_repeatedTrialBarrier (limits : TrialLimits) (L i rounds m : ℕ)
    (hbar : 3 ≤ limits.barrier) (hm : 2 ≤ m)
    (hL : limits.barrier ≤ L) (hr : 0 < rounds) :
    boltzmann L (repeatedTrialBarrier limits L i rounds m) ≤
      ENNReal.ofReal (largestBarrierHit m (rounds * limits.peelBudget) L) := by
  let P := repeatedTrialPolicy limits i rounds
  let _ := boltzmannProbability L (by omega)
  obtain ⟨T, _, hF, hper⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (s := Set.univ) (by simp)
    (ae_mono Measure.restrict_le_self (BoltzmannProbability.ae_finite_perimeter L))
  let := hF
  let W (k : ℕ) := {U : Triangulation | Finite U.Dart ∧ U.perimeter = L ∧
    ∃ n ≤ k, (∀ j < n, (P.selected (P.run U j).1 (P.run U j).2).isSome) ∧
      (P.run U n).2.current.continuing.labels.length ≤ m}
  have hw : Monotone W :=
    fun a b hab U ⟨hU, hp, n, hn, hsteps, hh⟩ => ⟨hU, hp, n, hn.trans hab, hsteps, hh⟩
  have heq : repeatedTrialBarrier limits L i rounds m = ⋃ k, W k := by
    ext U
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨hU, hp, n, h⟩ => ⟨n, hU, hp, n, le_rfl, h⟩,
      fun ⟨_, hU, hp, n, _, h⟩ => ⟨hU, hp, n, h⟩⟩
  rw [heq, hw.measure_iUnion]
  apply iSup_le
  intro k
  let N := rounds * limits.peelBudget
  have hcount (U : Triangulation) :
      (P.run U 0).2.peelsLeft limits = N := by
    change (rounds - 1) * limits.peelBudget + limits.peelBudget = _
    rw [← Nat.succ_mul, show (rounds - 1).succ = rounds by omega]
  have hmono (U : Triangulation) {a b : ℕ} (hab : a ≤ b) :
      BoundedTrialHit limits i rounds m U a 0 N → BoundedTrialHit limits i rounds m U b 0 N := by
    have step {k n N : ℕ} (hh : BoundedTrialHit limits i rounds m U k n N) :
        BoundedTrialHit limits i rounds m U (k + 1) n N := by
      induction k generalizing n N with
      | zero => exact Or.inl hh
      | succ k ih =>
        rcases hh with hh | ⟨hsel, hnext⟩
        · exact Or.inl hh
        · refine Or.inr ⟨hsel, ?_⟩
          by_cases hch : (P.run U n).2.charged limits = true
          · rw [ite_eq_left hch] at hnext ⊢
            exact ⟨hnext.1, ih hnext.2⟩
          · rw [ite_eq_right hch] at hnext ⊢
            exact ih hnext
    induction b, hab using Nat.le_induction with
    | base => exact id
    | succ b hb ih => exact fun hh => step (ih hh)
  have hsub : W k ⊆ {U | P.SameHistory T U 0 ∧ BoundedTrialHit limits i rounds m U k 0 N} := by
    rintro U ⟨hU, hp, n, hn, hsteps, hh⟩
    refine ⟨fun j hj => ?_, hmono U hn ?_⟩
    · have hzero : j = 0 := by omega
      subst j
      exact (start_same_iff T U).mpr (hp.trans hper.symm).symm
    · have hhit := repeatedTrialPolicy_bounded_hit limits i rounds m U
        (n := 0) (k := n) (by simpa only [Nat.zero_add] using hh)
        (fun j hj => by simpa only [Nat.zero_add] using hsteps j hj)
      change BoundedTrialHit limits i rounds m U n 0 ((P.run U 0).2.peelsLeft limits) at hhit
      rwa [hcount U] at hhit
  have hbound := boltzmann_boundedTrialHit limits i rounds m hbar hm k N 0 T
    (hper.symm ▸ hL) (by simp)
  have hp0 : (P.run T 0).2.current.continuing.labels.length = L := by
    simp [P, repeatedTrialPolicy, Policy.run, twoPhasePolicy, FillingTrialState.continuing, hper]
  dsimp only at hbound
  rw [hper, hp0] at hbound
  have h₁ : boltzmann L {U | P.SameHistory T U 0} ≤ 1 :=
    (measure_mono (subset_univ _)).trans_eq measure_univ
  refine (measure_mono hsub).trans (hbound.trans ?_)
  exact (show _ ≤ 1 * ENNReal.ofReal (largestBarrierHit m N L) by gcongr).trans_eq (one_mul _)

/-- The distance allowance for the current contour grows by at most one round
budget between consecutive restarts. -/
def RepeatedTrialState.DepthInvariant (limits : TrialLimits) (total : ℕ)
    (s : RepeatedTrialState) : Prop :=
  0 < s.rounds ∧ s.rounds ≤ total ∧
  s.base ≤ (total - s.rounds) * limits.depthBudget ∧
  s.current.continuing.depth ≤ s.base + limits.depthBudget

/-- Installing a restart transfers the completed round's depth to the new base. -/
theorem repeated_resume_depth {limits : TrialLimits} {total : ℕ} {s : RepeatedTrialState}
    (h : s.DepthInvariant limits total) : (s.resume limits).DepthInvariant limits total := by
  rcases s.resume_spec limits with hh | ⟨j, _, hr, _, hh⟩
  · rwa [hh]
  · rw [hh]
    have hcount : total - (s.rounds - 1) = total - s.rounds + 1 := by
      unfold RepeatedTrialState.DepthInvariant at h
      omega
    have hround := h.2.1
    refine ⟨by dsimp only; omega, by dsimp only; omega, ?_,
      by simp [FillingTrialState.continuing, IntervalState.restartAt]⟩
    dsimp only
    rw [hcount, Nat.add_mul, one_mul]
    exact h.2.2.2.trans (Nat.add_le_add_right h.2.2.1 _)

private theorem round_advance_depth {limits : TrialLimits} {base : ℕ}
    {s : FillingTrialState} {pos : Position} {e : Event}
    (h : s.continuing.depth ≤ base + limits.depthBudget)
    (hc : s.choose (limits.atDepth base) = some pos) :
    (s.advance (limits.atDepth base) pos e).continuing.depth ≤ base + limits.depthBudget := by
  cases s with
  | filling b t =>
    change (b.shiftContinuing t e).depth ≤ _
    unfold SideBlock.shiftContinuing
    split <;> exact h
  | trying t =>
    have hd := advance_depth_le t.contour pos e
    rcases current_can_peel hc with ⟨k, hk, _, hdepth⟩ | ⟨k, hk, _, hdepth⟩
    · change t.contour.depth < base + limits.growthDepth at hdepth
      have hh : base + limits.growthDepth + 1 ≤ base + limits.depthBudget := by
        simp [TrialLimits.depthBudget, Nat.add_assoc]
      simp only [FillingTrialState.advance, TrialState.update, hk]
      split
      · simp only [beginFilling, FillingTrialState.continuing, IntervalState.resetLayer]
        omega
      · simp only [beginFilling, FillingTrialState.continuing]
        omega
    · change t.contour.depth < base + limits.searchDepth at hdepth
      have hh : base + limits.searchDepth ≤ base + limits.depthBudget :=
        Nat.add_le_add_left (le_max_right (limits.growthDepth + 1) limits.searchDepth) base
      simp only [FillingTrialState.advance, TrialState.update, hk]
      split <;> simp only [beginFilling, FillingTrialState.continuing] <;> omega

/-- A restarted run never exceeds its allotted absolute depth, and the resumed
base is charged to rounds already completed. -/
theorem repeatedTrialPolicy_depth (limits : TrialLimits) (i total : ℕ)
    (htotal : 0 < total) (T : Triangulation) (n : ℕ) :
    ((repeatedTrialPolicy limits i total).run T n).2.DepthInvariant limits total := by
  let P := repeatedTrialPolicy limits i total
  induction n with
  | zero => exact ⟨htotal, le_rfl, Nat.zero_le _, Nat.zero_le _⟩
  | succ n ih =>
    let X := P.run T n
    let Y := X.2.resume limits
    let q := X.1.holes.map List.length
    have hY := repeated_resume_depth ih
    change (P.run T (n + 1)).2.DepthInvariant limits total
    rw [Policy.run]
    change (match P.choose X.2 q with
      | none => X
      | some p => match atPosition X.1 p with
        | none => X
        | some (c, d) => (X.1.peel d,
          P.update X.2 q p (event d (WithHoles.after d c)))).2.DepthInvariant limits total
    cases hc : P.choose X.2 q with
    | none => exact ih
    | some pos =>
      dsimp only
      cases hpos : atPosition X.1 pos with
      | none => exact ih
      | some cd =>
        obtain ⟨c, d⟩ := cd
        dsimp only
        rw [repeatedTrialPolicy_update]
        have hchoose : Y.current.choose (limits.atDepth Y.base) = some pos := by
          change (if Y.rounds = 0 then none else _) = _ at hc
          split at hc
          · contradiction
          · exact hc
        exact ⟨hY.1, hY.2.1, hY.2.2.1, round_advance_depth hY.2.2.2 hchoose⟩

/-- The round counter is nonincreasing throughout the run. -/
theorem repeatedTrialPolicy_rounds_antitone (limits : TrialLimits) (i total : ℕ)
    (T : Triangulation) :
    Antitone (fun n => ((repeatedTrialPolicy limits i total).run T n).2.rounds) :=
  antitone_nat_of_succ_le fun n => (repeatedTrialPolicy_step_budget limits i total T n).2.1

end LemmaF
end PlanarMapsGrowthFragmentations
