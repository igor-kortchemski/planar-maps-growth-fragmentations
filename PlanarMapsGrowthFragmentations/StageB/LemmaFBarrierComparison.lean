/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFRepeatedPerimeter
public import PlanarMapsGrowthFragmentations.StageB.LemmaFIteration
public import PlanarMapsGrowthFragmentations.StageB.LemmaFCylinderComposition

/-!
# Comparing barrier probabilities with the continuing chain
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open StatefulPeeling PeelingD2 Proposition3Finite WithHoles

/-- The selected peel is charged only when it belongs to a trying round. -/
def RepeatedTrialState.charged (limits : TrialLimits) (s : RepeatedTrialState) : Bool :=
  match (s.resume limits).current with
  | .trying _ => true
  | .filling _ _ => false

/-- Barrier hit during a bounded suffix of a run, within a given budget of
continuing-chain peels. Side-block peels do not decrement the budget. -/
def BoundedTrialHit (limits : TrialLimits) (i rounds m : ℕ) (T : Triangulation) :
    ℕ → ℕ → ℕ → Prop
  | 0, n, _ =>
    ((repeatedTrialPolicy limits i rounds).run T n).2.current.continuing.labels.length ≤ m
  | k + 1, n, N =>
    let P := repeatedTrialPolicy limits i rounds
    let X := P.run T n
    X.2.current.continuing.labels.length ≤ m ∨
      (P.selected X.1 X.2).isSome ∧
        if X.2.charged limits then
          0 < N ∧ BoundedTrialHit limits i rounds m T k (n + 1) (N - 1)
        else BoundedTrialHit limits i rounds m T k (n + 1) N

private theorem largestBarrierHit_nonneg (m N p : ℕ) (hp : 0 < p) :
    0 ≤ largestBarrierHit m N p := by
  induction N generalizing p with
  | zero => unfold largestBarrierHit; split <;> norm_num
  | succ N ih =>
    rw [largestBarrierHit]
    split
    · norm_num
    · exact add_nonneg
        (mul_nonneg (K1Weights.bNew_nonneg partitionFunction hp)
          (ih _ (by omega)))
        (Finset.sum_nonneg fun k hk =>
          mul_nonneg (K1Weights.bSplit_nonneg partitionFunction hp (Finset.mem_range.mp hk))
            (ih _ (lt_of_lt_of_le (Nat.succ_pos k) (le_max_left _ _))))

private theorem largestBarrierHit_at_barrier {m N p : ℕ} (h : p ≤ m) :
    largestBarrierHit m N p = 1 := by cases N <;> simp [largestBarrierHit, h]

private def aboveBarrierEvents (p : ℕ) (hp : 3 ≤ p) :
    Option (Fin p) ≃ {e // Admissible p e} where
  toFun
    | none => ⟨.grow, trivial⟩
    | some k => ⟨.split k, k.isLt⟩
  invFun x := match x with
    | ⟨.grow, _⟩ => none
    | ⟨.split k, hk⟩ => some ⟨k, hk⟩
    | ⟨.close, _⟩ => none
  left_inv x := by cases x <;> rfl
  right_inv x := by
    obtain ⟨e, he⟩ := x
    cases e with
    | close => change p = 2 at he; omega
    | grow | split => rfl

private theorem largestBarrierHit_succ_ennreal {m N p : ℕ} (hm : 2 ≤ m) (hp : m < p) :
    (∑' e : {e // Admissible p e}, ENNReal.ofReal (eventWeight p e.val) *
      ENNReal.ofReal (largestBarrierHit m N ((replacementPerimeters p e.val).foldr max 0))) =
      ENNReal.ofReal (largestBarrierHit m (N + 1) p) := by
  rw [← (aboveBarrierEvents p (by omega)).tsum_eq, largestBarrierHit, ite_eq_right (by omega)]
  have hpos : 0 < p := by omega
  rw [tsum_fintype, Fintype.sum_option]
  change ENNReal.ofReal (bNew p) *
      ENNReal.ofReal (largestBarrierHit m N (max (p + 1) 0)) +
      (∑ k : Fin p, ENNReal.ofReal (bSplit p k) *
        ENNReal.ofReal (largestBarrierHit m N (max (k + 1) (max (p - k) 0)))) = _
  simp only [Nat.max_zero]
  have hnon (k : ℕ) (hk : k ∈ Finset.range p) :
      0 ≤ bSplit p k * largestBarrierHit m N (max (k + 1) (p - k)) :=
    mul_nonneg (K1Weights.bSplit_nonneg partitionFunction hpos (Finset.mem_range.mp hk))
      (largestBarrierHit_nonneg m N _ (lt_of_lt_of_le (Nat.succ_pos k) (le_max_left _ _)))
  have hg := K1Weights.bNew_nonneg partitionFunction hpos
  rw [ENNReal.ofReal_add (mul_nonneg hg (largestBarrierHit_nonneg m N _ (by omega)))
    (Finset.sum_nonneg hnon), ← ENNReal.ofReal_mul hg, ENNReal.ofReal_sum_of_nonneg hnon]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  exact (ENNReal.ofReal_mul (K1Weights.bSplit_nonneg partitionFunction hpos k.isLt)).symm

private theorem observedEvent_admissible_on_history {σ : Type*} (P : Policy σ)
    {T U : Triangulation} [Finite T.Dart] {n : ℕ} {c : List T.Dart} {d : T.Dart}
    (hsteps : ∀ j < n, (P.selected (P.run T j).1 (P.run T j).2).isSome)
    (hsel : P.selected (P.run T n).1 (P.run T n).2 = some (c, d))
    (hU : P.SameHistory T U n) :
    ∃ e, P.observedEvent U n = some e ∧ Admissible c.length e := by
  obtain ⟨f, hf⟩ := hU _ le_rfl
  have hh := P.selected_iso hf (P.run T n).2
  rw [hsel, P.memory_eq_of_sameHistory hsteps hU] at hh
  let c' := c.map (across f)
  let d' := across f d
  change P.selected (P.run U n).1 (P.run U n).2 = some (c', d') at hh
  refine ⟨event d' (after d' c'), ?_, ?_⟩
  · simp [Policy.observedEvent, hh]
  · have he := event_admissible (P.selected_mem hh).2
    change Admissible c'.length (event d' (after d' c')) at he
    simpa only [c', List.length_map] using he

private theorem event_weights_on_nonzero_history {σ : Type*} (P : Policy σ)
    (T : Triangulation) [Finite T.Dart] {n : ℕ} {c : List T.Dart} {d : T.Dart}
    (hsteps : ∀ j < n, (P.selected (P.run T j).1 (P.run T j).2).isSome)
    (hsel : P.selected (P.run T n).1 (P.run T n).2 = some (c, d))
    (hS : boltzmann T.perimeter {U | P.SameHistory T U n} ≠ 0) :
    (∑' e : {e // Admissible c.length e}, ENNReal.ofReal (eventWeight c.length e.val)) = 1 := by
  obtain ⟨L, R, j, hj, hh, rfl⟩ := P.selected_split hsel
  have hc := P.boltzmann_one_step_on_history hsteps hh hj hsel (fun _ => 1)
  have he : boltzmann T.perimeter {U | P.SameHistory T U n} =
      boltzmann T.perimeter {U | P.SameHistory T U n} *
        ∑' e : {e // Admissible c.length e}, ENNReal.ofReal (eventWeight c.length e.val) := by
    simpa only [lintegral_const, Measure.restrict_apply_univ, mul_one, one_mul] using hc
  let := boltzmannProbability T.perimeter T.perimeter_pos
  exact (ENNReal.mul_right_inj hS (measure_ne_top _ _)).mp (he.symm.trans (mul_one _).symm)

/-- The probability of a future barrier hit on a finite history is bounded by
the stopped largest-child chain with the remaining continuing-peel budget. -/
theorem boltzmann_boundedTrialHit (limits : TrialLimits) (i rounds m : ℕ)
    (hbar : 3 ≤ limits.barrier) (hm : 2 ≤ m)
    (k N n : ℕ) (T : Triangulation) [Finite T.Dart] (hstart : limits.barrier ≤ T.perimeter)
    (hsteps : ∀ j < n, let P := repeatedTrialPolicy limits i rounds
      (P.selected (P.run T j).1 (P.run T j).2).isSome) :
    let P := repeatedTrialPolicy limits i rounds
    let S := {U | P.SameHistory T U n}
    let p := (P.run T n).2.current.continuing.labels.length
    boltzmann T.perimeter {U ∈ S | BoundedTrialHit limits i rounds m U k n N} ≤
      boltzmann T.perimeter S * ENNReal.ofReal (largestBarrierHit m N p) := by
  let P := repeatedTrialPolicy limits i rounds
  induction k generalizing N n T with
  | zero =>
    let S := {U | P.SameHistory T U n}
    let p := (P.run T n).2.current.continuing.labels.length
    change boltzmann T.perimeter {U ∈ S | _} ≤
      boltzmann T.perimeter S * ENNReal.ofReal (largestBarrierHit m N p)
    by_cases hp : p ≤ m
    · simpa only [largestBarrierHit_at_barrier hp, ENNReal.ofReal_one, mul_one] using
        (measure_mono (show {U ∈ S | BoundedTrialHit limits i rounds m U 0 n N} ⊆ S
          from fun _ hu => hu.1))
    · have hEmpty : {U ∈ S | BoundedTrialHit limits i rounds m U 0 n N} = ∅ := by
        ext U
        change (P.SameHistory T U n ∧
          (P.run U n).2.current.continuing.labels.length ≤ m) ↔ False
        refine iff_false_intro fun hu => hp ?_
        change (P.run T n).2.current.continuing.labels.length ≤ m
        rw [P.memory_eq_of_sameHistory hsteps hu.1]
        exact hu.2
      rw [hEmpty, measure_empty]
      exact zero_le
  | succ k ih =>
    let X := P.run T n
    let p := X.2.current.continuing.labels.length
    let S := {U | P.SameHistory T U n}
    let E := {U ∈ S | BoundedTrialHit limits i rounds m U (k + 1) n N}
    change boltzmann T.perimeter E ≤
      boltzmann T.perimeter S * ENNReal.ofReal (largestBarrierHit m N p)
    by_cases hp : p ≤ m
    · rw [largestBarrierHit_at_barrier hp, ENNReal.ofReal_one, mul_one]
      exact measure_mono (fun _ hu => hu.1)
    have hmem {U : Triangulation} (hu : U ∈ S) : (P.run U n).2 = X.2 :=
      (P.memory_eq_of_sameHistory hsteps hu).symm
    have hexpand {U : Triangulation} (hu : U ∈ E) :
        (P.selected (P.run U n).1 (P.run U n).2).isSome ∧
          if X.2.charged limits then
            0 < N ∧ BoundedTrialHit limits i rounds m U k (n + 1) (N - 1)
          else BoundedTrialHit limits i rounds m U k (n + 1) N := by
      have hh : (P.run U n).2.current.continuing.labels.length ≤ m ∨
          (P.selected (P.run U n).1 (P.run U n).2).isSome ∧
            if (P.run U n).2.charged limits then
              0 < N ∧ BoundedTrialHit limits i rounds m U k (n + 1) (N - 1)
            else BoundedTrialHit limits i rounds m U k (n + 1) N := hu.2
      have hh' : ¬ (P.run U n).2.current.continuing.labels.length ≤ m := by
        rw [hmem hu.1]
        exact hp
      obtain ⟨hpos, hnext⟩ := hh.resolve_left hh'
      exact ⟨hpos, by rwa [hmem hu.1] at hnext⟩
    cases hsel : P.selected X.1 X.2 with
    | none =>
      have he : E = ∅ := by
        ext U
        refine iff_false_intro fun hu => ?_
        have hno := P.sameHistory_selected hsteps hu.1 n le_rfl
        change _ = (P.selected X.1 X.2).isSome at hno
        rw [hsel, Option.isSome_none] at hno
        exact Bool.false_ne_true (hno.symm.trans (hexpand hu).1)
      rw [he, measure_empty]
      exact zero_le
    | some cd =>
      obtain ⟨c, d⟩ := cd
      by_cases hS : boltzmann T.perimeter S = 0
      · exact (measure_mono (fun _ hu => hu.1)).trans (by rw [hS, zero_mul])
      obtain ⟨L, R, j, hj, hh, rfl⟩ := P.selected_split hsel
      let I := {e // Admissible c.length e}
      let C (e : I) := {U ∈ S | P.observedEvent U n = some e.val}
      have hmass (e : I) : boltzmann T.perimeter (C e) =
          boltzmann T.perimeter S * ENNReal.ofReal (eventWeight c.length e.val) :=
        P.boltzmann_event_on_history T hsteps hh hj hsel e.property
      let r := if X.2.charged limits then N - 1 else N
      have hchild (e : I) :
          boltzmann T.perimeter (E ∩ C e) ≤
            boltzmann T.perimeter (C e) * ENNReal.ofReal
              (largestBarrierHit m r (if X.2.charged limits then
                (replacementPerimeters p e.val).foldr max 0 else p)) := by
        by_cases hz : boltzmann T.perimeter (C e) = 0
        · exact (measure_mono Set.inter_subset_right).trans (by rw [hz, zero_mul])
        obtain ⟨U, hF, hper, hu, hobs, hUs, hC⟩ :=
          exists_cycleCylinder_reference P T (es := [e.val]) hsteps
            (by simpa [C, S, Policy.observes])
        let := hF
        have hUs' : ∀ j < n + 1, (P.selected (P.run U j).1 (P.run U j).2).isSome := by
          simpa using hUs
        have hC' : C e = {V | P.SameHistory U V (n + 1)} := by
          simpa [C, S, Policy.observes] using hC
        have ho := repeatedTrialPolicy_observed_perimeter limits i rounds hbar
          (hper.symm ▸ hstart) hobs.1
        have hp' : (P.run U (n + 1)).2.current.continuing.labels.length =
            if X.2.charged limits then (replacementPerimeters p e.val).foldr max 0 else p := by
          dsimp only at ho
          rw [hmem hu] at ho
          cases hstage : (X.2.resume limits).current with
          | trying t =>
            rw [hstage] at ho
            simpa [RepeatedTrialState.charged, hstage, p] using ho.2.2.2
          | filling b t =>
            rw [hstage] at ho
            simpa [RepeatedTrialState.charged, hstage, p] using ho
        have hsub : E ∩ C e ⊆
            {V ∈ C e |
              BoundedTrialHit limits i rounds m V k (n + 1) r} := by
          rintro V ⟨hv, hvC⟩
          refine ⟨hvC, ?_⟩
          have ht := (hexpand hv).2
          unfold r
          split
          · rw [ite_eq_left ‹_›] at ht
            exact ht.2
          · rwa [ite_eq_right ‹_›] at ht
        have hih := ih r (n + 1) U (hper.symm ▸ hstart) hUs'
        dsimp only at hih
        rw [hper, ← hC', hp'] at hih
        exact (measure_mono hsub).trans hih
      have hu : E ⊆ ⋃ e : I, E ∩ C e := by
        intro U hU
        obtain ⟨e, he, hA⟩ := observedEvent_admissible_on_history P hsteps hsel hU.1
        exact Set.mem_iUnion.mpr ⟨⟨e, hA⟩, hU, hU.1, he⟩
      have hsum : boltzmann T.perimeter E ≤
          boltzmann T.perimeter S * ∑' e : I, ENNReal.ofReal (eventWeight c.length e.val) *
            ENNReal.ofReal (largestBarrierHit m r (if X.2.charged limits then
              (replacementPerimeters p e.val).foldr max 0 else p)) := by
        refine (measure_mono hu).trans ((measure_iUnion_le _).trans ?_)
        rw [← ENNReal.tsum_mul_left]
        apply ENNReal.tsum_le_tsum
        intro e
        simpa only [hmass, mul_assoc] using hchild e
      cases hstage : (X.2.resume limits).current with
      | filling b t =>
        have hb : X.2.charged limits = false := by simp [RepeatedTrialState.charged, hstage]
        have hnorm := event_weights_on_nonzero_history P T hsteps hsel hS
        change (∑' e : I, ENNReal.ofReal (eventWeight c.length e.val)) = 1 at hnorm
        simpa only [r, hb, Bool.false_eq_true, ite_false, ENNReal.tsum_mul_right, hnorm,
          one_mul] using hsum
      | trying t =>
        have hb : X.2.charged limits = true := by simp [RepeatedTrialState.charged, hstage]
        cases N with
        | zero =>
          have he : E = ∅ := by
            ext U
            refine iff_false_intro fun hu => ?_
            simpa only [hb, ite_true, Nat.lt_irrefl, false_and] using (hexpand hu).2
          rw [he, measure_empty]
          exact zero_le
        | succ N =>
          have hplen : c.length = p :=
            repeatedTrialPolicy_charged_perimeter limits i rounds hbar hstart hstage hsel
          have hlt : m < c.length := hplen.symm ▸ Nat.lt_of_not_ge hp
          rw [← hplen] at hsum
          have hsum' : boltzmann T.perimeter E ≤ boltzmann T.perimeter S *
              ∑' e : {e // Admissible c.length e}, ENNReal.ofReal (eventWeight c.length e.val) *
                ENNReal.ofReal (largestBarrierHit m N ((replacementPerimeters c.length e.val).foldr
                  max 0)) := by
            simpa only [r, hb, ite_true, Nat.add_sub_cancel] using hsum
          rw [largestBarrierHit_succ_ennreal hm hlt, hplen] at hsum'
          exact hsum'

end LemmaF
end PlanarMapsGrowthFragmentations
