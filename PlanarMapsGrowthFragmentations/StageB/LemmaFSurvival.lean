/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaFRoundCheckpoint

/-!
# Survival contraction at successive round checkpoints
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open StatefulPeeling PeelingD2 Proposition3Finite WithHoles

local instance : Countable Event := by
  let code : Event → ℕ
    | .close => 0
    | .grow => 1
    | .split k => k + 2
  exact Function.Injective.countable (f := code) (by
    intro x y h
    cases x <;> cases y <;> simp only [code] at h <;> congr <;> omega)

/-- Volume certificates at the original boundary index are preserved by matching
explored histories. -/
theorem TrialVolumeAt.of_history {limits : TrialLimits} {i total radius n : ℕ}
    {T U : Triangulation} [Finite U.Dart] (hp : T.perimeter = U.perimeter)
    (h : (repeatedTrialPolicy limits i total).SameHistory T U n)
    (hv : TrialVolumeAt limits i total radius T n) :
    TrialVolumeAt limits i total radius U n := by
  let P := repeatedTrialPolicy limits i total
  obtain ⟨d, hd, hc⟩ := hv
  have hi : i < U.boundary.length := by
    rw [length_boundary, ← hp, ← length_boundary]
    exact (List.getElem?_eq_some_iff.mp hd).1
  let a := U.boundary[i]
  have ha : U.boundary[i]? = some a := List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩
  obtain ⟨f, hf⟩ := h _ le_rfl
  exact ⟨a, ha, hc.trans_le (exposedBall_boundary_ncard_le hf
    (P.run_reachable T n) (P.run_reachable U n) hd ha)⟩

/-- The survivor checkpoint is determined by its finite explored history. -/
theorem TrialCheckpoint.of_history {limits : TrialLimits} {i total radius m j n : ℕ}
    {T U : Triangulation} [Finite T.Dart] [Finite U.Dart]
    (hp : T.perimeter = U.perimeter)
    (h : (repeatedTrialPolicy limits i total).SameHistory T U n)
    (hc : TrialCheckpoint limits i total radius m T j n) :
    TrialCheckpoint limits i total radius m U j n := by
  let P := repeatedTrialPolicy limits i total
  have hmem {k : ℕ} (hk : k ≤ n) : (P.run T k).2 = (P.run U k).2 :=
    P.memory_eq_of_sameHistory (fun l hl => hc.1 l (hl.trans_le hk))
      (fun l hl => h l (hl.trans hk))
  have hs : P.SameHistory U T n := fun k hk =>
    same_symm (valid_of_reachable (P.run_reachable T k))
      (valid_of_reachable (P.run_reachable U k)) (h k hk)
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun hv => hc.2.2.1 (hv.of_history hp.symm hs), ?_⟩
  · rw [P.sameHistory_selected hc.1 h k hk.le]
    exact hc.1 k hk
  · rw [← hmem hk]
    exact hc.2.1 k hk
  · rw [← hmem le_rfl]
    exact hc.2.2.2

private theorem transcript_eq_on_history {σ : Type*} (P : Policy σ)
    {T U : Triangulation} [Finite T.Dart] {n : ℕ}
    (hsteps : ∀ j < n, (P.selected (P.run T j).1 (P.run T j).2).isSome)
    (h : P.SameHistory T U n) : P.transcript T n = P.transcript U n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hpre : ∀ j < n, (P.selected (P.run T j).1 (P.run T j).2).isSome :=
      fun j hj => hsteps j (by omega)
    obtain ⟨⟨c, d⟩, hsel⟩ := Option.isSome_iff_exists.mp (hsteps n (by omega))
    obtain ⟨hshort, he⟩ := (P.sameHistory_succ_iff_observed hpre hsel).mp h
    rw [Policy.transcript, Policy.transcript, he, ih hpre hshort]
    simp [Policy.observedEvent, hsel]

/-- Cylinder of survivors at one specified checkpoint time and transcript. -/
def survivorCylinder (limits : TrialLimits) (L i total radius m j : ℕ)
    (a : ℕ × List Event) : Set Triangulation :=
  {T | Finite T.Dart ∧ T.perimeter = L ∧ TrialCheckpoint limits i total radius m T j a.1 ∧
    (repeatedTrialPolicy limits i total).transcript T a.1 = a.2}

private theorem survivorCylinder_eq_history {limits : TrialLimits} {L i total radius m j : ℕ}
    {a : ℕ × List Event} {T : Triangulation}
    (hT : T ∈ survivorCylinder limits L i total radius m j a) :
    let P := repeatedTrialPolicy limits i total
    survivorCylinder limits L i total radius m j a =
      {U | Finite U.Dart ∧ U.perimeter = L ∧ P.SameHistory T U a.1} := by
  let P := repeatedTrialPolicy limits i total
  obtain ⟨hF, hL, hc, hw⟩ := hT
  let := hF
  ext U
  constructor
  · intro h
    obtain ⟨hUF, hUL, _, hUw⟩ := h
    exact ⟨hUF, hUL, P.sameHistory_of_transcript (hL.trans hUL.symm) hc.1 (hw.trans hUw.symm)⟩
  · rintro ⟨hUF, hUL, hh⟩
    let := hUF
    exact ⟨hUF, hUL, hc.of_history (hL.trans hUL.symm) hh,
      (transcript_eq_on_history P hc.1 hh).symm.trans hw⟩

private theorem survivorCylinder_union {limits : TrialLimits} {L i total radius m j : ℕ} :
    trialSurvives limits L i total radius m j =
      ⋃ a, survivorCylinder limits L i total radius m j a := by
  ext T
  rw [Set.mem_iUnion]
  exact ⟨fun ⟨hF, hp, n, hh⟩ =>
    ⟨(n, (repeatedTrialPolicy limits i total).transcript T n), hF, hp, hh, rfl⟩,
    fun ⟨a, hF, hp, hh, _⟩ => ⟨hF, hp, a.1, hh⟩⟩

private theorem survivorCylinder_disjoint {limits : TrialLimits} {L i total radius m j : ℕ} :
    Pairwise (fun a b => Disjoint (survivorCylinder limits L i total radius m j a)
      (survivorCylinder limits L i total radius m j b)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  rintro T ⟨_, _, ha, hwa⟩ ⟨_, _, hb, hwb⟩
  have he := ha.unique hb
  apply hab
  exact Prod.ext he (hwa.symm.trans (he.symm ▸ hwb))

private theorem survivorCylinder_nullMeasurable {limits : TrialLimits} {L i total radius m j : ℕ}
    (a : ℕ × List Event) : NullMeasurableSet
      (survivorCylinder limits L i total radius m j a) (boltzmann L) := by
  let C := survivorCylinder limits L i total radius m j a
  by_cases hn : C.Nonempty
  · obtain ⟨T, hT⟩ := hn
    let := hT.1
    have hh := survivorCylinder_eq_history hT
    dsimp only at hh
    change NullMeasurableSet C (boltzmann L)
    rw [show C = _ from hh]
    have hS := (repeatedTrialPolicy limits i total).nullMeasurableSet_sameHistory T a.1 L hT.2.2.1.1
    have hF : MeasurableSet {U : Triangulation | Finite U.Dart ∧ U.perimeter = L} := by
      simpa using measurable_finite_event L univ (by simp)
    simpa only [Set.inter_def, Set.mem_ofPred_eq, and_assoc] using
      hF.nullMeasurableSet.inter hS
  · change NullMeasurableSet C (boltzmann L)
    rw [Set.not_nonempty_iff_eq_empty.mp hn]
    exact MeasurableSet.empty.nullMeasurableSet

/-- If each survivor checkpoint has a uniform conditional probability of a
certificate during the next round, survival contracts by that fraction. -/
theorem boltzmann_survival_step {limits : TrialLimits} {L i total radius m j : ℕ}
    {ε : ℝ} (hε : 0 ≤ ε) (_hε' : ε ≤ 1) (_hj : j < total)
    (hlocal : ∀ (T : Triangulation) [Finite T.Dart] (n : ℕ), T.perimeter = L →
      TrialCheckpoint limits i total radius m T j n →
      let S := {U | (repeatedTrialPolicy limits i total).SameHistory T U n}
      boltzmann L S * ENNReal.ofReal ε ≤
        boltzmann L (S ∩ roundWitness limits L i total (total - j) radius)) :
    boltzmann L (trialSurvives limits L i total radius m (j + 1)) ≤
      ENNReal.ofReal (1 - ε) * boltzmann L (trialSurvives limits L i total radius m j) := by
  let P := repeatedTrialPolicy limits i total
  let W := roundWitness limits L i total (total - j) radius
  let C := survivorCylinder limits L i total radius m j
  let G := trialSurvives limits L i total radius m (j + 1)
  have hW : MeasurableSet W := measurableSet_roundWitness ..
  have hC (a : ℕ × List Event) : NullMeasurableSet (C a) (boltzmann L) :=
    survivorCylinder_nullMeasurable a
  have hsub : G ⊆ ⋃ a, C a \ W := by
    rintro T ⟨hF, hp, n, hn⟩
    let := hF
    obtain ⟨k, _, hk⟩ := hn.previous
    exact Set.mem_iUnion.mpr ⟨(k, P.transcript T k), ⟨hF, hp, hk, rfl⟩,
      hn.excludes_roundWitness⟩
  have hstep (a : ℕ × List Event) : boltzmann L (C a \ W) ≤
      ENNReal.ofReal (1 - ε) * boltzmann L (C a) := by
    by_cases h0 : boltzmann L (C a) = 0
    · simpa only [h0, mul_zero] using
        (measure_mono (Set.sdiff_subset (s := C a) (t := W))).trans_eq h0
    obtain ⟨T, hT, -⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae h0
      (s := C a) (Filter.Eventually.of_forall fun _ => trivial)
    let := hT.1
    have hLp := hT.2.1 ▸ T.perimeter_pos
    let := boltzmannProbability L hLp
    let S := {U | P.SameHistory T U a.1}
    have hEq : C a =ᵐ[boltzmann L] S := by
      have hh := survivorCylinder_eq_history hT
      filter_upwards [BoltzmannProbability.ae_finite_perimeter L] with U hU
      apply propext
      rw [show C a = _ from hh]
      exact ⟨fun h => h.2.2, fun h => ⟨hU.1, hU.2, h⟩⟩
    have hLower : boltzmann L (C a) * ENNReal.ofReal ε ≤ boltzmann L (C a ∩ W) := by
      rw [measure_congr hEq, measure_congr (hEq.inter Filter.EventuallyEq.rfl)]
      exact hlocal T a.1 hT.2.1 hT.2.2.1
    have hSubtract : boltzmann L (C a \ W) =
        boltzmann L (C a) - boltzmann L (C a ∩ W) := by
      rw [← Set.sdiff_inter_self_eq_sdiff, Set.inter_comm W (C a)]
      exact measure_sdiff Set.inter_subset_left ((hC a).inter hW.nullMeasurableSet)
        (measure_ne_top _ _)
    rw [hSubtract]
    refine (tsub_le_tsub_left hLower _).trans_eq ?_
    have hε₁ : ENNReal.ofReal (1 - ε) = 1 - ENNReal.ofReal ε := by
      rw [ENNReal.ofReal_sub _ hε, ENNReal.ofReal_one]
    rw [hε₁, ENNReal.sub_mul (fun _ _ => measure_ne_top _ _), one_mul,
      mul_comm (ENNReal.ofReal ε)]
  have heq : trialSurvives limits L i total radius m j = ⋃ a, C a := survivorCylinder_union
  rw [heq, measure_iUnion₀ (fun a b h => (survivorCylinder_disjoint h).aedisjoint) hC,
    ← ENNReal.tsum_mul_left]
  exact (measure_mono hsub).trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hstep))

end LemmaF
end PlanarMapsGrowthFragmentations
