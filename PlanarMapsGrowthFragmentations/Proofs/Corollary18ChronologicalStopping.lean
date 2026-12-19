/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary18ChronologicalLaw

/-!
# The oriented law at a chronological stopping time

The identities apply to test events measurable in the stopped full exploration history.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical ENNReal

namespace PlanarMapsGrowthFragmentations.Corollary18Node

open WithHoles PeelingD2 Twigs LocallyLargestChainNode MartingaleNode Proposition3Finite
open Lemma13Geometry

/-- The selected high count and perimeter are invariant under isomorphism of the current history. -/
theorem selectedCount_eq_of_iso {A : PeelingAlgorithm} (hA : A.IsLayers)
    {T U : Triangulation} {n : ℕ} {f : T.Dart → U.Dart}
    (hf : IsIso f (A.explore T n) (A.explore U n)) :
    ((selectedCycle A U n).length, highCount (selectedCycle A U n)) =
      ((selectedCycle A T n).length, highCount (selectedCycle A T n)) := by
  rw [selectedCycle_iso A hf, List.length_map]
  apply congrArg (Prod.mk _)
  apply highCount_eq_of_heights_eq
  cases hidx : selectedHoleIndex A T n with
  | none => simp [selectedCycle, hidx, heights]
  | some i =>
    cases hc : (A.explore T n).holes[i]? with
    | none => simp [selectedCycle, hidx, hc, heights]
    | some c =>
      simp only [selectedCycle, hidx, Option.bind_some, hc, Option.getD_some]
      exact heights_map_across hA hf (List.mem_of_getElem? hc)

/-- The history-wise law for any selected hole integrates on adapted test sets. -/
theorem setLIntegral_selectedStep (A : PeelingAlgorithm) (hA : A.IsLayers) (p n : ℕ)
    (F : ℕ → ℕ → Event → ℝ → ℝ≥0∞) {B : Set Triangulation}
    (hB : MeasurableSet[A.filtration n] B)
    (hlarge : ∀ T ∈ B, 3 ≤ (selectedCycle A T n).length) :
    (∫⁻ T in B, F (selectedCycle A T n).length (highCount (selectedCycle A T n))
        (selectedEvent A T n) (selectedIncrement A T n) ∂boltzmann p) =
      ∫⁻ T in B, selectedStepMean (selectedCycle A T n).length
        (highCount (selectedCycle A T n)) F ∂boltzmann p := by
  let P (T : Triangulation) := F (selectedCycle A T n).length (highCount (selectedCycle A T n))
    (selectedEvent A T n) (selectedIncrement A T n)
  let Q (T : Triangulation) := selectedStepMean (selectedCycle A T n).length
    (highCount (selectedCycle A T n)) F
  have heq := setLIntegral_eq_of_history A n p (B.indicator P) (B.indicator Q) (fun T _ hp => by
    let S := {U : Triangulation | (A.explore T n).Same (A.explore U n)}
    have hS := nullMeasurableSet_history p A T n
    have hAE {X Y : Triangulation → ℝ≥0∞} (h : ∀ U ∈ S, X U = Y U) :
        X =ᵐ[(boltzmann p).restrict S] Y :=
      (ae_restrict_iff'₀ hS).mpr (Eventually.of_forall h)
    change (∫⁻ U in S, _ ∂_) = ∫⁻ U in S, _ ∂_
    by_cases hT : T ∈ B
    · have hP : B.indicator P =ᵐ[(boltzmann p).restrict S] P := hAE
        (fun U hU => indicator_of_mem ((mem_of_history A hB hU).mp hT) P)
      have hQ : B.indicator Q =ᵐ[(boltzmann p).restrict S] fun _ => Q T := hAE
        (fun U ⟨f, hf⟩ => by
          rw [indicator_of_mem ((mem_of_history A hB ⟨f, hf⟩).mp hT)]
          have h := selectedCount_eq_of_iso hA hf
          exact congrArg (fun z : ℕ × ℕ => selectedStepMean z.1 z.2 F) h)
      rw [lintegral_congr_ae hP, lintegral_congr_ae hQ, lintegral_const,
        Measure.restrict_apply_univ, mul_comm]
      simpa only [P, Q, hp] using selectedStep_law A hA T n (hlarge T hT) F
    · apply lintegral_congr_ae
      apply hAE
      intro U hU
      have hU' : U ∉ B := fun h => hT ((mem_of_history A hB hU).mpr h)
      rw [indicator_of_notMem hU', indicator_of_notMem hU']) hB
  have ha := ae_restrict_mem (μ := boltzmann p) (A.filtration.le _ _ hB)
  rw [lintegral_congr_ae (ha.mono fun _ hT => indicator_of_mem hT P),
    lintegral_congr_ae (ha.mono fun _ hT => indicator_of_mem hT Q)] at heq
  exact heq

/-- At any finite stopping time, the oriented event of the next peel and its mean-height
increment satisfy the same conditional law as at a deterministic step. -/
theorem setLIntegral_selectedStep_at_stoppingTime (A : PeelingAlgorithm) (hA : A.IsLayers)
    (p : ℕ) {τ : Triangulation → WithTop ℕ} (hτ : IsStoppingTime A.filtration τ)
    (F : ℕ → ℕ → Event → ℝ → ℝ≥0∞) {B : Set Triangulation}
    (hB : MeasurableSet[hτ.measurableSpace] B)
    (hfinite : ∀ T ∈ B, τ T ≠ ⊤)
    (hlarge : ∀ T ∈ B, 3 ≤ (selectedCycle A T ((τ T).untopD 0)).length) :
    (∫⁻ T in B,
      let n := (τ T).untopD 0
      F (selectedCycle A T n).length (highCount (selectedCycle A T n))
        (selectedEvent A T n) (selectedIncrement A T n) ∂boltzmann p) =
      ∫⁻ T in B, let n := (τ T).untopD 0
        selectedStepMean (selectedCycle A T n).length
          (highCount (selectedCycle A T n)) F ∂boltzmann p := by
  let D (n : ℕ) := B ∩ {T | τ T = (n : WithTop ℕ)}
  have hD (n : ℕ) : MeasurableSet[A.filtration n] (D n) :=
    (hτ.measurableSet_inter_eq_iff B n).mp
      (hB.inter (hτ.measurableSet_eq_of_countable' n))
  have hd : Pairwise fun n m => Disjoint (D n) (D m) := by
    intro n m hnm
    apply Set.disjoint_left.mpr
    intro T hn hm
    exact hnm (WithTop.coe_injective (hn.2.symm.trans hm.2))
  have he : B = ⋃ n, D n := by
    ext T
    simp only [mem_iUnion]
    refine ⟨fun hT => ?_, fun ⟨_, hn⟩ => hn.1⟩
    lift τ T to ℕ using hfinite T hT with n hn
    exact ⟨n, hT, hn.symm⟩
  let P (T : Triangulation) :=
    let n := (τ T).untopD 0
    F (selectedCycle A T n).length (highCount (selectedCycle A T n))
      (selectedEvent A T n) (selectedIncrement A T n)
  let Q (T : Triangulation) :=
    let n := (τ T).untopD 0
    selectedStepMean (selectedCycle A T n).length (highCount (selectedCycle A T n)) F
  change (∫⁻ T in B, P T ∂_) = ∫⁻ T in B, Q T ∂_
  rw [he, lintegral_iUnion (fun n => A.filtration.le _ _ (hD n)) hd,
    lintegral_iUnion (fun n => A.filtration.le _ _ (hD n)) hd]
  apply tsum_congr
  intro n
  have ha := ae_restrict_mem (μ := boltzmann p) (A.filtration.le _ _ (hD n))
  have hn (T : Triangulation) (hT : T ∈ D n) : (τ T).untopD 0 = n := by rw [hT.2]; rfl
  have hl (T : Triangulation) (hT : T ∈ D n) : 3 ≤ (selectedCycle A T n).length :=
    hn T hT ▸ hlarge T hT.1
  have hP : P =ᵐ[(boltzmann p).restrict (D n)] fun T =>
      F (selectedCycle A T n).length (highCount (selectedCycle A T n))
        (selectedEvent A T n) (selectedIncrement A T n) :=
    ha.mono fun T hT => by dsimp [P]; rw [hn T hT]
  have hQ : Q =ᵐ[(boltzmann p).restrict (D n)] fun T =>
      selectedStepMean (selectedCycle A T n).length (highCount (selectedCycle A T n)) F :=
    ha.mono fun T hT => by dsimp [Q]; rw [hn T hT]
  rw [lintegral_congr_ae hP, lintegral_congr_ae hQ]
  exact setLIntegral_selectedStep A hA p n F (hD n) hl

/-- The oriented one-step law at the first peel of the specified chronological word and age. -/
theorem setLIntegral_chronologicalStep (A : PeelingAlgorithm) (hA : A.IsLayers)
    (p : ℕ) (cutoff : ℝ) (u : Ulam) (i : ℕ) (F : ℕ → ℕ → Event → ℝ → ℝ≥0∞)
    {B : Set Triangulation}
    (hB : MeasurableSet[(isStoppingTime_chronologicalPeel A cutoff u i).measurableSpace] B)
    (hfinite : ∀ T ∈ B, (firstTime fun n => T ∈ chronologicalPeelEvent A cutoff u i n) ≠ ⊤)
    (hlarge : ∀ T ∈ B, 3 ≤ (selectedCycle A T
      ((firstTime fun n => T ∈ chronologicalPeelEvent A cutoff u i n).untopD 0)).length) :
    (∫⁻ T in B,
      let n := (firstTime fun n => T ∈ chronologicalPeelEvent A cutoff u i n).untopD 0
      F (selectedCycle A T n).length (highCount (selectedCycle A T n))
        (selectedEvent A T n) (selectedIncrement A T n) ∂boltzmann p) =
      ∫⁻ T in B,
        let n := (firstTime fun n => T ∈ chronologicalPeelEvent A cutoff u i n).untopD 0
        selectedStepMean (selectedCycle A T n).length
          (highCount (selectedCycle A T n)) F ∂boltzmann p :=
  setLIntegral_selectedStep_at_stoppingTime A hA p
    (isStoppingTime_chronologicalPeel A cutoff u i) F hB hfinite hlarge

end PlanarMapsGrowthFragmentations.Corollary18Node
