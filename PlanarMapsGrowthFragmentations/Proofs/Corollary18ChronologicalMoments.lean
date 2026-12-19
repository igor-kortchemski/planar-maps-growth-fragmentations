/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Corollary18ChronologicalStopping
public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

/-!
# Moments of the oriented increments at chronological peels
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical ENNReal

namespace PlanarMapsGrowthFragmentations.Corollary18Node

open WithHoles PeelingD2 Twigs LocallyLargestChainNode MartingaleNode Proposition3Finite
open Lemma13Geometry Lemma17Node K1Weights

/-- Perimeter and high count of the selected hole are measurable before peeling. -/
theorem measurable_selectedCount (A : PeelingAlgorithm) (hA : A.IsLayers) (n : ℕ) :
    Measurable[A.filtration n] (fun T => ((selectedCycle A T n).length,
      highCount (selectedCycle A T n))) := by
  apply StronglyMeasurable.measurable
  apply stronglyMeasurable_history measurableSet_history A n
  rintro T U ⟨f, hf⟩
  exact (selectedCount_eq_of_iso hA hf).symm

/-- The selected height increment, guarded by its perimeter, is observable after the peel. -/
theorem measurable_selectedIncrement_large (A : PeelingAlgorithm) (hA : A.IsLayers) (n : ℕ) :
    Measurable[A.filtration (n + 1)] (fun T =>
      if 3 ≤ (selectedCycle A T n).length then selectedIncrement A T n else 0) := by
  apply StronglyMeasurable.measurable
  apply stronglyMeasurable_history measurableSet_history A (n + 1)
  rintro T U ⟨f, hf⟩
  have hprev := explore_isIso_of_le reachableRegions A (Nat.le_succ n) hf
  have hcount := selectedCount_eq_of_iso hA hprev
  have hl := congrArg Prod.fst hcount
  have hj := congrArg Prod.snd hcount
  dsimp only at hl hj
  rw [← hl]
  split
  · rename_i hU
    rw [selectedIncrement_eq_event hA hU, selectedIncrement_eq_event hA (by rwa [← hl]),
      hl, hj, selectedEvent_eq_observation, selectedEvent_eq_observation, peelObservation_iso A hf]
  · rfl

/-- A stopping time with values in the exploration steps gives a measurable natural index
after defaulting the infinite value. -/
theorem measurable_stoppingIndex {A : PeelingAlgorithm} {τ : Triangulation → WithTop ℕ}
    (hτ : IsStoppingTime A.filtration τ) : Measurable (fun T => (τ T).untopD 0) := by
  suffices hh : Measurable τ by exact hh.untopD 0
  apply measurable_to_countable'
  intro i
  cases i using WithTop.recTopCoe with
  | top =>
    have he : τ ⁻¹' {⊤} = (⋃ k : ℕ, {T | τ T = (k : WithTop ℕ)})ᶜ := by
      ext T
      cases hi : τ T using WithTop.recTopCoe <;> simp [hi]
    rw [he]
    exact (MeasurableSet.iUnion fun k => A.filtration.le _ _ (hτ.measurableSet_eq_le
      (le_refl k))).compl
  | coe k => exact A.filtration.le _ _ (hτ.measurableSet_eq_le (le_refl k))

private theorem measurable_at_index {β : Type*} [MeasurableSpace β]
    {F : ℕ → Triangulation → β} (hF : ∀ n, Measurable (F n))
    {I : Triangulation → ℕ} (hI : Measurable I) :
    Measurable (fun T => F (I T) T) := by
  intro S hS
  have he : (fun T => F (I T) T) ⁻¹' S =
      ⋃ n : ℕ, (I ⁻¹' {n}) ∩ (F n ⁻¹' S) := by
    ext T
    simp
  rw [he]
  exact MeasurableSet.iUnion fun n => (hI (measurableSet_singleton n)).inter (hF n hS)

private theorem measurable_countsAt (A : PeelingAlgorithm) (hA : A.IsLayers)
    {I : Triangulation → ℕ} (hI : Measurable I) :
    Measurable (fun T => ((selectedCycle A T (I T)).length,
      highCount (selectedCycle A T (I T)))) :=
  measurable_at_index (F := fun n T =>
    ((selectedCycle A T n).length, highCount (selectedCycle A T n)))
    (fun n => (measurable_selectedCount A hA n).mono (A.filtration.le n) le_rfl) hI

private theorem measurable_incrementAt (A : PeelingAlgorithm) (hA : A.IsLayers)
    {I : Triangulation → ℕ} (hI : Measurable I) :
    Measurable (fun T =>
      if 3 ≤ (selectedCycle A T (I T)).length then selectedIncrement A T (I T) else 0) :=
  measurable_at_index (F := fun n T =>
    if 3 ≤ (selectedCycle A T n).length then selectedIncrement A T n else 0)
    (fun n => (measurable_selectedIncrement_large A hA n).mono
      (A.filtration.le (n + 1)) le_rfl) hI

/-- A peeling increment allowed by the oriented kernel has absolute value at most one. -/
theorem abs_eventIncrement_le_one {m j : ℕ} (hm : 3 ≤ m) (hj : j ≤ m)
    {e : Event} (he : Admissible m e) : |eventIncrement m j e| ≤ 1 := by
  have hpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  cases e with
  | close => simp [eventIncrement]
  | grow =>
    apply (abs_grow_le (by omega) hj).trans
    exact (div_le_one hpos).mpr (by exact_mod_cast (show 1 ≤ m by omega))
  | split k =>
    apply (abs_splitIncrement_le he hj).trans
    exact (div_le_one hpos).mpr (by exact_mod_cast (show min k (m - k - 1) ≤ m by omega))

theorem highCount_le_perimeter {T : RootedMap} (c : List T.Dart) :
    highCount c ≤ c.length := by
  unfold highCount
  exact (List.count_le_length).trans_eq (List.length_map _)

theorem abs_selectedIncrement_le_one {A : PeelingAlgorithm} (hA : A.IsLayers)
    {T : Triangulation} {n : ℕ} (hm : 3 ≤ (selectedCycle A T n).length) :
    |selectedIncrement A T n| ≤ 1 := by
  rw [selectedIncrement_eq_event hA hm]
  apply abs_eventIncrement_le_one hm (highCount_le_perimeter _)
  cases hn : A.next T (A.explore T n) with
  | none => simp [selectedCycle, selectedHoleIndex, hn] at hm
  | some d =>
    obtain ⟨c, hc, hd⟩ := A.mem_hole T _ _ hn
    obtain ⟨L, R, hh⟩ := List.append_of_mem hc
    simp only [selectedEvent, hn, Option.map_some, Option.getD_some, selectedCycle_eq hh hd hn]
    have he := event_admissible hd
    cases hE : event d (after d c) <;> simp only [hE, Admissible] at he ⊢ <;> exact he

theorem abs_drift_le_one {m j : ℕ} (hm : 3 ≤ m) (hj : j ≤ m) :
    |drift m j| ≤ 1 := by
  have hg := bNew_nonneg partitionFunction (show 1 ≤ m by omega)
  have hs (k : ℕ) (hk : k ∈ Finset.range m) :=
    bSplit_nonneg partitionFunction (show 1 ≤ m by omega) (Finset.mem_range.mp hk)
  have hprob := peeling_probabilities partitionFunction (show 1 ≤ m by omega)
  simp only [ite_eq_right (by omega : m ≠ 2), add_zero] at hprob
  rw [drift]
  calc
    _ ≤ |bNew m * growIncrement m j| +
        ∑ k ∈ Finset.range m, |bSplit m k * splitIncrement m j k| :=
      (abs_add_le ..).trans (add_le_add_right (Finset.abs_sum_le_sum_abs ..) _)
    _ ≤ bNew m + ∑ k ∈ Finset.range m, bSplit m k := by
      refine add_le_add ?_ (Finset.sum_le_sum fun k hk => ?_)
      · rw [abs_mul, abs_of_nonneg hg]
        exact mul_le_of_le_one_right hg (abs_eventIncrement_le_one hm hj (e := .grow) trivial)
      · rw [abs_mul, abs_of_nonneg (hs k hk)]
        exact mul_le_of_le_one_right (hs k hk)
          (abs_eventIncrement_le_one hm hj (e := .split k) (Finset.mem_range.mp hk))
    _ = 1 := hprob

theorem secondMoment_nonneg {m : ℕ} (hm : 3 ≤ m) (j : ℕ) :
    0 ≤ secondMoment m j :=
  add_nonneg (mul_nonneg (bNew_nonneg partitionFunction (by omega)) (sq_nonneg _))
    (Finset.sum_nonneg fun _ hk =>
      mul_nonneg (bSplit_nonneg partitionFunction (by omega) (Finset.mem_range.mp hk))
        (sq_nonneg _))

private theorem integral_eq_of_shift {μ : Measure Triangulation} [IsFiniteMeasure μ]
    {X Y : Triangulation → ℝ} (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ)
    (hx : ∀ᵐ T ∂μ, |X T| ≤ 1) (hy : ∀ᵐ T ∂μ, |Y T| ≤ 1)
    (h : (∫⁻ T, ENNReal.ofReal (1 + X T) ∂μ) = ∫⁻ T, ENNReal.ofReal (1 + Y T) ∂μ) :
    (∫ T, X T ∂μ) = ∫ T, Y T ∂μ := by
  have hxi : Integrable X μ := Integrable.of_bound hX 1
    (hx.mono fun _ hT => by simpa only [Real.norm_eq_abs] using hT)
  have hyi : Integrable Y μ := Integrable.of_bound hY 1
    (hy.mono fun _ hT => by simpa only [Real.norm_eq_abs] using hT)
  have hnx : ∀ᵐ T ∂μ, 0 ≤ 1 + X T := hx.mono fun _ hT => by linarith [(abs_le.mp hT).1]
  have hny : ∀ᵐ T ∂μ, 0 ≤ 1 + Y T := hy.mono fun _ hT => by linarith [(abs_le.mp hT).1]
  have he := congrArg ENNReal.toReal h
  rw [← integral_eq_lintegral_of_nonneg_ae hnx (aestronglyMeasurable_const.add hX),
    ← integral_eq_lintegral_of_nonneg_ae hny (aestronglyMeasurable_const.add hY),
    integral_add (integrable_const 1) hxi, integral_add (integrable_const 1) hyi] at he
  exact add_left_cancel he

set_option maxHeartbeats 160000 in
/-- The signed drift and the second moment at any finite stopping time, integrated
over a stopped history which selects a cycle of perimeter at least three. -/
theorem setIntegral_selectedStep_moments (A : PeelingAlgorithm) (hA : A.IsLayers)
    (p : ℕ) (hp : 1 ≤ p) {τ : Triangulation → WithTop ℕ} (hτ : IsStoppingTime A.filtration τ)
    {B : Set Triangulation} (hB : MeasurableSet[hτ.measurableSpace] B)
    (hfinite : ∀ T ∈ B, τ T ≠ ⊤)
    (hlarge : ∀ T ∈ B, 3 ≤ (selectedCycle A T ((τ T).untopD 0)).length) :
    let I (T : Triangulation) := (τ T).untopD 0
    let m (T : Triangulation) := (selectedCycle A T (I T)).length
    let j (T : Triangulation) := highCount (selectedCycle A T (I T))
    (∫ T in B, selectedIncrement A T (I T) ∂boltzmann p) =
      (∫ T in B, drift (m T) (j T) ∂boltzmann p) ∧
    (∫ T in B, selectedIncrement A T (I T) ^ 2 ∂boltzmann p) =
      ∫ T in B, secondMoment (m T) (j T) ∂boltzmann p := by
  let := boltzmannProbability p hp
  let I (T : Triangulation) := (τ T).untopD 0
  let m (T : Triangulation) := (selectedCycle A T (I T)).length
  let j (T : Triangulation) := highCount (selectedCycle A T (I T))
  let X (T : Triangulation) := selectedIncrement A T (I T)
  let Y (T : Triangulation) := drift (m T) (j T)
  let Z (T : Triangulation) := secondMoment (m T) (j T)
  let μ := boltzmann p
  have ha := ae_restrict_mem (μ := μ) (hτ.measurableSpace_le _ hB)
  have hI : Measurable I := measurable_stoppingIndex hτ
  have hpair : Measurable (fun T => (m T, j T)) := measurable_countsAt A hA hI
  have hY : Measurable Y := by
    change Measurable ((fun z : ℕ × ℕ => drift z.1 z.2) ∘ fun T => (m T, j T))
    exact (measurable_of_countable _).comp hpair
  have hZ : Measurable Z := by
    change Measurable ((fun z : ℕ × ℕ => secondMoment z.1 z.2) ∘ fun T => (m T, j T))
    exact (measurable_of_countable _).comp hpair
  have hX : AEStronglyMeasurable X (μ.restrict B) := by
    have hg : Measurable (fun T => if 3 ≤ m T then X T else 0) :=
      measurable_incrementAt A hA hI
    have he : (fun T => if 3 ≤ m T then X T else 0) =ᵐ[μ.restrict B] X :=
      ha.mono fun T hT => by
        change (if 3 ≤ m T then X T else 0) = X T
        rw [ite_eq_left (show 3 ≤ m T from hlarge T hT)]
    exact hg.aestronglyMeasurable.congr he
  have hxa : ∀ᵐ T ∂μ.restrict B, |X T| ≤ 1 :=
    ha.mono fun T hT => abs_selectedIncrement_le_one hA (hlarge T hT)
  have hya : ∀ᵐ T ∂μ.restrict B, |Y T| ≤ 1 :=
    ha.mono fun T hT => abs_drift_le_one (hlarge T hT) (highCount_le_perimeter _)
  have hShift : (∫⁻ T in B, ENNReal.ofReal (1 + X T) ∂μ) =
      ∫⁻ T in B, ENNReal.ofReal (1 + Y T) ∂μ := by
    refine (setLIntegral_selectedStep_at_stoppingTime A hA p hτ
      (fun _ _ _ x => ENNReal.ofReal (1 + x)) hB hfinite hlarge).trans ?_
    apply lintegral_congr_ae
    exact ha.mono fun T hT =>
      heightStepMean_shift partitionFunction (hlarge T hT) (highCount_le_perimeter _)
  have hSquare : (∫⁻ T in B, ENNReal.ofReal (X T ^ 2) ∂μ) =
      ∫⁻ T in B, ENNReal.ofReal (Z T) ∂μ := by
    refine (setLIntegral_selectedStep_at_stoppingTime A hA p hτ
      (fun _ _ _ x => ENNReal.ofReal (x ^ 2)) hB hfinite hlarge).trans ?_
    exact lintegral_congr_ae (ha.mono fun T hT => heightStepMean_square partitionFunction
      (hlarge T hT))
  change (∫ T in B, X T ∂μ) = (∫ T in B, Y T ∂μ) ∧
    (∫ T in B, X T ^ 2 ∂μ) = ∫ T in B, Z T ∂μ
  constructor
  · exact integral_eq_of_shift hX hY.aestronglyMeasurable hxa hya hShift
  · have hz : ∀ᵐ T ∂μ.restrict B, 0 ≤ Z T :=
      ha.mono fun T hT => secondMoment_nonneg (hlarge T hT) (j T)
    have hsq : ∀ᵐ T ∂μ.restrict B, 0 ≤ X T ^ 2 := ae_of_all _ fun _ => sq_nonneg _
    rw [integral_eq_lintegral_of_nonneg_ae hsq (hX.pow 2),
      integral_eq_lintegral_of_nonneg_ae hz hZ.aestronglyMeasurable, hSquare]

end PlanarMapsGrowthFragmentations.Corollary18Node
