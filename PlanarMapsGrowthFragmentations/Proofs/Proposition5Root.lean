/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition5OneStep

/-!
# The finite decomposition at the root

Close, growth, and the finitely many split parameters form a disjoint almost-sure decomposition of
the Boltzmann law. This module writes the truncated expectation accordingly.
-/

@[expose] public section

open MeasureTheory Set Function
open scoped Classical ENNReal BigOperators

namespace PlanarMapsGrowthFragmentations
namespace Proposition5Root

open PeelingD2 WithHoles RootStep Counting BoltzmannProbability Triangulation
open Proposition5OneStep

/-- The finite set of possible root steps: close, grow, or split at `j < q`. -/
noncomputable def rootCase (q : ℕ) : Option (Fin (q + 1)) → Set Triangulation
  | none => closeEvent q 0
  | some i => if i.val = 0 then growEvent q 0 Set.univ
    else splitEvent q 0 (i.val - 1) Set.univ Set.univ

private lemma root_getElem_zero (T : Triangulation) : T.boundary[0]? = some T.root := by
  rw [boundary_eq_root_cons]
  rfl

private lemma root_event_close {q : ℕ} {U : Triangulation} (h : U ∈ closeEvent q 0) :
    event U.root (after U.root U.boundary) = .close := by
  obtain ⟨_, d, hd, he⟩ := h
  rw [root_getElem_zero] at hd
  obtain rfl := Option.some.inj hd
  exact he

private lemma root_event_grow {q : ℕ} {U : Triangulation}
    (h : U ∈ growEvent q 0 Set.univ) : event U.root (after U.root U.boundary) = .grow := by
  obtain ⟨_, _, _, hAt⟩ := h
  exact (growsAt_zero_iff.mp hAt).1

private lemma root_event_split {q j : ℕ} {U : Triangulation}
    (h : U ∈ splitEvent q 0 j Set.univ Set.univ) :
    event U.root (after U.root U.boundary) = .split j := by
  obtain ⟨_, _, _, _, _, hAt⟩ := h
  exact (splitsAt_zero_iff.mp hAt).1

private lemma rootCase_event {q : ℕ} {z : Option (Fin (q + 1))} {U : Triangulation}
    (h : U ∈ rootCase q z) : event U.root (after U.root U.boundary) =
      match z with
      | none => .close
      | some i => if i.val = 0 then .grow else .split (i.val - 1) := by
  cases z with
  | none => exact root_event_close h
  | some i =>
      by_cases hi : i.val = 0
      · simp only [rootCase, hi, ↓reduceIte] at h ⊢
        exact root_event_grow h
      · simp only [rootCase, hi, ↓reduceIte] at h ⊢
        exact root_event_split h

private lemma rootCase_disjoint {q : ℕ} : Pairwise (Disjoint on rootCase q) := by
  intro z w hzw
  apply Set.disjoint_left.mpr
  intro U hz hw
  have hez := rootCase_event hz
  have hew := rootCase_event hw
  cases z with
  | none =>
      cases w with
      | none => exact hzw rfl
      | some j =>
          by_cases hj : j.val = 0 <;> simp only [hj, ↓reduceIte] at hew <;>
            rw [hez] at hew <;> cases hew
  | some i =>
      cases w with
      | none =>
          by_cases hi : i.val = 0 <;> simp only [hi, ↓reduceIte] at hez <;>
            rw [hez] at hew <;> cases hew
      | some j =>
          by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
          · apply hzw
            congr 2
            exact Fin.ext (hi.trans hj.symm)
          · simp only [hi, hj, ↓reduceIte] at hez hew
            rw [hez] at hew
            cases hew
          · simp only [hi, hj, ↓reduceIte] at hez hew
            rw [hez] at hew
            cases hew
          · simp only [hi, hj, ↓reduceIte] at hez hew
            rw [hez] at hew
            obtain hval := Event.split.inj hew
            apply hzw
            congr 2
            apply Fin.ext
            omega

private lemma rootCase_nullMeasurable (q : ℕ) (hq : 1 ≤ q) (z : Option (Fin (q + 1))) :
    NullMeasurableSet (rootCase q z) (boltzmann q) := by
  cases z with
  | none =>
      rw [rootCase, closeEvent_eq q 0 (by omega)]
      split_ifs with hq2
      · have hfin : Finite singleEdge.Dart := by change Finite Bool; infer_instance
        exact (measurableSet_isoClass _ hfin).nullMeasurableSet
      · exact MeasurableSet.empty.nullMeasurableSet
  | some i =>
      by_cases hi : i.val = 0
      · simp only [rootCase, hi, ↓reduceIte]
        exact Proposition3Finite.nullMeasurableSet_of_iso q _ (fun {_ _} h hU =>
          Proposition5OneStep.growEvent_iso h hU)
      · simp only [rootCase, hi, ↓reduceIte]
        exact Proposition3Finite.nullMeasurableSet_of_iso q _ (fun {_ _} h hU =>
          Proposition5OneStep.splitEvent_iso h hU)

private lemma rootCase_union (q : ℕ) :
    Set.univ =ᵐ[boltzmann q] ⋃ z, rootCase q z := by
  filter_upwards [ae_finite_perimeter q] with U hU
  apply propext
  simp only [Set.mem_univ, true_iff]
  let : Finite U.Dart := hU.1
  cases he : event U.root (after U.root U.boundary) with
  | close =>
      apply Set.mem_iUnion.mpr
      refine ⟨none, hU.2, U.root, root_getElem_zero U, he⟩
  | grow =>
      obtain ⟨t, ft, dt, hp, hper, hn, hi⟩ := decompose_grow U he
      have hTo : GrowsTo U t := growsTo_of_iso_insert hp hi
      apply Set.mem_iUnion.mpr
      refine ⟨some ⟨0, by omega⟩, ?_⟩
      change U ∈ growEvent q 0 Set.univ
      exact ⟨hU.2, t, Set.mem_univ _, growsAt_zero_iff.mpr hTo⟩
  | split j =>
      obtain ⟨s, t, fs, ft, ds, dt, hps, hpt, hn, hi⟩ := decompose_split U he
      have hTo : SplitsTo U (s.perimeter - 1) s t := splitsTo_of_iso_split hi
      have hej := hTo.1
      rw [he] at hej
      obtain hjs : j = s.perimeter - 1 := Event.split.inj hej
      rw [← hjs] at hTo
      have hj : j < q := by
        have hj' := event_split_lt he
        simp only [List.length_cons] at hj'
        have hlen := after_root_length U
        rw [hU.2] at hlen
        omega
      apply Set.mem_iUnion.mpr
      refine ⟨some ⟨j + 1, by omega⟩, ?_⟩
      change U ∈ splitEvent q 0 j Set.univ Set.univ
      exact ⟨hU.2, s, Set.mem_univ _, t, Set.mem_univ _, splitsAt_zero_iff.mpr hTo⟩

/-- The close component contributes zero to every truncated expectation. -/
theorem integral_close (q N : ℕ) (hq : 1 ≤ q) :
    ∫⁻ U in closeEvent q 0, (truncatedInner q N U : ℝ≥0∞) ∂boltzmann q = 0 := by
  rw [lintegral_congr_ae (g := fun _ => 0) ?_]
  · simp
  · filter_upwards [ae_restrict_of_ae (ae_finite_perimeter q),
      ae_restrict_mem₀ (rootCase_nullMeasurable q hq none)] with U hU hclose
    have he := root_event_close hclose
    have hv := innerVertices_of_close he
    simp [truncatedInner, canonicalInner, hU.1, hU.2, hv]

/-- The truncated mean is the sum of the growth and split components. -/
theorem integral_root_partition (q N : ℕ) (hq : 1 ≤ q) :
    (∫⁻ U, (truncatedInner q N U : ℝ≥0∞) ∂boltzmann q) =
      (∫⁻ U in growEvent q 0 Set.univ, (truncatedInner q N U : ℝ≥0∞) ∂boltzmann q) +
        ∑ j : Fin q, ∫⁻ U in splitEvent q 0 j Set.univ Set.univ,
          (truncatedInner q N U : ℝ≥0∞) ∂boltzmann q := by
  calc
    _ = ∫⁻ U in Set.univ, (truncatedInner q N U : ℝ≥0∞) ∂boltzmann q := by
      rw [Measure.restrict_univ]
    _ = ∫⁻ U in ⋃ z, rootCase q z, (truncatedInner q N U : ℝ≥0∞) ∂boltzmann q :=
      congrArg (fun ν : Measure Triangulation =>
        ∫⁻ U, (truncatedInner q N U : ℝ≥0∞) ∂ν) (Measure.restrict_congr_set (rootCase_union q))
    _ = ∑' z, ∫⁻ U in rootCase q z, (truncatedInner q N U : ℝ≥0∞) ∂boltzmann q :=
      lintegral_iUnion₀ (rootCase_nullMeasurable q hq) rootCase_disjoint.aedisjoint _
    _ = _ := by
      rw [tsum_fintype, Fintype.sum_option]
      change (∫⁻ U in closeEvent q 0, (truncatedInner q N U : ℝ≥0∞) ∂boltzmann q) + _ = _
      rw [integral_close q N hq, zero_add]
      simpa only [rootCase, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero,
        Nat.add_sub_cancel] using Fin.sum_univ_succ (fun i =>
          ∫⁻ U in rootCase q (some i), (truncatedInner q N U : ℝ≥0∞) ∂boltzmann q)


lemma iSup_min_cast (a : ℕ) : (⨆ N : ℕ, ((min a N : ℕ) : ℝ≥0∞)) = a := by
  apply le_antisymm
  · exact iSup_le fun N => by exact_mod_cast min_le_left a N
  · exact le_iSup_of_le a (by simp)

private lemma integral_uncut_grow (q : ℕ) (hq : 1 ≤ q) :
    ∫⁻ U in growEvent q 0 Set.univ, (canonicalInner q U : ℝ≥0∞) ∂boltzmann q =
      ENNReal.ofReal (bNew q) *
        ∫⁻ t, (canonicalInner (q + 1) t + 1 : ℝ≥0∞) ∂boltzmann (q + 1) := by
  let μ := (boltzmann q).restrict (growEvent q 0 Set.univ)
  let ν := boltzmann (q + 1)
  have hm (N : ℕ) : Measurable (fun U => (truncatedInner q N U : ℝ≥0∞)) :=
    measurable_from_nat.comp (measurable_truncatedInner q N)
  have hs (N : ℕ) : Measurable (fun t => (shiftedTruncated (q + 1) N t : ℝ≥0∞)) :=
    measurable_from_nat.comp (measurable_shiftedTruncated (q + 1) N)
  have hmono : Monotone (fun N U => (truncatedInner q N U : ℝ≥0∞)) := by
    intro N M h U
    change ((min (canonicalInner q U) N : ℕ) : ℝ≥0∞) ≤ ((min (canonicalInner q U) M : ℕ) : ℝ≥0∞)
    exact_mod_cast min_le_min_left (canonicalInner q U) h
  have hs_mono : Monotone (fun N t => (shiftedTruncated (q + 1) N t : ℝ≥0∞)) := by
    intro N M h t
    change ((min (canonicalInner (q + 1) t + 1) N : ℕ) : ℝ≥0∞) ≤
      ((min (canonicalInner (q + 1) t + 1) M : ℕ) : ℝ≥0∞)
    exact_mod_cast min_le_min_left (canonicalInner (q + 1) t + 1) h
  calc
    _ = ∫⁻ U in growEvent q 0 Set.univ, ⨆ N,
        (truncatedInner q N U : ℝ≥0∞) ∂boltzmann q := by
      apply lintegral_congr
      intro U
      exact (iSup_min_cast (canonicalInner q U)).symm
    _ = ⨆ N, ∫⁻ U in growEvent q 0 Set.univ, (truncatedInner q N U : ℝ≥0∞) ∂boltzmann q :=
      lintegral_iSup hm hmono
    _ = ⨆ N, ENNReal.ofReal (bNew q) *
        ∫⁻ t, (shiftedTruncated (q + 1) N t : ℝ≥0∞) ∂boltzmann (q + 1) :=
      iSup_congr fun N => integral_grow q N hq
    _ = ENNReal.ofReal (bNew q) * ⨆ N,
        ∫⁻ t, (shiftedTruncated (q + 1) N t : ℝ≥0∞) ∂boltzmann (q + 1) :=
      (ENNReal.mul_iSup _ _).symm
    _ = _ := by
      congr 1
      calc
        _ = ∫⁻ t, ⨆ N, (shiftedTruncated (q + 1) N t : ℝ≥0∞) ∂boltzmann (q + 1) :=
          (lintegral_iSup hs hs_mono).symm
        _ = _ := by
          apply lintegral_congr
          intro t
          simpa only [shiftedTruncated, Nat.cast_add, Nat.cast_one] using
            (iSup_min_cast (canonicalInner (q + 1) t + 1))

private lemma integral_uncut_split (q j : ℕ) (hj : j < q) :
    ∫⁻ U in splitEvent q 0 j Set.univ Set.univ, (canonicalInner q U : ℝ≥0∞) ∂boltzmann q =
      ENNReal.ofReal (bSplit q j) * ∫⁻ z,
        (canonicalInner (j + 1) z.1 + canonicalInner (q - j) z.2 : ℝ≥0∞) ∂
          (boltzmann (j + 1)).prod (boltzmann (q - j)) := by
  have hm (N : ℕ) : Measurable (fun U => (truncatedInner q N U : ℝ≥0∞)) :=
    measurable_from_nat.comp (measurable_truncatedInner q N)
  have hs (N : ℕ) : Measurable (fun z =>
      (splitTruncated (j + 1) (q - j) N z : ℝ≥0∞)) :=
    measurable_from_nat.comp (measurable_splitTruncated (j + 1) (q - j) N)
  have hmono : Monotone (fun N U => (truncatedInner q N U : ℝ≥0∞)) := by
    intro N M h U
    change ((min (canonicalInner q U) N : ℕ) : ℝ≥0∞) ≤ ((min (canonicalInner q U) M : ℕ) : ℝ≥0∞)
    exact_mod_cast min_le_min_left (canonicalInner q U) h
  have hs_mono : Monotone (fun N z =>
      (splitTruncated (j + 1) (q - j) N z : ℝ≥0∞)) := by
    intro N M h z
    change ((min (canonicalInner (j + 1) z.1 + canonicalInner (q - j) z.2) N : ℕ) :
      ℝ≥0∞) ≤ ((min (canonicalInner (j + 1) z.1 + canonicalInner (q - j) z.2) M : ℕ) : ℝ≥0∞)
    exact_mod_cast min_le_min_left
      (canonicalInner (j + 1) z.1 + canonicalInner (q - j) z.2) h
  calc
    _ = ∫⁻ U in splitEvent q 0 j Set.univ Set.univ, ⨆ N,
        (truncatedInner q N U : ℝ≥0∞) ∂boltzmann q := by
      apply lintegral_congr
      intro U
      exact (iSup_min_cast (canonicalInner q U)).symm
    _ = ⨆ N, ∫⁻ U in splitEvent q 0 j Set.univ Set.univ,
        (truncatedInner q N U : ℝ≥0∞) ∂boltzmann q :=
      lintegral_iSup hm hmono
    _ = ⨆ N, ENNReal.ofReal (bSplit q j) *
        ∫⁻ z, (splitTruncated (j + 1) (q - j) N z : ℝ≥0∞) ∂
          (boltzmann (j + 1)).prod (boltzmann (q - j)) :=
      iSup_congr fun N => integral_split q j N hj
    _ = ENNReal.ofReal (bSplit q j) * ⨆ N,
        ∫⁻ z, (splitTruncated (j + 1) (q - j) N z : ℝ≥0∞) ∂
          (boltzmann (j + 1)).prod (boltzmann (q - j)) :=
      (ENNReal.mul_iSup _ _).symm
    _ = _ := by
      congr 1
      calc
        _ = ∫⁻ z, ⨆ N, (splitTruncated (j + 1) (q - j) N z : ℝ≥0∞) ∂
            (boltzmann (j + 1)).prod (boltzmann (q - j)) :=
          (lintegral_iSup hs hs_mono).symm
        _ = _ := by
          apply lintegral_congr
          intro z
          simpa only [splitTruncated, Nat.cast_add] using (iSup_min_cast
            (canonicalInner (j + 1) z.1 + canonicalInner (q - j) z.2))

/-- The root decomposition holds for every nonnegative observable. -/
theorem integral_root_partition_general (q : ℕ) (hq : 1 ≤ q) (f : Triangulation → ℝ≥0∞) :
    (∫⁻ U, f U ∂boltzmann q) =
      (∫⁻ U in closeEvent q 0, f U ∂boltzmann q) +
      (∫⁻ U in growEvent q 0 Set.univ, f U ∂boltzmann q) +
        ∑ j : Fin q, ∫⁻ U in splitEvent q 0 j Set.univ Set.univ, f U ∂boltzmann q := by
  calc
    _ = ∫⁻ U in Set.univ, f U ∂boltzmann q := by rw [Measure.restrict_univ]
    _ = ∫⁻ U in ⋃ z, rootCase q z, f U ∂boltzmann q :=
      congrArg (fun ν : Measure Triangulation => ∫⁻ U, f U ∂ν)
        (Measure.restrict_congr_set (rootCase_union q))
    _ = ∑' z, ∫⁻ U in rootCase q z, f U ∂boltzmann q :=
      lintegral_iUnion₀ (rootCase_nullMeasurable q hq) rootCase_disjoint.aedisjoint _
    _ = _ := by
      rw [tsum_fintype, Fintype.sum_option]
      change (∫⁻ U in closeEvent q 0, f U ∂boltzmann q) + _ = _
      rw [add_assoc]
      apply congrArg ((∫⁻ U in closeEvent q 0, f U ∂boltzmann q) + ·)
      simpa only [rootCase, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero,
        Nat.add_sub_cancel] using Fin.sum_univ_succ (fun i =>
          ∫⁻ U in rootCase q (some i), f U ∂boltzmann q)

private lemma integral_close_uncut (q : ℕ) (hq : 1 ≤ q) :
    ∫⁻ U in closeEvent q 0, (canonicalInner q U : ℝ≥0∞) ∂boltzmann q = 0 := by
  rw [lintegral_congr_ae (g := fun _ => 0) ?_]
  · simp
  · filter_upwards [ae_restrict_of_ae (ae_finite_perimeter q),
      ae_restrict_mem₀ (rootCase_nullMeasurable q hq none)] with U hU hclose
    have hv := innerVertices_of_close (root_event_close hclose)
    simp [canonicalInner, hU.1, hU.2, hv]

/-- The raw mean satisfies the exact one-step branching recurrence. -/
theorem integral_uncut_recurrence (q : ℕ) (hq : 1 ≤ q) :
    (∫⁻ U, (canonicalInner q U : ℝ≥0∞) ∂boltzmann q) =
      ENNReal.ofReal (bNew q) *
          (1 + ∫⁻ U, (canonicalInner (q + 1) U : ℝ≥0∞) ∂boltzmann (q + 1)) +
        ∑ j ∈ Finset.range q, ENNReal.ofReal (bSplit q j) *
          ((∫⁻ U, (canonicalInner (j + 1) U : ℝ≥0∞) ∂boltzmann (j + 1)) +
            ∫⁻ U, (canonicalInner (q - j) U : ℝ≥0∞) ∂boltzmann (q - j)) := by
  rw [integral_root_partition_general q hq, integral_close_uncut q hq, zero_add,
    integral_uncut_grow q hq]
  have hgrow : ENNReal.ofReal (bNew q) *
        (∫⁻ U, ((canonicalInner (q + 1) U : ℝ≥0∞) + 1) ∂boltzmann (q + 1)) =
      ENNReal.ofReal (bNew q) *
        (1 + ∫⁻ U, (canonicalInner (q + 1) U : ℝ≥0∞) ∂boltzmann (q + 1)) := by
    let := boltzmannProbability (q + 1) (by omega)
    have hG : Measurable (fun U : Triangulation => (canonicalInner (q + 1) U : ℝ≥0∞)) :=
      measurable_from_nat.comp (measurable_canonicalInner (q + 1))
    rw [lintegral_add_left hG]
    simp [add_comm]
  rw [hgrow]
  calc
    _ = ENNReal.ofReal (bNew q) *
          (1 + ∫⁻ U, (canonicalInner (q + 1) U : ℝ≥0∞) ∂boltzmann (q + 1)) +
        ∑ j : Fin q, ENNReal.ofReal (bSplit q j) *
          ((∫⁻ U, (canonicalInner (j + 1) U : ℝ≥0∞) ∂boltzmann (j + 1)) +
            ∫⁻ U, (canonicalInner (q - j) U : ℝ≥0∞) ∂boltzmann (q - j)) := by
      apply congrArg (ENNReal.ofReal (bNew q) *
        (1 + ∫⁻ U, (canonicalInner (q + 1) U : ℝ≥0∞) ∂boltzmann (q + 1)) + ·)
      apply Finset.sum_congr rfl
      intro j hj
      rw [integral_uncut_split q j j.isLt]
      let := boltzmannProbability (j + 1) (by omega)
      let := boltzmannProbability (q - j) (by omega)
      have hA : Measurable (fun z : Triangulation × Triangulation =>
          (canonicalInner (j + 1) z.1 : ℝ≥0∞)) :=
        measurable_from_nat.comp ((measurable_canonicalInner (j + 1)).comp measurable_fst)
      have hB : Measurable (fun z : Triangulation × Triangulation =>
          (canonicalInner (q - j) z.2 : ℝ≥0∞)) :=
        measurable_from_nat.comp ((measurable_canonicalInner (q - j)).comp measurable_snd)
      rw [lintegral_add_left hA, lintegral_prod _ hA.aemeasurable,
        lintegral_prod _ hB.aemeasurable]
      simp only [lintegral_const, measure_univ, mul_one]
    _ = _ := by
      rw [Finset.sum_fin_eq_sum_range, mul_add, mul_one, add_assoc, ← add_assoc]
      apply congrArg (ENNReal.ofReal (bNew q) + ENNReal.ofReal (bNew q) *
        (∫⁻ U, (canonicalInner (q + 1) U : ℝ≥0∞) ∂boltzmann (q + 1)) + ·)
      apply Finset.sum_congr rfl
      intro i hi
      simp [Finset.mem_range.mp hi]

end Proposition5Root
end PlanarMapsGrowthFragmentations
