/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.Lemma25Ascent
public import PlanarMapsGrowthFragmentations.StageB.Lemma25StatefulTermination

/-!
# Descent to the final hitting band
-/

@[expose] public section

open MeasureTheory Set
open scoped Classical ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

open PeelingD2 WithHoles StatefulPeeling Proposition3Finite

/-- On completion of the daughter, a continuing larger hole starts the descent. -/
def DescentAt (p : ℕ) (T : Triangulation) (n : ℕ) : Prop :=
  p ^ 2 ≤ (phaseRun p T n).1.innerVertices ∧
  ∃ i z, p < z ∧ (phasePerimeters p T n)[i]? = some z ∧
    ((phaseRun p T n).2 = .descend i ∨ ∃ j, (phaseRun p T n).2 = .revealDaughter j 0 i)

/-- The policy has enough revealed volume and is in range for the final hit. -/
def HittingBandAt (p : ℕ) (T : Triangulation) (n : ℕ) : Prop :=
  ∃ z, p ≤ 2 * z ∧ z ≤ p ∧ AscentAt p T n z

theorem HittingBandAt.congr {p n : ℕ} {T U : Triangulation} [Finite T.Dart]
    (hs : ActualHistory p T n) (h : (largeHolePolicy p).SameHistory T U n)
    (ht : HittingBandAt p T n) : HittingBandAt p U n := by
  obtain ⟨hm, hq, hv⟩ := phase_history_data hs h
  obtain ⟨z, hl, hh, hvol, i, hi, hsource⟩ := ht
  exact ⟨z, hl, hh, hv ▸ hvol, i, hq ▸ hi, hm ▸ hsource⟩

private theorem descent_advances {p n : ℕ} {T : Triangulation} (hp : 16 ≤ p)
    (hs : ActualHistory p T n) (h : DescentAt p T n) :
    ((largeHolePolicy p).selected (phaseRun p T n).1 (phaseRun p T n).2).isSome ∧
      ActualHistory p T (n + 1) ∧ (DescentAt p T (n + 1) ∨ HittingBandAt p T (n + 1)) := by
  obtain ⟨hv, i, z, hz, hq, hm⟩ := h
  have hr : phaseAt p T n = .descend i := by
    unfold phaseAt
    rcases hm with he | ⟨j, he⟩ <;> rw [he] <;>
      simp [resolveLargeHoleStage, followDecision, hq, hz.ne', Nat.not_lt_of_ge hz.le]
  have hc : largeHoleChoice p (phaseRun p T n).2 (phasePerimeters p T n) = some (i, 0) := by
    unfold largeHoleChoice
    rw [show resolveLargeHoleStage p (phasePerimeters p T n) (phaseRun p T n).2 =
      .descend i from hr]
  have hi : i < (phaseRun p T n).1.holes.length := by
    simpa only [phasePerimeters, List.length_map] using (List.getElem?_eq_some_iff.mp hq).choose
  have hz' : (phaseRun p T n).1.holes[i].length = z := by
    change ((phaseRun p T n).1.holes.map List.length)[i]? = some z at hq
    simpa only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
      Option.some.injEq] using hq
  obtain ⟨e, hs', ha, hnext, hm', hv'⟩ := phase_step hs hi hc
  change Admissible _ e at ha
  rw [hz'] at ha hnext
  refine ⟨hs' n (by omega), hs', ?_⟩
  have ht : ((phasePerimeters p T n).take i).length = i := by
    apply List.length_take_of_le
    simpa only [phasePerimeters, List.length_map] using hi.le
  have hupdate : (phaseRun p T (n + 1)).2 =
      match e with
      | .close => .failure
      | .grow => .descend i
      | .split k => .descend (largestChildIndex i z k) := by
    have hr' : resolveLargeHoleStage p (phasePerimeters p T n) (phaseRun p T n).2 =
        .descend i := hr
    cases e <;> simp only [hm', largeHoleUpdate, hr', hq, Option.getD_some]
  have hclassify {j b : ℕ} (hj : (phasePerimeters p T (n + 1))[j]? = some b)
      (hmj : (phaseRun p T (n + 1)).2 = .descend j) (hb : p ≤ 2 * b) :
      DescentAt p T (n + 1) ∨ HittingBandAt p T (n + 1) := by
    by_cases h : p < b
    · exact Or.inl ⟨hv.trans hv', j, b, h, hj, Or.inl hmj⟩
    · exact Or.inr ⟨b, hb, by omega, hv.trans hv', j, hj, Or.inr (Or.inl hmj)⟩
  cases e with
  | close =>
    change z = 2 at ha
    omega
  | grow =>
    apply hclassify (b := z + 1) _ hupdate (by omega)
    rw [hnext]
    simpa only [ht, replacementPerimeters] using splice_get_first ((phasePerimeters p T n).take i)
      ((phasePerimeters p T n).drop (i + 1)) (z + 1) []
  | split k =>
    have hm'' : (phaseRun p T (n + 1)).2 = .descend (largestChildIndex i z k) := hupdate
    by_cases hle : z - k ≤ k + 1
    · rw [largestChildIndex, ite_eq_left hle] at hm''
      apply hclassify (b := k + 1) _ hm'' (by omega)
      rw [hnext]
      simpa only [ht, replacementPerimeters] using splice_get_first ((phasePerimeters p T n).take i)
        ((phasePerimeters p T n).drop (i + 1)) (k + 1) [z - k]
    · rw [largestChildIndex, ite_eq_right hle] at hm''
      apply hclassify (b := z - k) _ hm'' (by omega)
      rw [hnext]
      simpa only [ht, replacementPerimeters] using
        splice_get_second ((phasePerimeters p T n).take i)
          ((phasePerimeters p T n).drop (i + 1)) (k + 1) (z - k)

/-- On every finite map the continuing descent reaches the hitting band. -/
theorem descent_reaches_band {p n : ℕ} {T : Triangulation} [Finite T.Dart] (hp : 16 ≤ p)
    (hs : ActualHistory p T n) (h : DescentAt p T n) :
    ∃ k ≥ n, ActualHistory p T k ∧ HittingBandAt p T k := by
  by_contra! hno
  have hstay (j : ℕ) : ActualHistory p T (n + j) ∧ DescentAt p T (n + j) := by
    induction j with
    | zero => exact ⟨hs, h⟩
    | succ j ih =>
      have H := descent_advances hp ih.1 ih.2
      exact ⟨H.2.1, H.2.2.resolve_right (hno _ (by omega) H.2.1)⟩
  obtain ⟨k, hk, hstop⟩ := stateful_exists_stop_after (largeHolePolicy p) T n
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have H := (descent_advances hp (hstay j).1 (hstay j).2).1
  change ((largeHolePolicy p).selected ((largeHolePolicy p).run T (n + j)).1
    ((largeHolePolicy p).run T (n + j)).2).isSome = true at H
  rw [hstop] at H
  contradiction

/-- A descent history retains the same uniform lower bound as the final hit. -/
theorem descent_history_success :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : ℕ, 16 ≤ p → ∀ T n, Finite T.Dart →
      T.perimeter = 1 → ActualHistory p T n → DescentAt p T n →
      boltzmann 1 (finiteMonogonHistory (largeHolePolicy p) T n) * ENNReal.ofReal ε ≤
        boltzmann 1 (finiteMonogonHistory (largeHolePolicy p) T n ∩
          (stagedSuccessPiece p).event) := by
  obtain ⟨ε, hε, hhit⟩ := ascent_history_success
  refine ⟨ε, hε, fun p hp T n hf hper hs hd => ?_⟩
  let P := largeHolePolicy p
  let S := finiteMonogonHistory P T n
  let good U k := P.SameHistory T U n ∧ n ≤ k ∧ ActualHistory p U k ∧ HittingBandAt p U k
  let : Finite T.Dart := hf
  have hm := (measurableSet_finiteMonogonHistory P T n).inter
    (stagedSuccessPiece p).measurable_event
  apply history_first_lower P (ENNReal.ofReal ε) hm good
  · intro U hU hfu _
    let : Finite U.Dart := hfu
    have hu := history_steps P hs hU.2.2
    have ⟨hmem, hq, hv⟩ := phase_history_data hs hU.2.2
    obtain ⟨hvol, i, z, hz, hi, hraw⟩ := hd
    have hdu : DescentAt p U n := ⟨hv ▸ hvol, i, z, hz, hq ▸ hi, hmem ▸ hraw⟩
    obtain ⟨k, hk, hks, hkb⟩ := descent_reaches_band hp hu hdu
    exact ⟨k, hU.2.2, hk, hks, hkb⟩
  · intro U V k hfu _ huv hU
    let : Finite U.Dart := hfu
    exact ⟨history_trans P hU.1 (history_of_le P huv hU.2.1),
      hU.2.1, history_steps P hU.2.2.1 huv, hU.2.2.2.congr hU.2.2.1 huv⟩
  · intro U k hfu hpu hU
    have hsub : finiteMonogonHistory P U k ⊆ S := by
      intro V hV
      exact ⟨hV.1, hV.2.1, history_trans P hU.1 (history_of_le P hV.2.2 hU.2.1)⟩
    obtain ⟨z, hl, hh, ha⟩ := hU.2.2.2
    refine (hhit p hp U k z hfu hpu hU.2.2.1 ha hl hh).trans (measure_mono ?_)
    exact fun V hV => ⟨hV.1, hsub hV.1, hV.2⟩

end Lemma25Node
end PlanarMapsGrowthFragmentations
