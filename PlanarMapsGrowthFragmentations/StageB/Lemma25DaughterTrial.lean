/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.Lemma25DaughterCompletion

/-!
# Transferring the daughter trial to the staged policy
-/

@[expose] public section

open MeasureTheory Set
open scoped Classical ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

open PeelingD2 WithHoles StatefulPeeling Proposition3Finite

/-- A trial starts at the end of the freeze or continues at the larger child. -/
def DaughterTrialAt (p : ℕ) (T : Triangulation) (n b : ℕ) : Prop :=
  ∃ i, (phasePerimeters p T n)[i]? = some b ∧
    ((phaseRun p T n).2 = .seekDaughter i ∨ phaseAt p T n = .seekDaughter i)

private theorem daughter_resolve {p n i b : ℕ} {T : Triangulation}
    (hq : (phasePerimeters p T n)[i]? = some b)
    (hs : (phaseRun p T n).2 = .seekDaughter i ∨ phaseAt p T n = .seekDaughter i)
    (hb : (daughterLargest p).live b) : phaseAt p T n = .seekDaughter i := by
  change 18 * p < b ∧ b < 46 * p at hb
  rcases hs with hs | hs
  · simp [phaseAt, hs, resolveLargeHoleStage, hq, hb]
  · exact hs

private theorem daughter_split {p z l i : ℕ} {q : List ℕ} {s : LargeHoleStage}
    (hr : resolveLargeHoleStage p q s = .seekDaughter i)
    (hq : q[i]? = some z) (hl : l + 1 < z - l) (flip : Bool) :
    largeHoleUpdate p s q (i, 0) (trialOrientation z l flip) =
      let j := if flip then i else i + 1
      let k := if flip then i + 1 else i
      if p + 1 ≤ l + 1 ∧ l + 1 ≤ 2 * p + 1 then .revealDaughter k 1 j
      else if l + 1 ≤ p then .seekDaughter j else .failure := by
  have hc : z - 1 - l + 1 = z - l := by omega
  have hd : z - (z - 1 - l) = l + 1 := by omega
  cases flip
  · simp [largeHoleUpdate, hr, hq, trialOrientation, largestChildIndex, min_eq_left hl.le,
      show ¬ z - l ≤ l + 1 by omega]
  · simp [largeHoleUpdate, hr, hq, trialOrientation, largestChildIndex, hc, hd, hl.le]

private theorem daughter_split_perimeters (L R : List ℕ) {z l : ℕ}
    (hl : l + 1 < z - l) (flip : Bool) :
    let q := L ++ replacementPerimeters z (trialOrientation z l flip) ++ R
    q[if flip then L.length else L.length + 1]? = some (z - l) ∧
      q[if flip then L.length + 1 else L.length]? = some (l + 1) := by
  cases flip
  · exact ⟨splice_get_second L R (l + 1) (z - l), splice_get_first L R (l + 1) [z - l]⟩
  · have hc : z - 1 - l + 1 = z - l := by omega
    have hd : z - (z - 1 - l) = l + 1 := by omega
    simp only [trialOrientation, ite_true, replacementPerimeters, hc, hd]
    exact ⟨splice_get_first L R (z - l) [l + 1], splice_get_second L R (z - l) (l + 1)⟩

/-- At the daughter trial entrance the staged success probability has a uniform
lower bound conditional on the exposed history. -/
theorem daughter_trial_history_success :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, 16 ≤ p → ∀ T n, Finite T.Dart →
      T.perimeter = 1 → ActualHistory p T n → DaughterTrialAt p T n (32 * p) →
      boltzmann 1 (finiteMonogonHistory (largeHolePolicy p) T n) * ENNReal.ofReal c ≤
        boltzmann 1 (finiteMonogonHistory (largeHolePolicy p) T n ∩
          (stagedSuccessPiece p).event) := by
  obtain ⟨ε, hε, hweight⟩ := daughterLargest_success
  obtain ⟨γ, hγ, hcomplete⟩ := daughter_history_success
  refine ⟨ε * γ, mul_pos hε hγ, fun p hp T n hf ht hs hg => ?_⟩
  let P := largeHolePolicy p
  let Q := daughterLargest p
  let A U j b := ActualHistory p U j ∧ DaughterTrialAt p U j b
  obtain ⟨N, hN⟩ := hweight p (by omega)
  rw [ENNReal.ofReal_mul hε.le]
  have hmass := mul_le_mul_right
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal hN) (ENNReal.ofReal γ))
    (boltzmann 1 (finiteMonogonHistory P T n))
  refine hmass.trans (history_trial_lower P Q A (stagedSuccessPiece p).measurable_event
    (ENNReal.ofReal γ) ?_ ?_ ?_ ?_ N T n (32 * p) hf ht hs ⟨hs, hg⟩)
  · intro b h
    change 18 * p < b ∧ b < 46 * p at h
    change 1 ≤ b ∧ Disjoint (Finset.range p) (Finset.Ico p (2 * p + 1)) ∧
      ∀ k ∈ Finset.range p ∪ Finset.Ico p (2 * p + 1), k + 1 < b - k
    simp only [Finset.disjoint_left, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    exact ⟨by omega, fun _ _ _ => by omega, fun k hk => by omega⟩
  · intro U j b _ _ hA hLive
    obtain ⟨i, hq, hstage⟩ := hA.2
    obtain ⟨hi, hib⟩ := phase_index hq
    have hres := daughter_resolve hq hstage hLive
    refine ⟨⟨i, hi⟩, hib, ?_⟩
    change largeHoleChoice p (phaseRun p U j).2 (phasePerimeters p U j) = _
    simp [largeHoleChoice, phaseAt] at hres ⊢
    rw [hres]
  · intro _ _ _ _ _ _ _ h
    exact False.elim h
  · intro U j b hfu _ hA hLive L R c i k hk hi hchoose hh hn hz V hV e hnext
    let : Finite U.Dart := hfu
    obtain ⟨a, hq, hstage⟩ := hA.2
    have hres : resolveLargeHoleStage p (phasePerimeters p U j) (phaseRun p U j).2 =
        .seekDaughter a := daughter_resolve hq hstage hLive
    have hpos : i = a ∧ k = 0 := by
      have hh' : largeHoleChoice p (phaseRun p U j).2 (phasePerimeters p U j) =
          some (i, k) := hchoose
      simp only [largeHoleChoice, hres, Option.some.injEq, Prod.mk.injEq] at hh'
      exact ⟨hh'.1.symm, hh'.2.symm⟩
    obtain ⟨heq, hk0⟩ := hpos
    subst a
    subst k
    obtain ⟨hmem, _⟩ := phase_forced_step (e := e) hA.1 hV.2.2 hk hi hchoose hh hn
      (by rw [hz]; exact hnext)
    have hVs : ActualHistory p V (j + 1) := by
      have hs' := history_steps P hA.1 hV.2.2
      have hdat := phase_history_data hA.1 hV.2.2
      obtain ⟨f, hf'⟩ := hV.2.2 j le_rfl
      intro m hm
      by_cases hm' : m < j
      · exact hs' m hm'
      · have hmj : m = j := by omega
        subst m
        change (P.selected (P.run V j).1 (phaseRun p V j).2).isSome = true
        rw [← hdat.1, P.selected_iso hf', Option.isSome_map]
        exact congrArg Option.isSome hn
    have hlen : (L.map List.length).length = i := (List.length_map _).trans hi.symm
    change phasePerimeters p V (j + 1) = _ at hnext
    change 18 * p < b ∧ b < 46 * p at hLive
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      refine ⟨hVs, i, ?_, Or.inl ?_⟩
      · rw [hnext]
        simpa only [hlen, replacementPerimeters] using
          splice_get_first (L.map List.length) (R.map List.length) (b + 1) []
      · rw [hmem]
        simp [largeHoleUpdate, hres]
    · intro l hl flip he
      change l < p at hl
      subst e
      have hstrict : l + 1 < b - l := by omega
      refine ⟨hVs, (if flip then i else i + 1), ?_, Or.inl ?_⟩
      · rw [hnext]
        simpa only [hlen] using
          (daughter_split_perimeters (L.map List.length) (R.map List.length) hstrict flip).1
      · rw [hmem, daughter_split hres hq hstrict flip]
        simp [show ¬ p + 1 ≤ l + 1 by omega, show l + 1 ≤ p by omega]
    · intro l hl flip he
      change l ∈ Finset.Ico p (2 * p + 1) at hl
      have hh' := Finset.mem_Ico.mp hl
      subst e
      have hstrict : l + 1 < b - l := by omega
      have hslots := daughter_split_perimeters (L.map List.length) (R.map List.length) hstrict flip
      apply hcomplete p hp V (j + 1) hV.1 hV.2.1 hVs
      refine ⟨(if flip then i + 1 else i), (if flip then i else i + 1), l + 1, b - l,
        ?_, ?_, ?_, by omega, ?_, by omega⟩
      · rw [hmem, daughter_split hres hq hstrict flip]
        simp [show p + 1 ≤ l + 1 by omega, show l + 1 ≤ 2 * p + 1 by omega]
      · cases flip <;> simp
      · rw [hnext]
        simpa only [hlen] using hslots.2
      · rw [hnext]
        simpa only [hlen] using hslots.1

end Lemma25Node
end PlanarMapsGrowthFragmentations
