/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.Lemma25HistoryTrial
public import PlanarMapsGrowthFragmentations.StageB.Lemma25PhaseState

/-!
# Conditional final hitting probability of the staged policy
-/

@[expose] public section

open MeasureTheory Set
open scoped Classical ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

open PeelingD2 WithHoles StatefulPeeling Proposition3Finite

theorem splice_get_first {α : Type*} (L R : List α) (a : α) (s : List α) :
    (L ++ (a :: s) ++ R)[L.length]? = some a := by
  rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

theorem splice_get_second {α : Type*} (L R : List α) (a b : α) :
    (L ++ [a, b] ++ R)[L.length + 1]? = some b := by
  rw [List.append_assoc, List.getElem?_append_right (by omega), show L.length + 1 - L.length = 1
    by omega]
  rfl

private theorem hit_live_nat {p z : ℕ} (h : (hitLargest p).live z) : p / 4 < z ∧ z < p := by
  change (p : ℝ) / 4 < z ∧ z < p at h
  have hh : (p : ℝ) < 4 * (z : ℝ) := by linarith [h.1]
  have hh' : p < 4 * z := by exact_mod_cast hh
  exact ⟨by omega, h.2⟩

/-- Raw memory that can enter the final upcrossing at its indicated hole. -/
def ascentSource (s : LargeHoleStage) (i : ℕ) : Prop :=
  s = .ascend i ∨ s = .descend i ∨ ∃ j, s = .revealDaughter j 0 i

/-- The upcrossing starts with the required volume already revealed. -/
def AscentAt (p : ℕ) (T : Triangulation) (n z : ℕ) : Prop :=
  p ^ 2 ≤ (phaseRun p T n).1.innerVertices ∧
  ∃ i, (phasePerimeters p T n)[i]? = some z ∧ ascentSource (phaseRun p T n).2 i

private theorem ascent_resolve {p : ℕ} {s : LargeHoleStage} {q : List ℕ} {i z : ℕ}
    (hs : ascentSource s i) (hq : q[i]? = some z) (hl : p / 4 < z ∧ z < p) :
    resolveLargeHoleStage p q s = .ascend i := by
  have hne : z ≠ p := by omega
  rcases hs with rfl | rfl | ⟨j, rfl⟩ <;>
    simp [resolveLargeHoleStage, followDecision, hq, hl.1, hl.2, hne]

private theorem ascent_resolve_hit {p : ℕ} {s : LargeHoleStage} {q : List ℕ} {i : ℕ}
    (hs : ascentSource s i) (hq : q[i]? = some p) :
    resolveLargeHoleStage p q s = .success i := by
  rcases hs with rfl | rfl | ⟨j, rfl⟩ <;>
    simp [resolveLargeHoleStage, followDecision, hq]

private theorem ascent_update_split {p z k i : ℕ} {q : List ℕ} {s : LargeHoleStage}
    (hs : resolveLargeHoleStage p q s = .ascend i) (hq : q[i]? = some z)
    (hk : k < z / 2) (flip : Bool) :
    let a := if flip then z - 1 - k else k
    let j := if flip then i else i + 1
    largeHoleUpdate p s q (i, 0) (.split a) = .ascend j ∧
      (if flip then a + 1 else z - a) = z - k := by
  have ht : k + 1 < z - k := by omega
  have hl : z - 1 - k + 1 = z - k := by omega
  have hr : z - (z - 1 - k) = k + 1 := by omega
  have hsmall : k + 1 ≤ z / 2 := by omega
  cases flip
  · simp [largeHoleUpdate, hs, hq, min_eq_left ht.le, hsmall, largestChildIndex,
      show ¬ z - k ≤ k + 1 by omega]
  · simp [largeHoleUpdate, hs, hq, hl, hr, hsmall, largestChildIndex, ht.le]

/-- At every upcrossing history with the required volume already revealed, the
final target is hit with a probability bounded below uniformly in the target. -/
theorem ascent_history_success :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : ℕ, 16 ≤ p → ∀ T n z, Finite T.Dart →
      T.perimeter = 1 → ActualHistory p T n → AscentAt p T n z → p ≤ 2 * z → z ≤ p →
      boltzmann 1 (finiteMonogonHistory (largeHolePolicy p) T n) * ENNReal.ofReal ε ≤
        boltzmann 1 (finiteMonogonHistory (largeHolePolicy p) T n ∩
          (stagedSuccessPiece p).event) := by
  obtain ⟨ε, hε, hb⟩ := hitLargest_success
  refine ⟨ε, hε, fun p hp T n z hf hper hsteps hg hlow hhigh => ?_⟩
  let P := largeHolePolicy p
  let Q := hitLargest p
  obtain ⟨N, hN⟩ := hb p hp
  have hzone (b : ℕ) (h : Q.live b) :
      1 ≤ b ∧ Disjoint (Finset.range (Q.cutoff b)) (Q.winning b) ∧
        ∀ k ∈ Finset.range (Q.cutoff b) ∪ Q.winning b, k + 1 < b - k := by
    have hh := hit_live_nat h
    change 1 ≤ b ∧ Disjoint (Finset.range (b / 2)) ∅ ∧
      ∀ k ∈ Finset.range (b / 2) ∪ ∅, k + 1 < b - k
    simp only [Finset.union_empty, Finset.mem_range]
    exact ⟨by omega, Finset.disjoint_empty_right _, fun _ _ => by omega⟩
  have hchoice (T : Triangulation) (n b : ℕ) (_ : Finite T.Dart) (_ : T.perimeter = 1)
      (hg : AscentAt p T n b) (h : Q.live b) :
      ∃ i : Fin (P.run T n).1.holes.length,
        (P.run T n).1.holes[i].length = b ∧
          P.choose (P.run T n).2 ((P.run T n).1.holes.map List.length) = some (i.val, 0) := by
    obtain ⟨_, i, hq, hs⟩ := hg
    have hh := ascent_resolve hs hq (hit_live_nat h)
    have hlen : i < (P.run T n).1.holes.length := by
      simpa only [phasePerimeters, phaseRun, List.length_map] using
        (List.getElem?_eq_some_iff.mp hq).choose
    have hc : ((P.run T n).1.holes[i]'hlen).length = b := by
      change ((P.run T n).1.holes.map List.length)[i]? = some b at hq
      rw [List.getElem?_map, List.getElem?_eq_getElem hlen, Option.map_some] at hq
      exact Option.some.inj hq
    refine ⟨⟨i, hlen⟩, hc, ?_⟩
    change largeHoleChoice p (phaseRun p T n).2 (phasePerimeters p T n) = _
    simp [largeHoleChoice, hh]
  -- Carry the fact that the reference time has only actual peels in the phase predicate.
  let G := fun U j b => ActualHistory p U j ∧ AscentAt p U j b
  have hmass := mul_le_mul_right (ENNReal.ofReal_le_ofReal (hN z hlow hhigh))
    (boltzmann 1 (finiteMonogonHistory P T n))
  refine hmass.trans ?_
  nth_rw 1 [← mul_one (ENNReal.ofReal (Q.success N z))]
  refine history_trial_lower P Q G (stagedSuccessPiece p).measurable_event 1 hzone
    (fun U j b hfu hpu h hl => hchoice U j b hfu hpu h.2 hl) ?_ ?_ N T n z hf hper hsteps
    ⟨hsteps, hg⟩
  · intro U j b hf hpu hG _ he
    change b = p at he
    subst b
    let : Finite U.Dart := hf
    rw [mul_one]
    apply measure_mono
    intro V hV
    have ht := phase_history_data hG.1 hV.2.2
    have hVsteps := history_steps P hG.1 hV.2.2
    obtain ⟨hv, i, hi, hsource⟩ := hG.2
    rw [ht.1] at hsource
    rw [ht.2.1] at hi
    have hres := ascent_resolve_hit hsource hi
    have hwin : winnerAt p V j = some i := by
      change largeHoleWinner p (phaseRun p V j).2 (phasePerimeters p V j) = some i
      simp [largeHoleWinner, hres, hi]
    refine ⟨hV, mem_stagedSuccessPiece.mpr ⟨hV.1, hV.2.1, j, hVsteps, ?_, ht.2.2 ▸ hv⟩⟩
    rw [hwin]
    rfl
  · intro U j b hf _ hG hLive L R c i k hk hi hchoose hh hn hz V hV e hnext
    let : Finite U.Dart := hf
    obtain ⟨hvol, bidx, hq, hsource⟩ := hG.2
    have hres := ascent_resolve hsource hq (hit_live_nat hLive)
    have hpos : i = bidx ∧ k = 0 := by
      have hh' : largeHoleChoice p (phaseRun p U j).2 (phasePerimeters p U j) =
          some (i, k) := hchoose
      simp only [largeHoleChoice, hres, Option.some.injEq, Prod.mk.injEq] at hh'
      exact ⟨hh'.1.symm, hh'.2.symm⟩
    obtain ⟨heq, hk0⟩ := hpos
    subst bidx
    subst k
    have ⟨hvstate, hvol'⟩ := phase_forced_step (e := e) hG.1 hV.2.2 hk hi hchoose hh hn (by
      rw [hz]
      exact hnext)
    have hVsteps : ActualHistory p V (j + 1) := by
      have hVs := history_steps P hG.1 hV.2.2
      have hdat := phase_history_data hG.1 hV.2.2
      obtain ⟨f, hf'⟩ := hV.2.2 j le_rfl
      intro m hm
      by_cases hm' : m < j
      · exact hVs m hm'
      · have hmj : m = j := by omega
        subst m
        change (P.selected (P.run V j).1 (phaseRun p V j).2).isSome = true
        rw [← hdat.1, P.selected_iso hf', Option.isSome_map]
        exact congrArg Option.isSome hn
    have hlen : (L.map List.length).length = L.length := List.length_map _
    refine ⟨?_, ?_, fun l hl => ?_⟩
    · rintro rfl
      change phasePerimeters p V (j + 1) = _ at hnext
      refine ⟨hVsteps, hvol.trans hvol', i, ?_, ?_⟩
      · rw [hnext, hi, ← hlen]
        exact splice_get_first _ _ _ _
      · left
        rw [hvstate]
        simp [largeHoleUpdate, hres]
    · intro l hl flip he
      change l < b / 2 at hl
      subst e
      have hs := ascent_update_split hres hq hl flip
      have hnew : (phaseRun p V (j + 1)).2 = .ascend (if flip then i else i + 1) :=
        hvstate.trans hs.1
      refine ⟨hVsteps, hvol.trans hvol', (if flip then i else i + 1), ?_, Or.inl hnew⟩
      change phasePerimeters p V (j + 1) = _ at hnext
      cases flip
      · rw [hnext, hi, ← hlen]
        simp only [trialOrientation, Bool.false_eq_true, ↓reduceIte, replacementPerimeters]
        exact splice_get_second _ _ _ _
      · rw [hnext, hi, ← hlen]
        simp only [trialOrientation, ite_true, replacementPerimeters]
        have he : b - 1 - l + 1 = b - l := by omega
        rw [he]
        exact splice_get_first _ _ _ _
    · simp [Q, hitLargest] at hl

end Lemma25Node
end PlanarMapsGrowthFragmentations
