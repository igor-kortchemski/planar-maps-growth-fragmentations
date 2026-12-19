/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.Lemma25RevealDaughter
public import PlanarMapsGrowthFragmentations.StageB.Lemma25DaughterVolume

/-!
# Conditional success after producing a daughter
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Lemma25Node

open PeelingD2 WithHoles StatefulPeeling Proposition3Finite

/-- The selected daughter is fresh and the continuing hole is still above the target. -/
def DaughterAt (p : ℕ) (T : Triangulation) (n : ℕ) : Prop :=
  ∃ i j b z, (phaseRun p T n).2 = .revealDaughter i 1 j ∧ i ≠ j ∧
    (phasePerimeters p T n)[i]? = some b ∧ p + 1 ≤ b ∧
    (phasePerimeters p T n)[j]? = some z ∧ p < z

theorem phase_index {p n i z : ℕ} {T : Triangulation}
    (h : (phasePerimeters p T n)[i]? = some z) :
    ∃ hi : i < (phaseRun p T n).1.holes.length,
      ((phaseRun p T n).1.holes[i]'hi).length = z := by
  have hi : i < (phaseRun p T n).1.holes.length := by
    simpa only [phasePerimeters, List.length_map] using (List.getElem?_eq_some_iff.mp h).choose
  refine ⟨hi, ?_⟩
  simpa only [phasePerimeters, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
    Option.some.injEq] using h

/-- Production of a fresh daughter leaves a uniformly positive conditional
probability of completing the volume and perimeter requirements. -/
theorem daughter_history_success :
    ∃ γ : ℝ, 0 < γ ∧ ∀ p : ℕ, 16 ≤ p → ∀ T n, Finite T.Dart →
      T.perimeter = 1 → ActualHistory p T n → DaughterAt p T n →
      boltzmann 1 (finiteMonogonHistory (largeHolePolicy p) T n) * ENNReal.ofReal γ ≤
        boltzmann 1 (finiteMonogonHistory (largeHolePolicy p) T n ∩
          (stagedSuccessPiece p).event) := by
  obtain ⟨δ, hδ, hvolume⟩ := boltzmann_stateful_daughter_volume_ge
  obtain ⟨ε, hε, hdescent⟩ := descent_history_success
  refine ⟨δ * ε, mul_pos hδ hε, fun p hp T n hf ht hs hd => ?_⟩
  let : Finite T.Dart := hf
  let P := largeHolePolicy p
  let S := finiteMonogonHistory P T n
  let E := (stagedSuccessPiece p).event
  obtain ⟨i, j, b, z, hmem, hne, hi, hb, hj, hz⟩ := hd
  obtain ⟨hi', hib⟩ := phase_index hi
  obtain ⟨hj', hjz⟩ := phase_index hj
  let I : Fin (P.run T n).1.holes.length := ⟨i, hi'⟩
  let J : Fin (P.run T n).1.holes.length := ⟨j, hj'⟩
  have hij : I ≠ J := fun h => hne (congrArg Fin.val h)
  let A := {U | P.SameHistory T U n}
  let D := {V : Triangulation | Finite V.Dart ∧ V.perimeter = b ∧ p ^ 2 ≤ V.innerVertices}
  let F := {U ∈ A | ∀ q, (P.run U n).1.holes[i]? = some q → ∃ V ∈ D, U.IsFilling q V}
  have hpol : 1 ≤ (P.run T n).1.holes[I].length := by
    change 1 ≤ ((phaseRun p T n).1.holes[i]'hi').length
    omega
  have hbp : p ≤ (P.run T n).1.holes[I].length := by
    change p ≤ ((phaseRun p T n).1.holes[i]'hi').length
    omega
  have hzpos : 1 ≤ (P.run T n).1.holes[J].length := by
    change 1 ≤ ((phaseRun p T n).1.holes[j]'hj').length
    omega
  let := boltzmannProbability _ hzpos
  have hF : boltzmann 1 S * ENNReal.ofReal δ ≤ boltzmann 1 F := by
    have H := hvolume P T n p hs I J hij hpol hbp univ MeasurableSet.univ
    dsimp only at H
    rw [ht, measure_univ, mul_one] at H
    have he : S =ᵐ[boltzmann 1] A := by
      filter_upwards [BoltzmannProbability.ae_finite_perimeter 1] with U hU
      simp [S, A, finiteMonogonHistory, hU.1, hU.2]
    rw [measure_congr he]
    refine H.trans (measure_mono ?_)
    intro U hU
    refine ⟨hU.1, fun q hq => ?_⟩
    obtain ⟨V, hV, hfilling⟩ := hU.2.1 q hq
    exact ⟨V, ⟨hV.1, hV.2.1.trans hib, hV.2.2⟩, hfilling⟩
  rw [ENNReal.ofReal_mul hδ.le, ← mul_assoc]
  refine (mul_le_mul_left hF _).trans ?_
  let good U k := U ∈ A ∧ n ≤ k ∧ ActualHistory p U k ∧ DescentAt p U k
  apply history_first_lower P (ENNReal.ofReal ε)
    ((measurableSet_finiteMonogonHistory P T n).inter (stagedSuccessPiece p).measurable_event) good
  · intro U hU hfu _
    let : Finite U.Dart := hfu
    have hu := history_steps P hs hU.1
    have ⟨hstate, hq, _⟩ := phase_history_data hs hU.1
    have hiU : (phasePerimeters p U n)[i]? = some b := hq ▸ hi
    have hjU : (phasePerimeters p U n)[j]? = some z := hq ▸ hj
    obtain ⟨hiU', _⟩ := phase_index hiU
    let L := (phaseRun p U n).1.holes.take i
    let R := (phaseRun p U n).1.holes.drop (i + 1)
    let c := (phaseRun p U n).1.holes[i]
    have hshape : (phaseRun p U n).1.holes = L ++ c :: R := by
      change (phaseRun p U n).1.holes = (phaseRun p U n).1.holes.take i ++
        (phaseRun p U n).1.holes[i] :: (phaseRun p U n).1.holes.drop (i + 1)
      rw [← List.singleton_append, ← List.append_assoc, List.take_append_getElem hiU',
        List.take_append_drop]
    have hiL : L.length = i := List.length_take_of_le hiU'.le
    obtain ⟨V, hV, hfilling⟩ := hU.2 c (List.getElem?_eq_getElem hiU')
    let : Finite V.Dart := hV.1
    obtain ⟨G, hG⟩ := isFilling_iff.mp hfilling
    have hRe := P.run_reachable U n
    obtain ⟨Q, hQ⟩ := reachableRegions U _ hRe
    have hc := hQ.encloses (valid_of_reachable hRe).external (List.getElem_mem hiU')
    obtain ⟨k, hk, hks, hkd⟩ := reveal_daughter_reaches_descent hu hshape
      (by rw [hiL, ← hstate]; exact hmem) (by rwa [hiL, ne_comm]) hjU hz hV.2.2 hG hc
    exact ⟨k, hU.1, hk, hks, hkd⟩
  · intro U V k hfu _ huv hU
    let : Finite U.Dart := hfu
    have ⟨hstate, hq, hv⟩ := phase_history_data hU.2.2.1 huv
    obtain ⟨hvol, l, w, hw, hl, hraw⟩ := hU.2.2.2
    exact ⟨history_trans P hU.1 (history_of_le P huv hU.2.1), hU.2.1,
      history_steps P hU.2.2.1 huv, hv ▸ hvol, l, w, hw, hq ▸ hl, hstate ▸ hraw⟩
  · intro U k hfu hpu hU
    have hsub : finiteMonogonHistory P U k ⊆ S := by
      intro V hV
      exact ⟨hV.1, hV.2.1, history_trans P hU.1 (history_of_le P hV.2.2 hU.2.1)⟩
    refine (hdescent p hp U k hfu hpu hU.2.2.1 hU.2.2.2).trans (measure_mono ?_)
    exact fun V hV => ⟨hV.1, hsub hV.1, hV.2⟩

end Lemma25Node
end PlanarMapsGrowthFragmentations
