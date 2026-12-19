/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaGCaseTwo

/-!
# The first large hole in the branching layer exploration
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace StageB.LemmaG

open PeelingAlgorithm PeelingD2 Proposition3Finite WithHoles MartingaleNode

/-- The stopping line has a hole at or above the perimeter cutoff. -/
def largeHoleCase (A : PeelingAlgorithm) (r m : ℕ) (L : ℝ) : Set Triangulation :=
  {T | ∃ k : ℕ, stoppingLine A r m L T = k ∧ ∃ c ∈ (A.explore T k).holes, m ≤ c.length}

/-- The large-hole case is measurable in the stopped history. -/
theorem largeHoleCase_measurable {A : PeelingAlgorithm} (hA : A.IsLayers) (r m : ℕ) (L : ℝ) :
    MeasurableSet[(stoppingLine_isStoppingTime hA r m L).measurableSpace]
      (largeHoleCase A r m L) := by
  apply measurable_at_finite_stop (P := fun k => {T | ∃ c ∈ (A.explore T k).holes, m ≤ c.length})
  intro j
  apply measurable_history_predicate
  intro T U h
  change (∃ c ∈ (A.explore T j).holes, m ≤ c.length) ↔
    ∃ c ∈ (A.explore U j).holes, m ≤ c.length
  have hi (V : Triangulation) : (∃ c ∈ (A.explore V j).holes, m ≤ c.length) ↔
      ∃ p ∈ (A.explore V j).holes.map List.length, m ≤ p := by
    constructor
    · rintro ⟨c, hc, hlen⟩
      exact ⟨_, List.mem_map_of_mem hc, hlen⟩
    · rintro ⟨p, hp, hlen⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
      exact ⟨c, hc, hlen⟩
  rw [hi T, hi U, same_perimeters h]

/-- A large perimeter is first reached exactly at the cutoff, since the largest child can
increase the perimeter by at most one. -/
theorem largeHoleCase_exact {A : PeelingAlgorithm} (hA : A.IsLayers) {T : Triangulation}
    (hp : T.perimeter = 1) {r m : ℕ} (hm : 1 ≤ m) {L : ℝ}
    (hT : T ∈ largeHoleCase A r m L) :
    ∃ k : ℕ, stoppingLine A r m L T = k ∧ ∃ c ∈ (A.explore T k).holes, c.length = m := by
  obtain ⟨k, hk, c, hc, hlen⟩ := hT
  refine ⟨k, hk, c, hc, le_antisymm ?_ hlen⟩
  obtain ⟨j, hj, hbefore, _⟩ := stoppingLine_cases hA T r m L
  have hjk : j = k := WithTop.coe_injective (hj.symm.trans hk)
  subst j
  cases k with
  | zero =>
    have he : c = T.boundary := by simpa [explore, start] using hc
    rwa [he, length_boundary, hp]
  | succ k =>
    have hsmall (b : List T.Dart) (hb : b ∈ (A.explore T k).holes) : b.length < m :=
      lt_of_not_ge fun h => hbefore k (by omega) (Or.inr (Or.inl ⟨b, hb, h⟩))
    cases hn : A.next T (A.explore T k) with
    | none =>
      rw [explore_succ_of_stop A T k hn] at hc
      exact (hsmall c hc).le
    | some d =>
      obtain ⟨b, hb, hdb⟩ := A.mem_hole T _ _ hn
      obtain ⟨P, Q, hPQ⟩ := List.append_of_mem hb
      obtain ⟨regions, hr⟩ := reachableRegions T _ (explore_reachable A T k)
      rw [explore_succ_of_next A T k hn, peel_holes_append hr hPQ hdb] at hc
      simp only [List.mem_append] at hc
      rcases hc with (hP | hchild) | hQ
      · exact (hsmall c (by rw [hPQ]; exact List.mem_append_left _ hP)).le
      · have hh := List.mem_map_of_mem (f := List.length) hchild
        rw [peelHole_lengths hdb] at hh
        have hs := hsmall b hb
        have ha := event_admissible hdb
        cases hE : event d (after d b) with
        | close => simp [hE, childLengths] at hh
        | grow =>
          have he : c.length = b.length + 1 := by simpa [hE, childLengths] using hh
          omega
        | split q =>
          simp [hE, childLengths] at hh
          have hq : q < b.length := by simpa [hE] using ha
          rcases hh with hh | hh <;> omega
      · have hc' : c ∈ (A.explore T k).holes := by
          rw [hPQ]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ hQ)
        exact (hsmall c hc').le

/-- The Boltzmann probability of the large-hole case is bounded by the initial cycle weight
divided by a constant times the cube of the cutoff. -/
theorem largeHoleCase_boltzmann_le : ∃ K : ℝ, 0 < K ∧
    ∀ (A : PeelingAlgorithm), A.IsLayers → ∀ (r m : ℕ), 1 ≤ m → ∀ L : ℝ,
      boltzmann 1 (largeHoleCase A r m L) ≤ ENNReal.ofReal (K / (m : ℝ) ^ 3) := by
  classical
  let b := √6 / (18 * √Real.pi)
  have hb : 0 < b := by dsimp [b]; positivity
  have hf := cycleWeight_pos (m := 1) le_rfl
  refine ⟨cycleWeight 1 / b, by positivity, fun A hA r m hm L => ?_⟩
  obtain ⟨μ, hμ⟩ := uiptExists 1 le_rfl
  let := hμ.1
  let τ := stoppingLine A r m L
  have hτ := stoppingLine_isStoppingTime hA r m L
  have hfin (T : Triangulation) : τ T ≠ ⊤ := by
    obtain ⟨k, hk, _⟩ := stoppingLine_cases hA T r m L
    change stoppingLine A r m L T ≠ _
    simp [hk]
  have hmass := lintegral_stopped_M_uipt measurableSet_history uipt_history
    (fun _ => cycleWeight_pos) A 1 le_rfl μ hμ hτ (Filter.Eventually.of_forall hfin)
    (Filter.Eventually.of_forall hfin) (S := univ) MeasurableSet.univ
  rw [Measure.restrict_univ, measure_univ, mul_one] at hmass
  let S := largeHoleCase A r m L
  let w := ENNReal.ofReal (b * (m : ℝ) ^ 3)
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast hm
  have hw : w ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity : 0 < b * (m : ℝ) ^ 3)).ne'
  have hSm := (hτ.measurableSpace_le S (largeHoleCase_measurable hA r m L))
  have hW : w * boltzmann 1 S ≤ ENNReal.ofReal (cycleWeight 1) := by
    rw [← hmass, ← lintegral_indicator_const hSm w]
    apply lintegral_mono
    intro T
    rw [Set.indicator_apply]
    split_ifs with hT
    · obtain ⟨k, hk, c, hc, hlen⟩ := hT
      change ENNReal.ofReal (b * (m : ℝ) ^ 3) ≤ ENNReal.ofReal (stoppedValue A.M τ T)
      apply ENNReal.ofReal_le_ofReal
      have hk' : τ T = (k : WithTop ℕ) := hk
      rw [stoppedValue, hk']
      change _ ≤ A.M k T
      have hp : 1 ≤ c.length := hm.trans hlen
      have h₀ : (m : ℝ) ≤ c.length := by exact_mod_cast hlen
      refine le_trans ?_ ((K1Weights.cycleWeight_comparison partitionFunction hp).1.trans ?_)
      · gcongr
      · unfold M
        apply List.single_le_sum _ _ (List.mem_map_of_mem hc)
        intro q hq
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hq
        exact (cycleWeight_pos (List.length_pos_iff.mpr ((valid_of_reachable
          (explore_reachable A T k)).nonempty _ hd))).le
    · exact zero_le
  have hwtop : w ≠ ∞ := ENNReal.ofReal_ne_top
  calc
    boltzmann 1 S = w⁻¹ * (w * boltzmann 1 S) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hw hwtop, one_mul]
    _ ≤ w⁻¹ * ENNReal.ofReal (cycleWeight 1) := by gcongr
    _ = _ := by
      dsimp [w]
      rw [← ENNReal.ofReal_inv_of_pos (by positivity : 0 < b * (m : ℝ) ^ 3),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

end StageB.LemmaG
end PlanarMapsGrowthFragmentations
