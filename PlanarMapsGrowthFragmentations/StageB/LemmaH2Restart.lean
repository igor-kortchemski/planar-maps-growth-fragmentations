/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaH2Uniform

/-!
# Restarting the boundary-volume trial at successive layers
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace LemmaH2

open PeelingD2 Proposition3Infinite Proposition3Finite WithHoles

private noncomputable def radialAlgorithm : PeelingAlgorithm := layersAlgorithm reachableRegions 0

private theorem radialAlgorithm_isLayers : radialAlgorithm.IsLayers :=
  layersAlgorithm_isLayers reachableRegions 0

private def FailureHistory (r s p : ℕ) :=
  {v : Σ n : ℕ, Σ x : FiniteHistory radialAlgorithm n p,
      Fin (radialAlgorithm.explore (Quotient.out x).val n).holes.length //
    radialStop radialAlgorithm r (Quotient.out v.2.1).val v.1 ∧
      (Quotient.out v.2.1).val ∈ boundaryVolumeSmall r s}

private instance (r s p : ℕ) : Countable (FailureHistory r s p) := by
  unfold FailureHistory
  infer_instance

private noncomputable def FailureHistory.rep {r s p : ℕ} (i : FailureHistory r s p) :
    Triangulation := (Quotient.out i.val.2.1).val

private theorem FailureHistory.perimeter {r s p : ℕ} (i : FailureHistory r s p) :
    i.rep.perimeter = p := (Quotient.out i.val.2.1).property.2

private noncomputable def FailureHistory.q {r s p : ℕ} (i : FailureHistory r s p) : ℕ :=
  (radialAlgorithm.explore i.rep i.val.1).holes[i.val.2.2].length

private theorem FailureHistory.q_pos {r s p : ℕ} (i : FailureHistory r s p) : 1 ≤ i.q :=
  List.length_pos_iff.mpr ((valid_of_reachable
    (explore_reachable radialAlgorithm i.rep i.val.1)).nonempty
    _ (List.getElem_mem i.val.2.2.isLt))

private def FailureHistory.test {r s p : ℕ} (i : FailureHistory r s p) (C : Set Triangulation) :
    Set Triangulation :=
  markedTest radialAlgorithm i.rep i.val.1 i.val.2.2 C

private theorem FailureHistory.stop {r s p : ℕ} (i : FailureHistory r s p)
    {V : Triangulation} {C : Set Triangulation} (hV : V ∈ i.test C) :
    radialStop radialAlgorithm r V i.val.1 :=
  radialStop_transport radialAlgorithm_isLayers hV.1 i.property.1

private theorem FailureHistory.small {r s p : ℕ} (i : FailureHistory r s p)
    {V : Triangulation} {C : Set Triangulation} (hV : V ∈ i.test C) :
    V ∈ boundaryVolumeSmall r s := by
  apply (radialStop_volume radialAlgorithm_isLayers (i.stop hV)).mpr
  rw [← same_vertex_count hV.1]
  exact (radialStop_volume radialAlgorithm_isLayers i.property.1).mp i.property.2

private theorem failureHistory_ae_cover {r s p : ℕ} (hp : 1 ≤ p)
    (U : ℕ → Measure Triangulation) (hU : ∀ q, 1 ≤ q → IsUIPT q (U q)) :
    boundaryVolumeSmall r s ≤ᵐ[U p] ⋃ i : FailureHistory r s p, i.test univ := by
  have hall := ae_all_iff.mpr (fun n => ae_exists_marked_history radialAlgorithm n p hp U hU)
  filter_upwards [hall] with V hV hv
  obtain ⟨n, hn⟩ := exists_radialStop radialAlgorithm_isLayers V r
  obtain ⟨x, i, hi⟩ := hV n
  let T := (Quotient.out x).val
  have hs : (radialAlgorithm.explore V n).Same (radialAlgorithm.explore T n) :=
    same_symm (valid_of_reachable (explore_reachable radialAlgorithm T n))
      (valid_of_reachable (explore_reachable radialAlgorithm V n)) hi.1
  have ht := radialStop_transport radialAlgorithm_isLayers hs hn
  have hb : T ∈ boundaryVolumeSmall r s := by
    apply (radialStop_volume radialAlgorithm_isLayers ht).mpr
    rw [← same_vertex_count hs]
    exact (radialStop_volume radialAlgorithm_isLayers hn).mp hv
  refine mem_iUnion.mpr ⟨⟨⟨n, x, i⟩, ht, hb⟩, ?_⟩
  simpa only [FailureHistory.test, FailureHistory.rep, markedTest_univ] using hi

private theorem failureHistory_disjoint {r s p : ℕ} (U : ℕ → Measure Triangulation)
    (hU : ∀ q, 1 ≤ q → IsUIPT q (U q)) :
    Pairwise fun i j : FailureHistory r s p => AEDisjoint (U p) (i.test univ) (j.test univ) := by
  classical
  intro i j hij
  by_cases hn : i.val.1 = j.val.1
  · rcases i with ⟨⟨n, x, l⟩, hx⟩
    rcases j with ⟨⟨m, y, k⟩, hy⟩
    change n = m at hn
    subst m
    by_cases hxy : x = y
    · subst y
      have hne : l ≠ k := fun he => hij (by subst k; rfl)
      have hTp : (Quotient.out x).val.perimeter = p := (Quotient.out x).property.2
      simpa only [hTp, FailureHistory.test, FailureHistory.rep, markedTest_univ] using
        aedisjoint_markedFillingEvent radialAlgorithm (Quotient.out x).val n U hU l k hne
          (fun _ => univ) (fun _ => univ)
    · apply Disjoint.aedisjoint
      exact (historyClass_pairwiseDisjoint radialAlgorithm n p hxy).mono
        (fun _ h => h.1) (fun _ h => h.1)
  · apply Disjoint.aedisjoint
    apply Set.disjoint_left.mpr
    intro V hV hV'
    have h₁ := i.stop hV
    have h₂ := j.stop hV'
    rcases lt_or_gt_of_ne hn with h | h
    · exact h₂.2 _ h h₁.1
    · exact h₁.2 _ h h₂.1

private theorem FailureHistory.null {r s p : ℕ} (i : FailureHistory r s p)
    (U : ℕ → Measure Triangulation) (hU : ∀ q, 1 ≤ q → IsUIPT q (U q))
    {C : Set Triangulation} (hC : MeasurableSet C) :
    NullMeasurableSet (i.test C) (U p) := by
  simpa only [FailureHistory.test, i.perimeter] using
    markedTest_null radialAlgorithm i.rep i.val.1 i.val.2.2 U hU hC

private theorem FailureHistory.mass {r s p : ℕ} (i : FailureHistory r s p)
    (U : ℕ → Measure Triangulation) (hU : ∀ q, 1 ≤ q → IsUIPT q (U q))
    {C : Set Triangulation} (hC : MeasurableSet C) :
    U p (i.test C) = U p (i.test univ) * U i.q C := by
  let S := markedFillingEvent radialAlgorithm i.rep i.val.1 i.val.2.2 (fun _ => univ)
  have he : i.test univ = S := markedTest_univ radialAlgorithm i.rep i.val.1 i.val.2.2
  calc
    U p (i.test C) = U p S * U i.q C := by
      have hm := markedTest_mass radialAlgorithm i.rep i.val.1 i.val.2.2 U hU hC
      rw [i.perimeter] at hm
      exact hm
    _ = U p (i.test univ) * U i.q C := congrArg (fun F => U p F * U i.q C) he.symm

private theorem FailureHistory.mono {r s p : ℕ} (i : FailureHistory r s p)
    {C D : Set Triangulation} (h : C ⊆ D) : i.test C ⊆ i.test D :=
  markedTest_subset radialAlgorithm i.rep i.val.1 i.val.2.2 h

private theorem FailureHistory.test_of_filling {r s p : ℕ} (i : FailureHistory r s p)
    {V W : Triangulation} {C : Set Triangulation} {b : List V.Dart}
    (hV : V ∈ i.test univ)
    (hb : (radialAlgorithm.explore V i.val.1).holes[i.val.2.2.val]? = some b)
    (hW : W ∈ C) (hinf : ¬ Finite W.Dart) (hf : V.IsFilling b W) :
    V ∈ i.test C := by
  refine ⟨hV.1, fun k b' hb' => ?_⟩
  by_cases hk : k = i.val.2.2.val
  · subst k
    rw [hb] at hb'
    obtain rfl := Option.some.inj hb'
    exact ⟨W, by simpa only [ite_true, mem_inter_iff, mem_ofPred_eq] using And.intro hW hinf, hf⟩
  · obtain ⟨W', hW', hf'⟩ := hV.2 k b' hb'
    exact ⟨W', by simpa only [ite_eq_right hk] using hW', hf'⟩

private theorem FailureHistory.child_small {r s p t : ℕ} (i : FailureHistory r s p)
    {V W : Triangulation} {b : List V.Dart}
    (hV : V ∈ i.test univ) (hsmall : V ∈ boundaryVolumeSmall (r + t) s)
    (hb : (radialAlgorithm.explore V i.val.1).holes[i.val.2.2.val]? = some b)
    (hf : V.IsFilling b W) : W ∈ boundaryVolumeSmall t s := by
  have hs := radialStop_ballState radialAlgorithm_isLayers (i.stop hV)
  have hr := explore_reachable radialAlgorithm V i.val.1
  obtain ⟨_, hR⟩ := reachableRegions V _ hr
  have hmem := List.mem_of_getElem? hb
  have he := hR.encloses (valid_of_reachable hr).external hmem
  exact (filling_boundary_volume_le he hf (fun d hd => (hs.height_eq hmem hd).le)).trans hsmall

private noncomputable def restartEvents (U : ℕ → Measure Triangulation) (r s : ℕ) :
    ℕ → ℕ → Set Triangulation
  | 0, _ => univ
  | k + 1, p =>
    toMeasurable (U p) (⋃ i : FailureHistory r s p, i.test (restartEvents U r s k i.q)) ∩
      restartEvents U r s k p

private theorem restartEvents_measurable (U : ℕ → Measure Triangulation) (r s k p : ℕ) :
    MeasurableSet (restartEvents U r s k p) := by
  induction k with
  | zero => exact MeasurableSet.univ
  | succ k ih => exact (measurableSet_toMeasurable _ _).inter ih

private theorem restartEvents_step_subset {r s : ℕ} (U : ℕ → Measure Triangulation)
    (k p : ℕ) :
    (⋃ i : FailureHistory r s p, i.test (restartEvents U r s k i.q)) ⊆
      restartEvents U r s k p := by
  induction k with
  | zero => exact subset_univ _
  | succ k ih =>
    have h : (⋃ i : FailureHistory r s p, i.test (restartEvents U r s (k + 1) i.q)) ⊆
        ⋃ i : FailureHistory r s p, i.test (restartEvents U r s k i.q) :=
      iUnion_mono fun i => i.mono inter_subset_right
    exact subset_inter (h.trans (subset_toMeasurable _ _)) (h.trans ih)

private theorem restartEvents_raw_subset {r s : ℕ} (U : ℕ → Measure Triangulation)
    (k p : ℕ) :
    (⋃ i : FailureHistory r s p, i.test (restartEvents U r s k i.q)) ⊆
      restartEvents U r s (k + 1) p :=
  subset_inter (subset_toMeasurable _ _) (restartEvents_step_subset U k p)

private theorem restartEvents_raw_mass {r s : ℕ} (U : ℕ → Measure Triangulation)
    (k p : ℕ) :
    U p (restartEvents U r s (k + 1) p) =
      U p (⋃ i : FailureHistory r s p, i.test (restartEvents U r s k i.q)) := by
  refine le_antisymm ?_ (measure_mono (restartEvents_raw_subset U k p))
  exact (measure_mono inter_subset_left).trans_eq (measure_toMeasurable _)

private theorem restartEvents_mass {r s : ℕ} (U : ℕ → Measure Triangulation)
    (hU : ∀ q, 1 ≤ q → IsUIPT q (U q)) (k p : ℕ) :
    U p (restartEvents U r s (k + 1) p) =
      ∑' i : FailureHistory r s p, U p (i.test univ) * U i.q (restartEvents U r s k i.q) := by
  rw [restartEvents_raw_mass,
    measure_iUnion₀ (fun i j he => (failureHistory_disjoint U hU he).mono
      (i.mono (subset_univ _)) (j.mono (subset_univ _)))
      (fun i => i.null U hU (restartEvents_measurable U r s k i.q))]
  exact tsum_congr fun i => i.mass U hU (restartEvents_measurable U r s k i.q)

private theorem restartEvents_contract {r s : ℕ} {a : ℝ≥0∞}
    (U : ℕ → Measure Triangulation) (hU : ∀ q, 1 ≤ q → IsUIPT q (U q))
    (ha : ∀ p, 1 ≤ p → U p (boundaryVolumeSmall r s) ≤ a) (k p : ℕ) (hp : 1 ≤ p) :
    U p (restartEvents U r s (k + 1) p) ≤ a * U p (restartEvents U r s k p) := by
  induction k generalizing p with
  | zero =>
    have : IsProbabilityMeasure (U p) := (hU p hp).1
    rw [restartEvents_raw_mass]
    change U p (⋃ i : FailureHistory r s p, i.test univ) ≤ a * U p univ
    rw [measure_univ, mul_one]
    exact (measure_mono (iUnion_subset fun i _ hv => i.small hv)).trans (ha p hp)
  | succ k ih =>
    rw [restartEvents_mass U hU (k + 1) p, restartEvents_mass U hU k p,
      ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun i => by
      rw [mul_left_comm a]
      exact mul_le_mul_right (ih i.q i.q_pos) _

private theorem restartEvents_cover {r s : ℕ}
    (U : ℕ → Measure Triangulation) (hU : ∀ q, 1 ≤ q → IsUIPT q (U q))
    (k p : ℕ) (hp : 1 ≤ p) :
    boundaryVolumeSmall (r * k) s ≤ᵐ[U p] restartEvents U r s k p := by
  classical
  induction k generalizing p with
  | zero => exact ae_of_all _ (fun _ _ => mem_univ _)
  | succ k ih =>
    let bad (i : FailureHistory r s p) :=
      boundaryVolumeSmall (r * k) s \ restartEvents U r s k i.q
    have hb (i : FailureHistory r s p) : MeasurableSet (bad i) :=
      (measurableSet_boundaryVolumeSmall _ _).diff (restartEvents_measurable U r s k i.q)
    have hzero (i : FailureHistory r s p) : ∀ᵐ V ∂U p, V ∉ i.test (bad i) := by
      apply ae_iff.mpr
      simp only [not_not]
      change U p (i.test (bad i)) = 0
      rw [i.mass U hU (hb i), ae_le_set.mp (ih i.q i.q_pos), mul_zero]
    filter_upwards [failureHistory_ae_cover (r := r) (s := s) hp U hU,
      ae_all_iff.mpr hzero] with V hV hgood hv
    have hv' : V ∈ boundaryVolumeSmall r s :=
      boundaryVolumeSmall_antitone s (by rw [Nat.mul_succ]; omega) hv
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hV hv')
    obtain ⟨b, hb', W, _, hinf, hf⟩ := markedTest_filling hi
    have hsmall : W ∈ boundaryVolumeSmall (r * k) s :=
      i.child_small hi (by simpa only [Nat.mul_succ, Nat.add_comm] using hv) hb' hf
    have hm : W ∈ restartEvents U r s k i.q := by
      by_contra hn
      exact hgood i (i.test_of_filling hi hb' (show W ∈ bad i from ⟨hsmall, hn⟩) hinf hf)
    exact restartEvents_raw_subset U k p (mem_iUnion.mpr ⟨i, i.test_of_filling hi hb' hm hinf hf⟩)

/-- The marked histories at radial stops supply the failure events for the UIPT block iteration. -/
theorem boundary_restarts {L s : ℕ} {a : ℝ≥0∞}
    (U : ℕ → Measure Triangulation) (hU : ∀ p, 1 ≤ p → IsUIPT p (U p))
    (ha : ∀ p, 1 ≤ p → U p (boundaryVolumeSmall (L * s) s) ≤ a) :
    ∃ E : ℕ → ℕ → Set Triangulation,
      (∀ k p, 1 ≤ p → U p (E (k + 1) p) ≤ a * U p (E k p)) ∧
      (∀ k p, 1 ≤ p → boundaryVolumeSmall ((L * s) * k) s ≤ᵐ[U p] E k p) ∧
      ∀ k p, E (k + 1) p ⊆ E k p :=
  ⟨restartEvents U (L * s) s, restartEvents_contract U hU ha, restartEvents_cover U hU,
    fun _ _ => inter_subset_right⟩

end LemmaH2
end PlanarMapsGrowthFragmentations
