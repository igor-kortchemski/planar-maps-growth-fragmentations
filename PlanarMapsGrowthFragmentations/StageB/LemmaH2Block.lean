/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaH2Filling

/-!
# The finite-hole branch of a stopped UIPT block
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace LemmaH2

open PeelingD2 Proposition3Infinite Proposition3Finite

/-- Two tests on distinct holes factor on a marked history. One test is in the
continuing UIPT and the other is in the finite filling. -/
theorem marked_two_tests (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ)
    (j i : Fin (A.explore T n).holes.length) (hij : i ≠ j)
    (U : ℕ → Measure Triangulation) (hU : ∀ q, 1 ≤ q → IsUIPT q (U q))
    {C F : Set Triangulation} (hC : MeasurableSet C) (hF : MeasurableSet F) :
    let ℓ : Fin (A.explore T n).holes.length → ℕ := fun i => (A.explore T n).holes[i].length
    let B (k : ℕ) := if k = i.val then F else if k = j.val then C else univ
    U T.perimeter (markedFillingEvent A T n j B) =
      U T.perimeter (markedFillingEvent A T n j (fun _ => univ)) *
        boltzmann (ℓ i) F * U (ℓ j) C := by
  classical
  intro ℓ B
  have hB (k : ℕ) : MeasurableSet (B k) := by
    by_cases h : k = i.val
    · simpa only [B, ite_eq_left h] using hF
    · by_cases h' : k = j.val
      · simpa only [B, ite_eq_right h, ite_eq_left h'] using hC
      · simpa only [B, ite_eq_right h, ite_eq_right h'] using MeasurableSet.univ
  let I := Fin (A.explore T n).holes.length
  have hlen (k : I) : 1 ≤ ℓ k :=
    List.length_pos_iff.mpr ((valid_of_reachable (explore_reachable A T n)).nonempty
      _ (List.getElem_mem k.isLt))
  let f (k : I) := if k = j then U (ℓ k) (B k) else boltzmann (ℓ k) (B k)
  have hi : f i = boltzmann (ℓ i) F := by simp only [f, B, ite_eq_right hij, ite_true]
  have hj : f j = U (ℓ j) C := by
    have hne : j.val ≠ i.val := fun e => hij (Fin.ext e.symm)
    simp only [f, B, ite_eq_right hne, ite_true]
  have hprod : ∏ k : I, f k = boltzmann (ℓ i) F * U (ℓ j) C := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), hj]
    congr 1
    rw [Finset.prod_eq_single i, hi]
    · intro k hk hki
      have hkj := Finset.ne_of_mem_erase hk
      have : IsProbabilityMeasure (boltzmann (ℓ k)) := boltzmannProbability _ (hlen k)
      have ki : k.val ≠ i.val := fun e => hki (Fin.ext e)
      have kj : k.val ≠ j.val := fun e => hkj (Fin.ext e)
      simp only [f, B, ite_eq_right hkj, ite_eq_right ki, ite_eq_right kj, measure_univ]
    · intro hn
      exact False.elim (hn (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩))
  have hd := marked_filling_density A T n j U hU B hB
  change _ = _ * (∏ k : I, f k) at hd
  rw [marked_filling_univ A T n j U hU, hd, hprod]
  ac_rfl

/-- A side filling whose boundary is low and which passes B2 certifies large volume in
the original boundary neighborhood. The test only inspects the designated finite hole. -/
theorem marked_boundary_volume_success (A : PeelingAlgorithm) (T : Triangulation) (n s r h : ℕ)
    (j i : Fin (A.explore T n).holes.length) (hij : i ≠ j)
    (U : ℕ → Measure Triangulation) (hU : ∀ p, 1 ≤ p → IsUIPT p (U p))
    {c : ℝ} (hc : ENNReal.ofReal c ≤
      boltzmann (A.explore T n).holes[i].length
        (largeFilling (A.explore T n).holes[i].length (s ^ 4) h))
    (hbound : ∀ V, (A.explore T n).Same (A.explore V n) →
      ∀ C : List V.Dart, (A.explore V n).holes[i.val]? = some C →
        ∀ d ∈ C, V.height (V.origin d) ≤ r) :
    let S := markedFillingEvent A T n j (fun _ => univ)
    U T.perimeter S * ENNReal.ofReal c ≤ U T.perimeter (S ∩ (boundaryVolumeSmall (r + h) s)ᶜ) := by
  intro S
  let F := largeFilling (A.explore T n).holes[i].length (s ^ 4) h
  let B (k : ℕ) := if k = i.val then F else univ
  have hm := marked_two_tests A T n j i hij U hU (C := univ) (F := F)
    MeasurableSet.univ (measurableSet_largeFilling _ _ _)
  have he : (fun k : ℕ => if k = i.val then F else if k = j.val then univ else univ) = B := by
    funext k
    simp [B]
  have hpos : 1 ≤ (A.explore T n).holes[j].length :=
    List.length_pos_iff.mpr ((valid_of_reachable (explore_reachable A T n)).nonempty
      _ (List.getElem_mem j.isLt))
  have := (hU _ hpos).1
  dsimp only at hm
  rw [he, measure_univ, mul_one] at hm
  refine (mul_le_mul_right hc (U T.perimeter S)).trans (hm.symm.le.trans (measure_mono ?_))
  intro V hV
  have hprefix : V ∈ S := by
    refine ⟨hV.1, fun l C hC => ?_⟩
    obtain ⟨F', hF', hf⟩ := hV.2 l C hC
    refine ⟨F', ?_, hf⟩
    by_cases hj : l = j.val
    · simp only [ite_eq_left hj] at hF' ⊢
      exact ⟨mem_univ _, hF'.2⟩
    · simp [hj]
  have hi : i.val < (A.explore V n).holes.length := (same_hole_count hV.1) ▸ i.isLt
  let C := (A.explore V n).holes[i.val]'hi
  have hC : (A.explore V n).holes[i.val]? = some C := List.getElem?_eq_getElem hi
  obtain ⟨V', hV', hf⟩ := hV.2 i.val C hC
  have hneq : i.val ≠ j.val := fun e => hij (Fin.ext e)
  have htest : V' ∈ F := by simpa only [ite_eq_right hneq, B, ite_true] using hV'
  have hreach := explore_reachable A V n
  obtain ⟨_, hR⟩ := reachableRegions V _ hreach
  have henc := hR.encloses (valid_of_reachable hreach).external (List.mem_of_getElem? hC)
  refine ⟨hprefix, fun hbad => htest.2.2.1.not_ge ?_⟩
  exact (filling_volume_le_boundary_ball henc hf (hbound V hV.1 C hC) htest.2.2.2).trans hbad

end LemmaH2
end PlanarMapsGrowthFragmentations
