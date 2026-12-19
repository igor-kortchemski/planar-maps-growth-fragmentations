/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Twigs.CellSystemRank
public import PlanarMapsGrowthFragmentations.Twigs.Coverage

/-!
# Ranked birth perimeters in a completed exploration
-/

@[expose] public section

open Set

namespace PlanarMapsGrowthFragmentations
namespace Lemma17Node

open Twigs

private noncomputable def daughterMark {T : Triangulation} (A : PeelingAlgorithm)
    (x : ℕ × List T.Dart) (k : ℕ) : ℕ :=
  ((A.daughterAt T x k).map fun y => y.2.length).getD 0

private noncomputable def daughterRank {T : Triangulation} (A : PeelingAlgorithm)
    (x : ℕ × List T.Dart) (j : ℕ) : ℕ :=
  (((A.daughters T x)[j]?).map fun y => y.2.length).getD 0

private theorem daughterRank_antitone {T : Triangulation} (A : PeelingAlgorithm)
    (x : ℕ × List T.Dart) : Antitone (daughterRank A x) := by
  classical
  have hs : (A.daughters T x).Pairwise fun a b => b.2.length ≤ a.2.length := by
    unfold PeelingAlgorithm.daughters
    apply List.Pairwise.imp (fun h => of_decide_eq_true h)
    apply List.pairwise_mergeSort
    · simp only [decide_eq_true_eq]
      exact fun _ _ _ hab hbc => hbc.trans hab
    · simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact fun _ _ => le_total _ _
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hij
  · rfl
  · by_cases hj : j < (A.daughters T x).length
    · have hi := hij.trans hj
      simpa only [daughterRank, getElem?_pos, hi, hj, Option.map_some, Option.getD_some]
        using List.Pairwise.rel_getElem_of_lt hi hj hs hij
    · simp [daughterRank, getElem?_neg, hj]

private theorem daughter_count {T : Triangulation} {A : PeelingAlgorithm} {x : ℕ × List T.Dart}
    (hx : ∃ k, A.twigFrom T x k = none) {m : ℕ} (hm : 0 < m) :
    {k | m ≤ daughterMark A x k}.encard = {j | m ≤ daughterRank A x j}.encard := by
  classical
  let S := {y : ℕ × List T.Dart | y ∈ A.daughters T x ∧ m ≤ y.2.length}
  suffices h : {k | m ≤ daughterMark A x k}.encard = S.encard ∧
      {j | m ≤ daughterRank A x j}.encard = S.encard from h.1.trans h.2.symm
  constructor
  · let K := {k | m ≤ daughterMark A x k}
    let f (k : ℕ) := (A.daughterAt T x k).getD (0, [])
    have hs (k : ℕ) (hk : k ∈ K) :
        A.daughterAt T x k = some (f k) ∧ m ≤ (f k).2.length := by
      change m ≤ ((A.daughterAt T x k).map fun y => y.2.length).getD 0 at hk
      cases h : A.daughterAt T x k with
      | none => simp [h, hm.not_ge] at hk
      | some y => simpa [f, h] using hk
    have hi : Set.InjOn f K := fun k hk l hl h =>
      daughterAt_inj (hs k hk).1 ((hs l hl).1.trans (congrArg some h.symm))
    have he : f '' K = S := by
      ext y
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨(mem_daughters_iff hx).mpr ⟨k, (hs k hk).1⟩, (hs k hk).2⟩
      · intro hy
        obtain ⟨k, hk⟩ := (mem_daughters_iff hx).mp hy.1
        exact ⟨k, by simpa [K, daughterMark, hk] using hy.2, by simp [f, hk]⟩
    rw [← he, hi.encard_image]
  · let K := {j | m ≤ daughterRank A x j}
    let f (j : ℕ) := ((A.daughters T x)[j]?).getD (0, [])
    have hs (j : ℕ) (hj : j ∈ K) :
        j < (A.daughters T x).length ∧ m ≤ (f j).2.length := by
      change m ≤ (((A.daughters T x)[j]?).map fun y => y.2.length).getD 0 at hj
      by_cases hj' : j < (A.daughters T x).length
      · exact ⟨hj', by simpa [f, getElem?_pos, hj'] using hj⟩
      · simp [getElem?_neg, hj', hm.not_ge] at hj
    have hi : Set.InjOn f K := by
      intro i hi j hj h
      have hi' := (hs i hi).1
      have hj' := (hs j hj).1
      exact (daughters_nodup A x).getElem_inj.mp
        (by simpa only [f, getElem?_pos, hi', hj', Option.getD_some] using h)
    have he : f '' K = S := by
      ext y
      constructor
      · rintro ⟨j, hj, rfl⟩
        have hj' := (hs j hj).1
        exact ⟨by simp [f, getElem?_pos, hj'], (hs j hj).2⟩
      · intro hy
        obtain ⟨j, hj, he⟩ := List.getElem_of_mem hy.1
        exact ⟨j, by simpa [K, daughterRank, getElem?_pos, hj, he] using hy.2,
          by simp [f, getElem?_pos, hj, he]⟩
    rw [← he, hi.encard_image]

/-- In a completed map exploration a daughter's birth perimeter is her mother's ranked mark. -/
theorem twig_birth_eq_rankedDaughter {T : Triangulation} {A : PeelingAlgorithm}
    (hE : Ends A T) (u : Ulam) (j : ℕ) :
    (A.cycle T (j :: u) 0).length =
      rankedDaughter (fun k => ((A.cycle T u k).length, A.daughterSize T u k)) j := by
  cases hx : A.twigStart T u with
  | none =>
    have hz : ∀ k, A.daughterSize T u k = 0 := by
      simp [PeelingAlgorithm.daughterSize, hx]
    have ha : Antitone fun k => (((A.cycle T u k).length, A.daughterSize T u k)).2 :=
      fun i j _ => by simp [hz]
    rw [rankedDaughter_eq_of_antitone _ ha]
    simp [PeelingAlgorithm.cycle, PeelingAlgorithm.twigStart, hx, hz]
  | some x =>
    let w (k : ℕ) := ((A.cycle T u k).length, A.daughterSize T u k)
    let v (k : ℕ) := (0, daughterRank A x k)
    have hEnd : ∃ k, A.twigFrom T x k = none := by
      obtain ⟨N, hN⟩ := hE
      exact ⟨N, twigFrom_eq_none hN (twigStart_recorded hx)⟩
    change (A.cycle T (j :: u) 0).length = rankedDaughter w j
    rw [rankedDaughter_congr_count w v (fun m hm => ?_) j,
      rankedDaughter_eq_of_antitone v (daughterRank_antitone A x)]
    · simp only [PeelingAlgorithm.cycle, PeelingAlgorithm.twigStart, hx, Option.bind_some]
      unfold v daughterRank
      cases (A.daughters T x)[j]? <;> rfl
    · simpa only [w, v, PeelingAlgorithm.daughterSize, hx, Option.bind_some, daughterMark]
        using daughter_count hEnd hm

end Lemma17Node
end PlanarMapsGrowthFragmentations
