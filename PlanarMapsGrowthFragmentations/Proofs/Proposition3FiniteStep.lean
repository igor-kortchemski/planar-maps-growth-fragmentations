/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition3FiniteLists

/-!
# Reduction of an exploration step to the peeled polygon
-/

@[expose] public section

open Set MeasureTheory
open scoped Classical ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Proposition3Finite

open PeelingD2 WithHoles Counting RootStep

/-- The list version of the event specifying a state and restrictions on its fillings. -/
def historyEvent (A : PeelingAlgorithm) (n : ℕ) {T : RootedMap} (h : WithHoles T)
    (Bs : List (Set Triangulation)) : Set Triangulation :=
  {U | h.Same (A.explore U n) ∧ HasFillings U (A.explore U n).holes Bs}

theorem explore_succ_of_next (A : PeelingAlgorithm) (U : Triangulation) (n : ℕ)
    {d : U.Dart} (hd : A.next U (A.explore U n) = some d) :
    A.explore U (n + 1) = (A.explore U n).peel d := by
  rw [PeelingAlgorithm.explore, hd]

theorem explore_succ_of_stop (A : PeelingAlgorithm) (U : Triangulation) (n : ℕ)
    (hd : A.next U (A.explore U n) = none) :
    A.explore U (n + 1) = A.explore U n := by
  rw [PeelingAlgorithm.explore, hd]

/-- At a stopped state the history and its filling restrictions persist for another step. -/
theorem historyEvent_stop (hR : ReachableRegions) (A : PeelingAlgorithm) (T : Triangulation)
    (n : ℕ) (hn : A.next T (A.explore T n) = none) (Bs : List (Set Triangulation)) :
    historyEvent A (n + 1) (A.explore T (n + 1)) Bs =
      historyEvent A n (A.explore T n) Bs := by
  ext U
  have hstop (hs : (A.explore T n).Same (A.explore U n)) :
      A.explore U (n + 1) = A.explore U n := by
    obtain ⟨f, hf⟩ := hs
    apply explore_succ_of_stop
    rw [A.next_eq T U _ _ _ (explore_reachable A T n) (explore_reachable A U n) hf, hn]
    rfl
  constructor
  · intro h
    have hs := explore_same_of_le hR A h.1 n (Nat.le_succ n)
    exact ⟨hs, hstop hs ▸ h.2⟩
  · intro h
    have he := hstop h.1
    exact ⟨by rw [explore_succ_of_stop A T n hn, he]; exact h.1, he.symm ▸ h.2⟩

private theorem hasFillings_map_iff {T t : Triangulation} {G : t.Dart → T.Dart}
    {N : List (List t.Dart)} {Bs : List (Set Triangulation)}
    (hG : ∀ b ∈ N, ∀ s : Triangulation, T.IsFilling (b.map G) s ↔ t.IsFilling b s) :
    HasFillings T (N.map (List.map G)) Bs ↔ HasFillings t N Bs := by
  unfold HasFillings
  rw [List.forall₂_map_left_iff]
  simp only [List.forall₂_iff_get]
  refine and_congr_right fun _ => ?_
  exact ⟨fun h i hi hj => (exists_congr fun s => and_congr_right fun _ =>
      hG _ (List.getElem_mem hi) s).mp (h i hi hj),
    fun h i hi hj => (exists_congr fun s => and_congr_right fun _ =>
      hG _ (List.getElem_mem hi) s).mpr (h i hi hj)⟩

theorem fillings_after_iff (hR : ReachableRegions)
    {T : Triangulation} {H : WithHoles T.toRootedMap} (hH : H.Reachable)
    {L R : List (List T.Dart)} {c : List T.Dart} (hholes : H.holes = L ++ c :: R)
    {k : ℕ} (hk : k < c.length) {E : Event} {P Bs Q : List (Set Triangulation)}
    (hP : L.length = P.length) (hB : (replacementPerimeters c.length E).length = Bs.length)
    (he : event c[k] (after c[k] c) = E) :
    HasFillings T (H.peel c[k]).holes (P ++ Bs ++ Q) →
      HasFillings T H.holes (P ++ stepEvent c.length k E Bs :: Q) := by
  intro hf
  have hc : c ∈ H.holes := hholes ▸ List.mem_append_right _ List.mem_cons_self
  obtain ⟨t, ht, hq, -⟩ := exists_filling_unique hR hH hc
  obtain ⟨G, hG, -, hpeel⟩ := exists_peel_filling hR hH hholes ht
  have hk' : k < t.boundary.length := by simpa [length_boundary, hq] using hk
  let d := t.boundary[k]
  have hd : G d = c[k] := by
    dsimp [d]
    rw [getElem_boundary, hG.contour_apply hk]
  have hm : d ∈ t.boundary := List.getElem_mem hk'
  obtain ⟨he', hh, hgf⟩ := hpeel d hm
  rw [hd] at he' hh
  have hE : event d (after d t.boundary) = E := he'.symm.trans he
  let N := ((start t.toRootedMap).peel d).holes
  have hl : N.length = Bs.length := by
    have hp := replacement_perimeters _ hm E hE
    rw [← holes_start_peel hm] at hp
    have hh := congrArg List.length hp
    simpa [N, hq, length_boundary, hB] using hh
  rw [hh, List.append_assoc, List.append_assoc, HasFillings, forall₂_append_iff hP,
    forall₂_append_iff (by simpa using hl)] at hf
  have hb : HasFillings t N Bs := (hasFillings_map_iff hgf).mp hf.2.1
  rw [hholes]
  exact List.rel_append hf.1
    (.cons ⟨t, ⟨hq, d, List.getElem?_eq_getElem hk', hE, hb⟩, ht⟩ hf.2.2)

theorem fillings_before_iff (hR : ReachableRegions)
    {T : Triangulation} {H : WithHoles T.toRootedMap} (hH : H.Reachable)
    {L R : List (List T.Dart)} {c : List T.Dart} (hholes : H.holes = L ++ c :: R)
    {k : ℕ} (hk : k < c.length) {E : Event} {P Bs Q : List (Set Triangulation)}
    (hP : L.length = P.length) :
    HasFillings T H.holes (P ++ stepEvent c.length k E Bs :: Q) →
      event c[k] (after c[k] c) = E ∧
        HasFillings T (H.peel c[k]).holes (P ++ Bs ++ Q) := by
  intro hf
  rw [hholes, HasFillings, forall₂_append_iff hP, List.forall₂_cons] at hf
  obtain ⟨hp, ⟨t, ⟨hq, d, hd, he, hb⟩, ht⟩, hr⟩ := hf
  obtain ⟨G, hG, -, hpeel⟩ := exists_peel_filling hR hH hholes ht
  have hk' : k < t.boundary.length := by simpa [length_boundary, hq] using hk
  have hdk : d = t.boundary[k] := Option.some.inj (hd.symm.trans (List.getElem?_eq_getElem hk'))
  have hGd : G d = c[k] := by rw [hdk, getElem_boundary, hG.contour_apply hk]
  obtain ⟨he', hh, hgf⟩ := hpeel d (List.mem_iff_getElem?.mpr ⟨k, hd⟩)
  rw [hGd] at he' hh
  refine ⟨he'.trans he, ?_⟩
  rw [hh, HasFillings, List.append_assoc, List.append_assoc]
  refine List.rel_append hp (List.rel_append ?_ hr)
  exact (hasFillings_map_iff hgf).mpr hb

/-- When the algorithm peels, the extra conditions are precisely a one-step event in the filling
of its selected hole. -/
theorem historyEvent_peel (hR : ReachableRegions) (A : PeelingAlgorithm)
    (T : Triangulation) (n : ℕ)
    {L R : List (List T.Dart)} {c : List T.Dart} (hh : (A.explore T n).holes = L ++ c :: R)
    {k : ℕ} (hk : k < c.length) (hn : A.next T (A.explore T n) = some c[k])
    {P Bs Q : List (Set Triangulation)} (hP : L.length = P.length)
    {E : Event} (he : event c[k] (after c[k] c) = E)
    (hB : (replacementPerimeters c.length E).length = Bs.length) :
    historyEvent A (n + 1) (A.explore T (n + 1)) (P ++ Bs ++ Q) =
      historyEvent A n (A.explore T n) (P ++ stepEvent c.length k E Bs :: Q) := by
  ext U
  have hT := explore_reachable A T n
  have hU := explore_reachable A U n
  have hc : c ∈ (A.explore T n).holes := hh ▸ List.mem_append_right _ List.mem_cons_self
  have hd : c[k] ∈ c := List.getElem_mem hk
  have carry (hs : (A.explore T n).Same (A.explore U n)) :
      U ∈ historyEvent A (n + 1) (A.explore T (n + 1)) (P ++ Bs ++ Q) ↔
      U ∈ historyEvent A n (A.explore T n) (P ++ stepEvent c.length k E Bs :: Q) := by
    obtain ⟨f, hf⟩ := hs
    let a := across f
    let c' := c.map a
    have hk' : k < c'.length := by simpa [c'] using hk
    have hd' : c'[k] = a c[k] := List.getElem_map ..
    have hh' : (A.explore U n).holes = L.map (List.map a) ++ c' :: R.map (List.map a) := by
      rw [hf.holes, hh, List.map_append, List.map_cons]
    have hn' : A.next U (A.explore U n) = some c'[k] := by
      rw [A.next_eq T U _ _ _ hT hU hf, hn, hd']
      rfl
    have hs' : (A.explore T (n + 1)).Same (A.explore U (n + 1)) ↔
        event c'[k] (after c'[k] c') = E := by
      rw [explore_succ_of_next A T n hn, explore_succ_of_next A U n hn', hd']
      exact (same_peel_iff_event hR hT hU hf hc hd).trans
        (by rw [he]; exact eq_comm)
    have hP' : (L.map (List.map a)).length = P.length := by simpa
    have hB' : (replacementPerimeters c'.length E).length = Bs.length := by simpa [c']
    have hstep : stepEvent c'.length k E Bs = stepEvent c.length k E Bs := by
      simp only [c', List.length_map]
    constructor
    · intro h
      refine ⟨⟨f, hf⟩, ?_⟩
      have hf' := h.2
      rw [explore_succ_of_next A U n hn'] at hf'
      rw [← hstep]
      exact fillings_after_iff hR hU hh' hk' hP' hB' (hs'.mp h.1) hf'
    · intro h
      have hf' := h.2
      rw [← hstep] at hf'
      obtain ⟨hev, hfill⟩ := fillings_before_iff hR hU hh' hk' hP' hf'
      exact ⟨hs'.mpr hev, by rw [explore_succ_of_next A U n hn']; exact hfill⟩
  exact ⟨fun h => (carry (explore_same_of_le hR A h.1 n (Nat.le_succ n))).mp h,
    fun h => (carry h.1).mpr h⟩

end Proposition3Finite
end PlanarMapsGrowthFragmentations
