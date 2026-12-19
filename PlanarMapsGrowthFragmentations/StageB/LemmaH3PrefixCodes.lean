/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaH3PrefixPeel
public import PlanarMapsGrowthFragmentations.StageB.LemmaH1Encoding
public import PlanarMapsGrowthFragmentations.StageB.AnnulusConeIso
public import PlanarMapsGrowthFragmentations.Proofs.Proposition3FiniteStep

/-!
# H1 codes as marked fillings

The bounded classes in the H1 code retain the rooted fillings, the mark
and the order of the holes produced by the actual peeling operation.
-/

@[expose] public section

open scoped Classical

namespace PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus

open PeelingD2 WithHoles

/-- In the growth code, the annular class fills the only new hole and
its mark maps to the original mark. -/
theorem peelCode_growth_marked {m k p : ℕ} {a : BoundedAnnuli (m + 1) k p}
    {b : BoundedAnnuli m (k + 1) p} (he : peelCode a = .inr (.inl b)) :
    let A := boundedRep a
    let D := boundedRep b
    ∃ (c : List A.coneDisk.Dart) (G : D.coneDisk.Dart → A.coneDisk.Dart),
      ((start A.coneDisk.toRootedMap).peel A.coneDisk.root).holes = [c] ∧
      FillingMap c D.coneDisk G ∧ G D.coneMark = A.coneMark := by
  obtain ⟨h, hi⟩ := peelCode_growth_child he
  obtain ⟨c, G, hc, hG, hm⟩ := (boundedRep a).coneDisk_grow_marked h
  obtain ⟨e, hmark⟩ := exists_coneIso_of_iso hi
  refine ⟨c, G ∘ e.darts.symm, hc, hG.of_iso e, ?_⟩
  exact (congrArg G (e.darts.symm_apply_eq.mpr hmark.symm)).trans hm

/-- The Boolean in the split code locates the annular class in the ordered
list of children. The other class is the ordinary sibling filling. -/
theorem peelCode_split_marked {m k p : ℕ} {a : BoundedAnnuli (m + 1) k p}
    {b : SplitCode m k p} (he : peelCode a = .inr (.inr b)) :
    let A := boundedRep a
    let D := boundedRep b.2.2.1
    let S := Quotient.out b.2.2.2.2.val
    ∃ (c d : List A.coneDisk.Dart) (G : D.coneDisk.Dart → A.coneDisk.Dart),
      ((start A.coneDisk.toRootedMap).peel A.coneDisk.root).holes =
        (if b.2.1 then [d, c] else [c, d]) ∧
      FillingMap c D.coneDisk G ∧ G D.coneMark = A.coneMark ∧ A.coneDisk.IsFilling d S := by
  obtain ⟨g, h, hD, hS, hside⟩ := peelCode_split_children he
  let A := boundedRep a
  let D := boundedRep b.2.2.1
  let S := Quotient.out b.2.2.2.2.val
  have transport {P : Annulus} {V : Triangulation} (hD : P.Iso D) (hV : V.Iso S)
      {c d : List A.coneDisk.Dart} {G : P.coneDisk.Dart → A.coneDisk.Dart}
      (hG : FillingMap c P.coneDisk G) (hm : G P.coneMark = A.coneMark)
      (hv : A.coneDisk.IsFilling d V) :
      ∃ F, FillingMap c D.coneDisk F ∧ F D.coneMark = A.coneMark ∧ A.coneDisk.IsFilling d S := by
    obtain ⟨e, hmark⟩ := exists_coneIso_of_iso hD
    obtain ⟨f⟩ := Counting.iso_mapIso hV
    obtain ⟨F, hF⟩ := isFilling_iff.mp hv
    exact ⟨G ∘ e.darts.symm, hG.of_iso e,
      (congrArg G (e.darts.symm_apply_eq.mpr hmark.symm)).trans hm, (hF.of_iso f).isFilling⟩
  by_cases ho : PercolationLooptrees.Peeling.sP A.deleted g A.remainingOuterRoot
  · rw [splitAnnulus, dite_eq_left ho] at hD
    rw [splitDisk, dite_eq_left ho] at hS
    obtain ⟨d, c, G, hc, hv, hG, hm⟩ := coneDisk_split_first h ho
    obtain ⟨F, hF, hm', hv'⟩ := transport hD hS hG hm hv
    have hb : b.2.1 = true := hside.trans (decide_eq_true ho)
    exact ⟨c, d, F, by simp [hb, hc], hF, hm', hv'⟩
  · rw [splitAnnulus, dite_eq_right ho] at hD
    rw [splitDisk, dite_eq_right ho] at hS
    obtain ⟨c, d, G, hc, hG, hm, hv⟩ := coneDisk_split_second h ho
    obtain ⟨F, hF, hm', hv'⟩ := transport hD hS hG hm hv
    have hb : b.2.1 = false := hside.trans (decide_eq_false ho)
    exact ⟨c, d, F, by simp [hb, hc], hF, hm', hv'⟩

set_option backward.isDefEq.respectTransparency false in
/-- The shifted bounded representative describes the actual successor holes
of an exploration prefix, with a mark-preserving embedding. -/
theorem peel_bounded_marked {m k p : ℕ} (a : BoundedAnnuli m k p)
    {T : Triangulation} {H : WithHoles T.toRootedMap} (hH : H.Reachable)
    {L R : List (List T.Dart)} {c : List T.Dart} (hc : H.holes = L ++ c :: R)
    {G : (boundedRep a).coneDisk.Dart → T.Dart}
    (hG : FillingMap c (boundedRep a).coneDisk G) {i : ℕ} (hi : i < c.length) :
    let B := boundedRep (shiftBoundedInnerEquiv i a)
    let J := (start B.coneDisk.toRootedMap).peel B.coneDisk.root
    ∃ E : B.coneDisk.Dart → T.Dart,
      (H.peel c[i]).holes = L ++ J.holes.map (List.map E) ++ R ∧
      E B.coneMark = G (boundedRep a).coneMark ∧
      ∀ b ∈ J.holes, ∀ (s : Triangulation) [Finite s.Dart] (F : s.Dart → B.coneDisk.Dart),
        FillingMap b s F → FillingMap (b.map E) s (E ∘ F) := by
  let A := boundedRep a
  let D := A.shiftInner i
  let B := boundedRep (shiftBoundedInnerEquiv i a)
  let J := (start B.coneDisk.toRootedMap).peel B.coneDisk.root
  have hiso : B.Iso D := Quotient.exact (Quotient.out_eq (shiftBoundedInnerEquiv i a).2.1.val)
  obtain ⟨e, he⟩ := exists_coneIso_of_iso hiso
  have hh := (RootStep.map_root_peel e).2
  have hstep := A.peel_marked_holes hH hc hG hi
  refine ⟨G ∘ e.darts, ?_, congrArg G he, ?_⟩
  · rw [hstep.1, ← hh, List.map_map]
    exact congrArg (fun l => L ++ l ++ R)
      (List.map_congr_left fun _ _ => List.map_map)
  · intro b hb s _ F hF
    have hJ : J.Reachable :=
      .peel _ _ .start ⟨_, List.mem_singleton_self _, RootStep.root_mem_boundary _⟩
    obtain ⟨S, hS⟩ := reachableRegions B.coneDisk J hJ
    have hE := hS.encloses (valid_of_reachable hJ).external hb
    have hDb : b.map e.darts ∈ ((start D.coneDisk.toRootedMap).peel D.coneDisk.root).holes :=
      hh ▸ List.mem_map_of_mem hb
    have : Finite D.coneDisk.Dart := inferInstanceAs (Finite D.ConeDart)
    have hF' : FillingMap (b.map e.darts) s (e.darts ∘ F) :=
      fillingMap_of_embedding (e.darts.injective.comp (hF.injective hE))
        (List.map_map.symm.trans (congrArg (List.map e.darts) hF.boundary))
        (fun d => (congrArg e.darts (hF.edge d)).trans (e.edge _))
        (fun d hd => (congrArg e.darts (hF.face d hd)).trans (e.face _))
    have h := hstep.2 _ hDb s _ hF'
    rwa [List.map_map] at h

/-- A growth code transports the marked fill to the next actual exploration state. -/
theorem explore_growth_code {m k p : ℕ} (a : BoundedAnnuli (m + 1) k p)
    {T : Triangulation} (P : PeelingAlgorithm) (n : ℕ)
    {L R : List (List T.Dart)} {c : List T.Dart}
    (hc : (P.explore T n).holes = L ++ c :: R)
    {G : (boundedRep a).coneDisk.Dart → T.Dart}
    (hG : FillingMap c (boundedRep a).coneDisk G) {i : ℕ} (hi : i < c.length)
    (hd : P.next T (P.explore T n) = some c[i]) {b : BoundedAnnuli m (k + 1) p}
    (hb : peelCode (shiftBoundedInnerEquiv i a) = .inr (.inl b)) :
    let D := boundedRep b
    ∃ (d : List T.Dart) (F : D.coneDisk.Dart → T.Dart),
      (P.explore T (n + 1)).holes = L ++ d :: R ∧
      FillingMap d D.coneDisk F ∧ F D.coneMark = G (boundedRep a).coneMark := by
  obtain ⟨E, hstep, hmark, hfill⟩ := peel_bounded_marked a (explore_reachable P T n) hc hG hi
  obtain ⟨d, F, hholes, hF, hm⟩ := peelCode_growth_marked hb
  have : Finite (boundedRep b).coneDisk.Dart := inferInstanceAs (Finite (boundedRep b).ConeDart)
  have hmem := hholes.symm ▸ List.mem_singleton_self d
  refine ⟨d.map E, E ∘ F, ?_, hfill d hmem _ F hF, (congrArg E hm).trans hmark⟩
  rw [Proposition3Finite.explore_succ_of_next P T n hd, hstep, hholes]
  simp

/-- A split code transports the marked and ordinary fillings to their ordered
positions in the next actual exploration state. -/
theorem explore_split_code {m k p : ℕ} (a : BoundedAnnuli (m + 1) k p)
    {T : Triangulation} (P : PeelingAlgorithm) (n : ℕ)
    {L R : List (List T.Dart)} {c : List T.Dart}
    (hc : (P.explore T n).holes = L ++ c :: R)
    {G : (boundedRep a).coneDisk.Dart → T.Dart}
    (hG : FillingMap c (boundedRep a).coneDisk G) {i : ℕ} (hi : i < c.length)
    (hd : P.next T (P.explore T n) = some c[i]) {b : SplitCode m k p}
    (hb : peelCode (shiftBoundedInnerEquiv i a) = .inr (.inr b)) :
    let D := boundedRep b.2.2.1
    let S := Quotient.out b.2.2.2.2.val
    ∃ (d e : List T.Dart) (F : D.coneDisk.Dart → T.Dart),
      (P.explore T (n + 1)).holes = L ++ (if b.2.1 then [e, d] else [d, e]) ++ R ∧
      FillingMap d D.coneDisk F ∧ F D.coneMark = G (boundedRep a).coneMark ∧
      T.IsFilling e S := by
  obtain ⟨E, hstep, hmark, hfill⟩ := peel_bounded_marked a (explore_reachable P T n) hc hG hi
  obtain ⟨d, e, F, hholes, hF, hm, hS⟩ := peelCode_split_marked hb
  have : Finite (boundedRep b.2.2.1).coneDisk.Dart :=
    inferInstanceAs (Finite (boundedRep b.2.2.1).ConeDart)
  have : Finite (Quotient.out b.2.2.2.2.val).Dart := (Counting.out_spec b.2.2.2.2).1
  obtain ⟨V, hV⟩ := isFilling_iff.mp hS
  have hmem : d ∈ (if b.2.1 then [e, d] else [d, e]) := by split <;> simp
  have hmem' : e ∈ (if b.2.1 then [e, d] else [d, e]) := by split <;> simp
  refine ⟨d.map E, e.map E, E ∘ F, ?_, hfill d (hholes.symm ▸ hmem) _ F hF,
    (congrArg E hm).trans hmark, (hfill e (hholes.symm ▸ hmem') _ V hV).isFilling⟩
  rw [Proposition3Finite.explore_succ_of_next P T n hd, hstep, hholes]
  split <;> rfl

end PlanarMapsGrowthFragmentations.StageB.Corollary26.Annulus
