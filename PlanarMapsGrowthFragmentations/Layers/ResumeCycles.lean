/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.ResumeLevel

/-!
# Lost cycles at the level crossing of a resumed exploration
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace Proposition15Node

open WithHoles PeelingD2

variable {T : Triangulation} {r : ℕ}
  {H J K : WithHoles T.toRootedMap} {R S Q : List T.Dart → Set T.Face}

private theorem equal_cycle_of_successor {c q : List T.Dart} (hc : SimpleCycle c)
    (hq : SimpleCycle q) {d : T.Dart} (hd : d ∈ c) (hd' : d ∈ q)
    (hstep : ∀ e ∈ c, e ∈ q → c.formPerm e = q.formPerm e) :
    {e | e ∈ c} = {e | e ∈ q} := by
  have hp (k : ℕ) : (c.formPerm ^ k) d = (q.formPerm ^ k) d ∧
      (c.formPerm ^ k) d ∈ c ∧ (q.formPerm ^ k) d ∈ q := by
    induction k with
    | zero => exact ⟨rfl, hd, hd'⟩
    | succ k ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      refine ⟨(hstep _ ih.2.1 (ih.1.symm ▸ ih.2.2)).trans (congrArg q.formPerm ih.1),
        List.formPerm_apply_mem_of_mem ih.2.1, List.formPerm_apply_mem_of_mem ih.2.2⟩
  ext e
  constructor
  · intro he
    obtain ⟨k, hk⟩ := (List.Nodup.isCycleOn_formPerm hc.nodup).exists_pow_eq'
      (List.finite_toSet c) hd he
    exact ((hp k).1.symm.trans hk) ▸ (hp k).2.2
  · intro he
    obtain ⟨k, hk⟩ := (List.Nodup.isCycleOn_formPerm hq.nodup).exists_pow_eq'
      (List.finite_toSet q) hd' he
    exact ((hp k).1.trans hk) ▸ (hp k).2.1

private theorem equal_cycle_of_subset {c q : List T.Dart} (hc : SimpleCycle c)
    (hq : SimpleCycle q) {d : T.Dart} (hd : d ∈ c) (hsub : c ⊆ q) :
    {e | e ∈ c} = {e | e ∈ q} := by
  apply equal_cycle_of_successor hc hq hd (hsub hd)
  intro e he he'
  exact hq.origin_injOn (hsub (List.formPerm_apply_mem_of_mem he))
    (List.formPerm_apply_mem_of_mem he') ((hc.origin_formPerm he).trans
      (hq.origin_formPerm he').symm)

private theorem next_turn {d e : T.Dart} (he : T.origin (T.face d) = T.origin e) :
    ∃ k : ℕ, (T.vertex ^ k) (T.face d) = e := by
  have hs : T.vertex.IsCycleOn {z | T.vertex.SameCycle (T.face d) z} :=
    ⟨T.vertex.bijOn (fun a => Equiv.Perm.sameCycle_apply_right),
      fun a ha b hb => ha.symm.trans hb⟩
  exact hs.exists_pow_eq' (T.locallyFinite (T.face d)) (Equiv.Perm.SameCycle.refl _ _)
    (show e ∈ {z | T.vertex.SameCycle (T.face d) z} from Quotient.exact he)

/-- A ball hole whose darts are still on holes of a later state survives as a single hole
if the later state has revealed none of its interior faces. -/
theorem retained_cycle (hb : BallState r K) (hr : IsRegions K R) (hv : Valid K)
    (hs : IsRegions J S) (hj : Valid J) (hfaces : T.ballFaces r ⊆ J.faces)
    {c : List T.Dart} (hc : c ∈ K.holes) (hholes : ∀ e ∈ c, OnHole J e)
    (hinside : Disjoint (R c) J.faces) :
    ∃ q ∈ J.holes, {e | e ∈ c} = {e | e ∈ q} := by
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil c (hv.nonempty c hc)
  obtain ⟨q, hq, hdq⟩ := hholes d hd
  refine ⟨q, hq, equal_cycle_of_successor (hr.simple c hc) (hs.simple q hq) hd hdq ?_⟩
  intro e he heq
  rw [← hb.ballNext_eq hr hv hc he]
  by_cases hedge : T.edge e ∈ T.ballDarts r
  · rw [RootedMap.ballNext, ite_eq_left hedge]
    have he' : e ∈ J.sides := by
      exact hfaces (by simpa only [T.edge_edge] using hedge.1)
    exact (hs.simple q hq).origin_injOn ((hs.side_iff_opposite_mem hj hq heq).mp he')
      (List.formPerm_apply_mem_of_mem heq) ((hs.simple q hq).origin_formPerm heq).symm
  · have hnot : T.edge e ∉ c := fun he' => hedge ((hb.mem_ballDarts_iff hr hv).mpr ⟨c, hc, he'⟩)
    have hreg := ((hr.bound c hc e).mpr ⟨he, hnot⟩).1
    have hex : ∃ k : ℕ, (T.vertex ^ k) (T.face e) ∈ T.ballDarts r := by
      obtain ⟨k, hk⟩ := next_turn ((origin_face_eq_target e).trans
        ((hr.simple c hc).origin_formPerm he).symm)
      exact ⟨k, hk ▸ (hb.mem_ballDarts_iff hr hv).mpr
        ⟨c, hc, List.formPerm_apply_mem_of_mem he⟩⟩
    rw [RootedMap.ballNext, ite_eq_right hedge, dite_eq_left hex]
    let k := Nat.find hex
    have hnot_ball (i : ℕ) (hi : i < k) : (T.vertex ^ i) (T.face e) ∉ T.ballDarts r :=
      Nat.find_min hex hi
    have hturn (i : ℕ) (hi : i ≤ k) : T.leftFace ((T.vertex ^ i) (T.face e)) ∈ R c :=
      BallState.turn_mem_region hr hc hreg fun j hj hmem =>
        hnot_ball j (hj.trans_le hi) ((hb.mem_ballDarts_iff hr hv).mpr ⟨c, hc, hmem⟩)
    have hright (i : ℕ) (hi : i < k) :
        T.leftFace (T.edge ((T.vertex ^ i) (T.face e))) ∈ R c := by
      by_contra hn
      have hm := ((hr.bound c hc _).mp ⟨hturn i hi.le, hn⟩).1
      exact hnot_ball i hi ((hb.mem_ballDarts_iff hr hv).mpr ⟨c, hc, hm⟩)
    have hreg' : T.leftFace e ∈ S q := by
      apply And.left ((hs.bound q hq e).mpr ⟨heq, ?_⟩)
      intro he'
      apply Set.disjoint_left.mp hinside hreg
      change e ∈ J.sides
      simpa only [T.edge_edge] using hj.right_side q hq _ he'
    have hqturn : T.leftFace ((T.vertex ^ k) (T.face e)) ∈ S q :=
      BallState.turn_mem_region hs hq hreg' fun i hi hmem =>
        Set.disjoint_left.mp hinside (hright i hi) (hj.right_side q hq _ hmem)
    have hqmem : (T.vertex ^ k) (T.face e) ∈ q :=
      ((hs.bound q hq _).mp ⟨hqturn,
        fun hm => (hs.cover _).mpr ⟨q, hq, hm⟩ (hfaces (Nat.find_spec hex).1)⟩).1
    refine (hs.simple q hq).origin_injOn hqmem (List.formPerm_apply_mem_of_mem heq) ?_
    have hor : T.origin ((T.vertex ^ k) (T.face e)) = T.origin (T.face e) :=
      Quotient.sound ((Equiv.Perm.SameCycle.refl T.vertex (T.face e)).pow_left)
    rw [hor, origin_face_eq_target, (hs.simple q hq).origin_formPerm heq]

private theorem no_ballFace_inside {q : List T.Dart} (hs : Encloses T.toRootedMap q)
    (hhigh : ∀ e ∈ q, r ≤ T.height (T.origin e)) :
    Disjoint (T.inside q) (T.ballFaces r) := by
  refine Set.disjoint_left.mpr ?_
  rintro F hF (rfl | ⟨d, rfl, hd⟩)
  · exact hs.external hF
  · rcases mem_cycle_or_isInterior hF with ⟨e, he, ho⟩ | he
    · exact (Nat.not_lt_of_ge (ho ▸ hhigh e he)) hd
    · have h := hs.height_interior hhigh he
      omega

private theorem region_sub_cut_region (hr : IsRegions K R) (hv : Valid K)
    (hs : IsRegions H S) (hb : BallState r K)
    {c q : List T.Dart} (hc : c ∈ K.holes) (hq : q ∈ H.holes)
    (hlost : ∀ d ∈ c, d ∈ q ∨ T.edge d ∈ q ∨ T.leftFace d ∈ S q)
    (hright : ∀ d ∈ q, T.leftFace (T.edge d) ∈ T.ballFaces r) :
    R c ⊆ S q := by
  have hnot (F : T.Face) (hF : F ∈ R c) : F ∉ T.ballFaces r := by
    rw [← hb.faces_eq hr hv]
    exact (hr.cover _).mpr ⟨c, hc, hF⟩
  have hseed {d : T.Dart} (hd : d ∈ c) (hleft : T.leftFace d ∈ R c) :
      T.leftFace d ∈ S q := by
    have hno : T.edge d ∉ q := fun he =>
      hnot _ hleft (by simpa only [T.edge_edge] using hright _ he)
    rcases hlost d hd with h | h | h
    · exact ((hs.bound q hq d).mpr ⟨h, hno⟩).1
    · exact (hno h).elim
    · exact h
  rw [← hr.inside_eq hv.external hc]
  rintro F ⟨a, ha, ha', hp⟩
  have hstart := hseed ha ((hr.bound c hc a).mpr ⟨ha, ha'⟩).1
  have hreach : F ∈ T.inside c ∧ F ∈ S q := by
    induction hp with
    | refl => exact ⟨⟨a, ha, ha', .refl⟩, hstart⟩
    | tail hp hstep ih =>
      obtain ⟨d, rfl, rfl, hd, hd'⟩ := hstep
      have hF : T.leftFace (T.edge d) ∈ T.inside c := ⟨a, ha, ha', hp.tail ⟨d, rfl, rfl, hd, hd'⟩⟩
      refine ⟨hF, ?_⟩
      by_contra hn
      have hmem := ((hs.bound q hq d).mp ⟨ih.2, hn⟩).1
      exact hnot _ ((hr.inside_eq hv.external hc) ▸ hF) (hright d hmem)
  exact hreach.2

/-- At the resumed level crossing each lost cycle is an exploration hole. -/
theorem lostCycles_subset_holes {A : PeelingAlgorithm} {b : ℝ} (hA : A.IsLayersFrozenBelow b)
    {k : ℕ} (hk : ∀ i < k, A.next T (A.explore T i) ≠ none) [Finite T.Dart] (r : ℕ) :
    ∃ n ≥ k, ∀ D ∈ T.lostCycles (A.explore T k) r,
      D ∈ ((resume A k).explore T n).holes.map fun q => {d | d ∈ q} := by
  obtain ⟨n, hn, hball, hfaces, hglue, hhigh⟩ := resume_level hA hk r
  let L := layersAlgorithm reachableRegions 0
  obtain ⟨l, -, -, hb⟩ := ballState_theta reachableRegions
    (layersAlgorithm_isLayers reachableRegions 0) T r
  have hK := explore_reachable L T l
  obtain ⟨R, hr⟩ := reachableRegions T _ hK
  let hv := valid_of_reachable hK
  let H := A.explore T k
  let J := (resume A k).explore T n
  have hJ := explore_reachable (resume A k) T n
  obtain ⟨Q, hq⟩ := reachableRegions T _ hJ
  let hj := valid_of_reachable hJ
  have hH := explore_reachable A T k
  obtain ⟨S, hs⟩ := reachableRegions T _ hH
  let hh := valid_of_reachable hH
  refine ⟨n, hn, ?_⟩
  rintro D ⟨hD, c, hc, hlost⟩
  have hD' := hD
  rw [← hb.holes_eq hr hv] at hD'
  obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hD'
  have hex (d : T.Dart) (hd : d ∈ q) :
      T.leftFace (T.edge d) ∈ T.ballFaces r :=
    ((hb.mem_ballDarts_iff hr hv).mpr ⟨q, hq', hd⟩).1
  have hc' := hs.inside_eq hh.external hc
  by_cases hch : ∀ e ∈ c, r ≤ T.height (T.origin e)
  · have hdis := no_ballFace_inside (hs.encloses hh.external hc) hch
    have hsub : q ⊆ c := by
      intro d hd
      rcases hlost d hd with hd' | he | hi
      · exact hd'
      · by_contra hd'
        exact Set.disjoint_left.mp hdis (leftFace_mem_inside he (by rwa [T.edge_edge]))
          (hex d hd)
      · rcases (hs.encloses hh.external hc).edge_inside_or_mem hi with he | hd'
        · exact (Set.disjoint_left.mp hdis he (hex d hd)).elim
        · exact hd'
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil q (hv.nonempty q hq')
    exact List.mem_map.mpr ⟨c, hhigh c hc hch,
      (equal_cycle_of_subset (hr.simple q hq') (hs.simple c hc) hd hsub).symm⟩
  · push Not at hch
    have hright := (frozen_faces hA T r k).2 c hc hch
    have hsub := region_sub_cut_region hr hv hs hb hq' hc
      (fun d hd => by simpa only [hc'] using hlost d hd) hright
    have hdis : Disjoint (R q) J.faces := by
      apply Set.disjoint_left.mpr
      intro F hF hF'
      rcases hfaces hF' with hF' | hF'
      · exact (hs.cover F).mpr ⟨c, hc, hsub hF⟩ hF'
      · exact (hr.cover F).mpr ⟨q, hq', hF⟩ ((hb.faces_eq hr hv).symm ▸ hF')
    have hholes (d : T.Dart) (hd : d ∈ q) : OnHole J d := by
      have hright' : T.edge d ∈ J.sides := hball (hex d hd)
      by_cases hleft : d ∈ J.sides
      · by_contra hd'
        have hd'' : ¬ OnHole J (T.edge d) := by
          rintro ⟨u, hu, he⟩
          apply hd'
          exact ⟨u, hu, by
            simpa only [T.edge_edge] using
              (hq.side_iff_opposite_mem hj hu he).mp hright'⟩
        rcases hglue d ⟨hleft, hright', hd', hd''⟩ with hg | hg | hg
        · rcases hlost d hd with he | he | he
          · exact hg.2.2.1 ⟨c, hc, he⟩
          · exact hg.2.2.2 ⟨c, hc, he⟩
          · exact (hs.cover _).mpr ⟨c, hc, hc' ▸ he⟩ hg.1
        · exact (hb.above q hq' d hd).not_gt hg
        · obtain ⟨e, he, ho⟩ := hr.exists_origin_eq_target hq' hd
          exact (ho ▸ hb.above q hq' e he).not_gt hg
      · exact hj.frontier d hright' hleft
    obtain ⟨u, hu, he⟩ := retained_cycle hb hr hv hq hj hball hq' hholes hdis
    exact List.mem_map.mpr ⟨u, hu, he.symm⟩

end Proposition15Node
end PlanarMapsGrowthFragmentations
