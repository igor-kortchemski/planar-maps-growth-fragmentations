/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Proposition3InfiniteHistory
public import PlanarMapsGrowthFragmentations.Peeling.FillingPlanar

/-!
# Local transport of the ball inside a hole
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace Proposition3Infinite

open PeelingD2 UIPT

private theorem near_congr_origin {T : RootedMap} {d e : T.Dart} {r : ℕ}
    (h : T.origin d = T.origin e) (hd : d ∈ near T r) : e ∈ near T r := by
  rwa [near, mem_ofPred_eq, ← h]

private theorem near_prev {T : RootedMap} {r : ℕ} {d : T.Dart}
    (hd : d ∈ near T (r + 1)) :
    ∃ e ∈ near T r, T.origin e = T.origin d ∨ T.origin (T.edge e) = T.origin d := by
  obtain ⟨w, hw⟩ := (reachable_origin T d).exists_walk_length_eq_dist
  have aux {a b : T.Vertex} (w : T.graph.Walk a b) (ha : a = T.origin T.root)
      (hl : w.length ≤ r + 1) (hb : b = T.origin d) :
      ∃ e ∈ near T r, T.origin e = T.origin d ∨ T.origin (T.edge e) = T.origin d := by
    induction w using SimpleGraph.Walk.concatRec with
    | Hnil => exact ⟨T.root, root_near T r, Or.inl (ha.symm.trans hb)⟩
    | Hconcat w h _ =>
      rw [SimpleGraph.Walk.length_concat] at hl
      obtain ⟨e, he, he'⟩ := BallIso.adj_darts h
      refine ⟨e, ?_, Or.inr (he'.trans hb)⟩
      change T.graph.dist (T.origin T.root) (T.origin e) ≤ r
      rw [he, ← ha]
      exact (SimpleGraph.dist_le w).trans (by omega)
  exact aux w rfl (hw.trans_le hd) rfl

private theorem incl_near {T : RootedMap} {c : List T.Dart} (hc : Encloses T c)
    {b : ℕ} (hb : hc.incl hc.fillMap.root ∈ near T b) (r : ℕ)
    {x : hc.fillMap.Dart} (hx : x ∈ near hc.fillMap r) :
    hc.incl x ∈ near T (b + r) := by
  induction r generalizing x with
  | zero =>
    have ho := (reachable_origin hc.fillMap x).dist_eq_zero_iff.mp (Nat.le_zero.mp hx)
    exact near_congr_origin (hc.isSubmap.origin_eq_iff.mp ho) hb
  | succ r ih =>
    obtain ⟨y, hy, ho | ho⟩ := near_prev hx
    · exact near_mono (Nat.le_succ _) (near_congr_origin (hc.isSubmap.origin_eq_iff.mp ho) (ih hy))
    · have h := edge_near_succ (ih hy)
      rw [← hc.incl_edge] at h
      exact near_congr_origin (hc.isSubmap.origin_eq_iff.mp ho) h

private theorem map_formPerm {T V : RootedMap} {R : ℕ} (f : BallIso R T V)
    {c : List T.Dart} (hn : c.Nodup) (hn' : (c.map f.darts).Nodup) {d : T.Dart}
    (hd : d ∈ c) : f.darts (c.formPerm d) = (c.map f.darts).formPerm (f.darts d) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  rw [← List.getElem_map (f := f.darts) (h := by simpa only [List.length_map] using hi),
    List.formPerm_apply_getElem _ hn i hi, List.formPerm_apply_getElem _ hn']
  simp only [List.length_map, List.getElem_map]

private theorem map_formPerm_inv {T V : RootedMap} {R : ℕ} (f : BallIso R T V)
    {c : List T.Dart} (hn : c.Nodup) (hn' : (c.map f.darts).Nodup) {d : T.Dart}
    (hd : d ∈ c) :
    f.darts (c.formPerm.symm d) = (c.map f.darts).formPerm.symm (f.darts d) := by
  apply (c.map f.darts).formPerm.injective
  rw [← map_formPerm f hn hn' (formPerm_symm_mem hd), Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

private theorem map_incl_vertex {T V : RootedMap} {R : ℕ} (f : BallIso R T V)
    {c : List T.Dart} (hc : Encloses T c) (hc' : Encloses V (c.map f.darts))
    (hNear : ∀ a ∈ c, a ∈ near T (R - 1)) (hR : 0 < R)
    {x : hc.fillMap.Dart} {y : hc'.fillMap.Dart}
    (hx : hc.incl x ∈ near T R) (hy : hc'.incl y = f.darts (hc.incl x)) :
    hc'.incl (hc'.fillMap.vertex y) = f.darts (hc.incl (hc.fillMap.vertex x)) := by
  rw [hc.incl_vertex, hc'.incl_vertex, hy]
  by_cases hm : hc.incl x ∈ c
  · have hm' := List.mem_map_of_mem (f := f.darts) hm
    rw [fillNext_of_mem (by rwa [V.edge_edge]), fillNext_of_mem (by rwa [T.edge_edge]),
      T.edge_edge, V.edge_edge, ← map_formPerm_inv f hc.simple.nodup hc'.simple.nodup hm]
    have hn := hNear _ (formPerm_symm_mem hm)
    exact (edge_map f (near_mono (by omega) hn)
      (near_mono (by omega) (edge_near_succ hn))).symm
  · have hm' : f.darts (hc.incl x) ∉ c.map f.darts := by
      rintro h
      obtain ⟨a, ha, he⟩ := List.mem_map.mp h
      exact hm ((f.bij.injOn (near_mono (by omega) (hNear a ha)) hx he) ▸ ha)
    rw [fillNext_of_notMem (by rwa [V.edge_edge]), fillNext_of_notMem (by rwa [T.edge_edge]),
      ← vertex_eq_face_edge, ← vertex_eq_face_edge, f.vertex _ hx]

private theorem lift_same_origin {T V : RootedMap} {R : ℕ} (f : BallIso R T V)
    {c : List T.Dart} (hc : Encloses T c) (hc' : Encloses V (c.map f.darts))
    (hNear : ∀ a ∈ c, a ∈ near T (R - 1)) (hR : 0 < R)
    {x z : hc.fillMap.Dart} {y : hc'.fillMap.Dart}
    (hx : hc.incl x ∈ near T R) (ho : hc.fillMap.origin x = hc.fillMap.origin z)
    (hy : hc'.incl y = f.darts (hc.incl x)) :
    ∃ u : hc'.fillMap.Dart, hc'.fillMap.origin y = hc'.fillMap.origin u ∧
      hc'.incl u = f.darts (hc.incl z) := by
  let M := hc.fillMap
  have hcycle : M.vertex.IsCycleOn {a | M.vertex.SameCycle x a} :=
    ⟨M.vertex.bijOn (fun _ => Equiv.Perm.sameCycle_apply_right),
      fun _ h _ h' => h.symm.trans h'⟩
  obtain ⟨k, hk⟩ := hcycle.exists_pow_eq' (M.locallyFinite x)
    (Equiv.Perm.SameCycle.refl _ _) (Quotient.exact ho)
  rw [Equiv.Perm.coe_pow] at hk
  let N := hc'.fillMap
  have hit (k : ℕ) :
      hc.incl (M.vertex^[k] x) ∈ near T R ∧
      N.origin (N.vertex^[k] y) = N.origin y ∧
      hc'.incl (N.vertex^[k] y) = f.darts (hc.incl (M.vertex^[k] x)) := by
    induction k with
    | zero => exact ⟨hx, rfl, hy⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine ⟨?_, (origin_vertex_step _).trans ih.2.1,
        map_incl_vertex f hc hc' hNear hR ih.1 ih.2.2⟩
      exact near_congr_origin (hc.isSubmap.origin_eq_iff.mp (origin_vertex_step _).symm) ih.1
  exact ⟨_, (hit k).2.1.symm, by rw [← hk]; exact (hit k).2.2⟩

private theorem fillRoot_map {T V : RootedMap} {R : ℕ} (f : BallIso R T V)
    {c : List T.Dart} (hc : Encloses T c) (hc' : Encloses V (c.map f.darts)) :
    hc'.incl hc'.fillMap.root = f.darts (hc.incl hc.fillMap.root) := by
  rw [hc.incl_root, hc'.incl_root, List.getElem_map]

private theorem fillBall_forward {T V : RootedMap} {R : ℕ} (f : BallIso R T V)
    {c : List T.Dart} (hc : Encloses T c) (hc' : Encloses V (c.map f.darts))
    (hNear : ∀ a ∈ c, a ∈ near T (R - 1)) (hR : 0 < R)
    (b k : ℕ) (hb : hc.incl hc.fillMap.root ∈ near T b) (hbR : b + k ≤ R)
    {x : hc.fillMap.Dart} (hx : x ∈ near hc.fillMap k) :
    ∃ y ∈ near hc'.fillMap k, hc'.incl y = f.darts (hc.incl x) := by
  induction k generalizing x with
  | zero =>
    have ho := (reachable_origin hc.fillMap x).dist_eq_zero_iff.mp (Nat.le_zero.mp hx)
    obtain ⟨y, hy, he⟩ := lift_same_origin f hc hc' hNear hR (near_mono hbR hb) ho
      (fillRoot_map f hc hc')
    exact ⟨y, near_congr_origin hy (root_near _ _), he⟩
  | succ k ih =>
    obtain ⟨z, hz, ho | ho⟩ := near_prev hx
    · obtain ⟨y, hy, he⟩ := ih (by omega) hz
      obtain ⟨u, hu, he'⟩ := lift_same_origin f hc hc' hNear hR
        (near_mono (by omega) (incl_near hc hb k hz)) ho he
      exact ⟨u, near_congr_origin hu (near_mono (Nat.le_succ _) hy), he'⟩
    · obtain ⟨y, hy, he⟩ := ih (by omega) hz
      have hzr := near_mono (by omega : b + k ≤ R) (incl_near hc hb k hz)
      have her := near_mono hbR (incl_near hc hb (k + 1) (edge_near_succ hz))
      have hem : hc'.incl (hc'.fillMap.edge y) = f.darts (hc.incl (hc.fillMap.edge z)) := by
        rw [hc'.incl_edge, he, hc.incl_edge, edge_map f hzr (by rwa [← hc.incl_edge])]
      obtain ⟨u, hu, he'⟩ := lift_same_origin f hc hc' hNear hR her ho hem
      exact ⟨u, near_congr_origin hu (edge_near_succ hy), he'⟩

/-- A ball containing a hole's boundary and the required neighborhood of its root transports
the ball in the filling. -/
theorem fillMap_agreeUpTo {T V : RootedMap} {R r b : ℕ} (f : BallIso R T V)
    {c : List T.Dart} (hc : Encloses T c) (hc' : Encloses V (c.map f.darts))
    (hNear : ∀ a ∈ c, a ∈ near T (R - 1)) (hR : 0 < R)
    (hb : hc.incl hc.fillMap.root ∈ near T b) (hbR : b + r ≤ R) :
    hc.fillMap.AgreeUpTo r hc'.fillMap := by
  let F : hc.fillMap.Dart → hc'.fillMap.Dart := fun x =>
    if hx : x ∈ near hc.fillMap r then (fillBall_forward f hc hc' hNear hR b r hb hbR hx).choose
    else hc'.fillMap.root
  have hF {x : hc.fillMap.Dart} (hx : x ∈ near hc.fillMap r) :
      F x ∈ near hc'.fillMap r ∧ hc'.incl (F x) = f.darts (hc.incl x) := by
    dsimp only [F]
    rw [dite_eq_left hx]
    exact (fillBall_forward f hc hc' hNear hR b r hb hbR hx).choose_spec
  have hbound {x : hc.fillMap.Dart} (hx : x ∈ near hc.fillMap r) :
      hc.incl x ∈ near T R := near_mono hbR (incl_near hc hb r hx)
  refine ⟨F, ⟨fun _ hx => (hF hx).1, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x hx y hy he
    apply hc.incl_injective (f.bij.injOn (hbound hx) (hbound hy) _)
    rw [← (hF hx).2, ← (hF hy).2, he]
  · have hmap : (c.map f.darts).map f.symm.darts = c := by
      rw [List.map_map]
      nth_rw 2 [← List.map_id c]
      apply List.map_congr_left
      intro a ha
      exact f.symm_darts_apply (near_mono (by omega) (hNear a ha))
    have hNear' : ∀ a ∈ c.map f.darts, a ∈ near V (R - 1) := by
      rintro a ha
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
      exact f.mapsTo_near (by omega) (hNear d hd)
    have hb' : hc'.incl hc'.fillMap.root ∈ near V b := by
      rw [fillRoot_map f hc hc']
      exact f.mapsTo_near (by omega) hb
    intro y hy
    have lift (hc'' : Encloses T ((c.map f.darts).map f.symm.darts)) :
        ∃ x ∈ near hc''.fillMap r, hc''.incl x = f.symm.darts (hc'.incl y) :=
      fillBall_forward f.symm hc' hc'' hNear' hR b r hb' hbR hy
    rw [hmap] at lift
    have hex := lift hc
    obtain ⟨x, hx, he⟩ := hex
    refine ⟨x, hx, hc'.incl_injective ?_⟩
    rw [(hF hx).2, he, f.darts_symm_apply (near_mono hbR (incl_near hc' hb' r hy))]
  · apply hc'.incl_injective
    rw [(hF (root_near _ _)).2, fillRoot_map f hc hc']
  · intro x hx
    apply hc'.incl_injective
    rw [(hF (vertex_near hx)).2, map_incl_vertex f hc hc' hNear hR (hbound hx) (hF hx).2]
  · intro x hx y hy
    have he := (f.edge (hc.incl x) (hbound hx) (hc.incl y) (hbound hy))
    rw [← hc.incl_edge, ← (hF hx).2, ← (hF hy).2, ← hc'.incl_edge] at he
    exact hc.incl_injective.eq_iff.symm.trans (he.trans hc'.incl_injective.eq_iff)

end Proposition3Infinite
end PlanarMapsGrowthFragmentations
