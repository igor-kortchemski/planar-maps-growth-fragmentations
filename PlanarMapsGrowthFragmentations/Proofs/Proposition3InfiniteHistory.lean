/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Peeling.RigidityStep
public import PlanarMapsGrowthFragmentations.Peeling.FillingBasic
public import PlanarMapsGrowthFragmentations.Uipt.AgreeUpTo

/-!
# Local transport of exploration histories in Proposition 3
-/

@[expose] public section

open Set
open scoped Classical

namespace PlanarMapsGrowthFragmentations
namespace Proposition3Infinite

open Triangulation WithHoles PeelingD2 UIPT

/-- A ball isomorphism preserves edges whose two darts lie in the ball. -/
theorem edge_map {T V : RootedMap} {r : ℕ} (f : BallIso r T V)
    {d : T.Dart} (hd : d ∈ near T r) (he : T.edge d ∈ near T r) :
    f.darts (T.edge d) = V.edge (f.darts d) :=
  ((f.edge d hd (T.edge d) he).mp rfl).symm

/-- A ball isomorphism commutes with the inverse vertex rotation. -/
theorem vertex_inv_map {T V : RootedMap} {r : ℕ} (f : BallIso r T V)
    {d : T.Dart} (hd : d ∈ near T r) :
    f.darts (T.vertex.symm d) = V.vertex.symm (f.darts d) := by
  apply V.vertex.injective
  have he : T.vertex.symm d ∈ near T r := by
    simpa only [near, mem_ofPred_eq, origin_vertex_symm] using hd
  rw [← f.vertex _ he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem face_map {T V : RootedMap} {r : ℕ} (f : BallIso r T V)
    {d : T.Dart} (hd : d ∈ near T r) (he : T.edge d ∈ near T r) :
    f.darts (T.face d) = V.face (f.darts d) := by
  change f.darts (T.vertex (T.edge d)) = V.vertex (V.edge (f.darts d))
  rw [f.vertex _ he, edge_map f hd he]

/-- The contour dart of index `k` starts in the radius-`k` ball. -/
theorem contour_near (T : RootedMap) (k : ℕ) : contour T k ∈ near T k := by
  induction k with
  | zero => exact root_near T 0
  | succ k ih =>
    unfold contour
    rw [Function.iterate_succ_apply']
    simpa only [near, mem_ofPred_eq, origin_vertex_symm, contour] using edge_near_succ ih

/-- A ball isomorphism maps the contour up to the radius of the ball. -/
theorem contour_map {T V : RootedMap} {r : ℕ} (f : BallIso r T V)
    (k : ℕ) (hk : k ≤ r) : f.darts (contour T k) = contour V k := by
  induction k with
  | zero => exact f.root
  | succ k ih =>
    have hd := near_mono (Nat.le_of_succ_le hk) (contour_near T k)
    have he := near_mono hk (edge_near_succ (contour_near T k))
    have ih' := ih (Nat.le_of_succ_le hk)
    simp only [contour, Function.iterate_succ_apply'] at *
    rw [vertex_inv_map f he, edge_map f hd he, ih']

/-- A ball containing one traversal of the external contour determines the perimeter. -/
theorem perimeter_eq_of_ballIso {T V : Triangulation} {r : ℕ}
    (f : BallIso r T.toRootedMap V.toRootedMap) (hr : T.perimeter ≤ r) :
    T.perimeter = V.perimeter := by
  have ht : contour T.toRootedMap T.perimeter = contour T.toRootedMap 0 :=
    (contour_eq_iff T.perimeter_pos).mpr (by simp)
  have hv : contour V.toRootedMap T.perimeter = contour V.toRootedMap 0 := by
    rw [← contour_map f _ hr, ← contour_map f _ (Nat.zero_le _), ht]
  have dvd₁ : V.perimeter ∣ T.perimeter := Nat.dvd_of_mod_eq_zero (by
    simpa only [Nat.zero_mod] using (contour_eq_iff V.perimeter_pos).mp hv)
  have hle := Nat.le_of_dvd T.perimeter_pos dvd₁
  have hVr := hle.trans hr
  have hv' : contour V.toRootedMap V.perimeter = contour V.toRootedMap 0 :=
    (contour_eq_iff V.perimeter_pos).mpr (by simp)
  have ht' : contour T.toRootedMap V.perimeter = contour T.toRootedMap 0 := by
    apply f.bij.injOn (near_mono hVr (contour_near _ _)) (root_near _ _)
    rw [contour_map f _ hVr, f.root]
    exact hv'
  have dvd₂ : T.perimeter ∣ V.perimeter := Nat.dvd_of_mod_eq_zero (by
    simpa only [Nat.zero_mod] using (contour_eq_iff T.perimeter_pos).mp ht')
  exact le_antisymm (Nat.le_of_dvd V.perimeter_pos dvd₂) hle

private theorem externalSide_near (T : Triangulation) {d : T.Dart}
    (hd : d ∈ (start T.toRootedMap).sides) : d ∈ near T.toRootedMap T.perimeter := by
  obtain ⟨k, rfl⟩ := (external_iff_contour T.perimeter_pos).mp hd
  rw [← contour_mod T.perimeter_pos k]
  exact near_mono (Nat.mod_lt k T.perimeter_pos) (edge_near_succ (contour_near _ _))

/-- The locally transported boundary is an isomorphism of the two start states. -/
theorem isIso_start_of_ballIso {T V : Triangulation} {r : ℕ}
    (f : BallIso r T.toRootedMap V.toRootedMap) (hr : T.perimeter + 1 ≤ r) :
    IsIso f.darts (start T.toRootedMap) (start V.toRootedMap) := by
  have hp := perimeter_eq_of_ballIso f (by omega)
  have map_contourEdge (k : ℕ) :
      f.darts (T.edge (contour T.toRootedMap k)) = V.edge (contour V.toRootedMap k) := by
    rw [← contour_mod T.perimeter_pos k, ← contour_mod V.perimeter_pos k, ← hp]
    have hk : k % T.perimeter < T.perimeter := Nat.mod_lt k T.perimeter_pos
    rw [edge_map f (near_mono (by omega) (contour_near _ _))
      (near_mono (by omega) (edge_near_succ (contour_near _ _))), contour_map f _ (by omega)]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨k, rfl⟩ := (external_iff_contour T.perimeter_pos).mp hd
    rw [map_contourEdge]
    exact external_edge_contour V.perimeter_pos k
  · intro d hd e he
    exact f.bij.injOn (near_mono (by omega) (externalSide_near T hd))
      (near_mono (by omega) (externalSide_near T he))
  · intro d hd
    obtain ⟨k, rfl⟩ := (external_iff_contour V.perimeter_pos).mp hd
    exact ⟨_, external_edge_contour T.perimeter_pos k, map_contourEdge k⟩
  · exact map_contourEdge 0
  · intro d hd
    have hd' := externalSide_near T hd
    exact face_map f (near_mono (by omega) hd') (near_mono hr (edge_near_succ hd'))
  · intro d hd _
    have hd' := externalSide_near T hd
    exact edge_map f (near_mono (by omega) hd') (near_mono hr (edge_near_succ hd'))
  · change [V.boundary] = [T.boundary.map (across f.darts)]
    congr 1
    apply List.ext_getElem
    · simpa only [List.length_map, length_boundary] using hp.symm
    · intro k hk hk'
      have hkT : k < T.boundary.length := by simpa only [List.length_map] using hk'
      rw [List.getElem_map, getElem_boundary hk, getElem_boundary hkT,
        across, map_contourEdge, V.edge_edge]

/-- Every revealed side after `n` steps starts within radius `p + 3n` of the root. -/
theorem explore_sides_near (A : PeelingAlgorithm) (T : Triangulation) (n : ℕ) :
    (A.explore T n).sides ⊆ near T.toRootedMap (T.perimeter + 3 * n) := by
  induction n with
  | zero =>
    intro d hd
    exact externalSide_near T hd
  | succ n ih =>
    let H := A.explore T n
    have hv := valid_of_reachable (explore_reachable A T n)
    rw [PeelingAlgorithm.explore]
    change (match A.next T H with | some d => H.peel d | none => H).sides ⊆ _
    rcases he : A.next T H with _ | d
    · exact ih.trans (near_mono (by omega))
    · obtain ⟨c, hc, hd⟩ := A.mem_hole T H d he
      have hd' := ih (hv.right_side _ hc _ hd)
      have hd'' : d ∈ near T.toRootedMap (T.perimeter + 3 * n + 1) := by
        simpa only [T.edge_edge] using edge_near_succ hd'
      have hf {e : T.Dart} {r : ℕ} (he : e ∈ near T.toRootedMap r) :
          T.face e ∈ near T.toRootedMap (r + 1) :=
        vertex_near (edge_near_succ he)
      by_cases hs : d ∈ H.sides
      · rw [sides_peel_of_side hs]
        exact ih.trans (near_mono (by omega))
      · rw [sides_peel_of_not_side hv hs]
        intro e h
        rcases h with h | h
        · exact near_mono (by omega) (ih h)
        · rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using h :
            e = d ∨ e = T.face d ∨ e = T.face (T.face d)) with rfl | rfl | rfl
          · exact near_mono (by omega) hd''
          · exact near_mono (by omega) (hf hd'')
          · exact near_mono (by omega) (hf (hf hd''))

/-- A local dart isomorphism preserves the peeling outcome when it contains the cycle
and the peeled triangle. -/
theorem event_map {T V : RootedMap} {r : ℕ} (f : BallIso r T V)
    {d : T.Dart} {l : List T.Dart}
    (hd : d ∈ near T r) (he : T.edge d ∈ near T r)
    (hf : T.face d ∈ near T r) (hfe : T.edge (T.face d) ∈ near T r)
    (hl : ∀ a ∈ l, a ∈ near T r) :
    event d l = event (f.darts d) (l.map f.darts) := by
  have hedge := edge_map f hd he
  have hff : f.darts (T.face (T.face d)) = V.face (V.face (f.darts d)) := by
    rw [face_map f hf hfe, face_map f hd he]
  have hffr : T.face (T.face d) ∈ near T r := vertex_near hfe
  have hcl : l = [T.edge d] ↔ l.map f.darts = [V.edge (f.darts d)] := by
    constructor
    · rintro rfl
      simp [hedge]
    · cases l with
      | nil => simp
      | cons a l =>
        simp only [List.map_cons, List.cons.injEq, List.map_eq_nil_iff]
        rintro ⟨ha, rfl⟩
        exact ⟨f.bij.injOn (hl a List.mem_cons_self) he (ha.trans hedge.symm), rfl⟩
  have ho {a : T.Dart} (ha : a ∈ near T r) :
      T.origin a = T.origin (T.face (T.face d)) ↔
        V.origin (f.darts a) = V.origin (V.face (V.face (f.darts d))) := by
    rw [← hff]
    exact (f.origin_eq_iff ha hffr).symm
  have hs : (∃ a ∈ d :: l, T.origin a = T.origin (T.face (T.face d))) ↔
      ∃ a ∈ f.darts d :: l.map f.darts, V.origin a = V.origin (V.face (V.face (f.darts d))) := by
    constructor
    · rintro ⟨a, ha, hoa⟩
      have ha' := (List.mem_cons.mp ha).elim (fun h => h.symm ▸ hd) (hl a)
      exact ⟨_, by simpa only [List.map_cons] using List.mem_map_of_mem (f := f.darts) ha,
        (ho ha').mp hoa⟩
    · rintro ⟨z, hz, hoz⟩
      have hm : z ∈ (d :: l).map f.darts := by simpa only [List.map_cons] using hz
      obtain ⟨a, ha, heq⟩ := List.mem_map.mp hm
      have ha' := (List.mem_cons.mp ha).elim (fun h => h.symm ▸ hd) (hl a)
      exact ⟨a, ha, (ho ha').mpr (heq.symm ▸ hoz)⟩
  let P (a : T.Dart) := decide (T.origin a ≠ T.origin (T.face (T.face d)))
  let Q (a : V.Dart) := decide (V.origin a ≠ V.origin (V.face (V.face (f.darts d))))
  have take (l' : List T.Dart) (hl' : ∀ a ∈ l', a ∈ near T r) :
      l'.takeWhile P = l'.takeWhile (Q ∘ f.darts) := by
    induction l' with
    | nil => rfl
    | cons a l' ih =>
      have ha : P a = Q (f.darts a) :=
        decide_eq_decide.mpr (ho (hl' a List.mem_cons_self)).not
      simp only [List.takeWhile_cons, Function.comp_apply, ha,
        ih (fun a ha => hl' a (List.mem_cons_of_mem _ ha))]
  have htake : (l.takeWhile P).length = ((l.map f.darts).takeWhile Q).length := by
    rw [List.takeWhile_map, List.length_map, take l hl]
  by_cases hclose : l = [T.edge d]
  · simp only [event, ite_eq_left hclose, ite_eq_left (hcl.mp hclose)]
  · have hclose' := hcl.not.mp hclose
    by_cases hsplit : ∃ a ∈ d :: l, T.origin a = T.origin (T.face (T.face d))
    · simp only [event, ite_eq_right hclose, ite_eq_right hclose',
        ite_eq_left hsplit, ite_eq_left (hs.mp hsplit), Event.split.injEq]
      exact htake
    · simp only [event, ite_eq_right hclose, ite_eq_right hclose',
        ite_eq_right hsplit, ite_eq_right (hs.not.mp hsplit)]

/-- Agreement on a sufficiently large ball transports the exploration state by the
same dart map, including the ordered and rooted holes. -/
theorem isIso_explore_of_ballIso (hR : ReachableRegions) (A : PeelingAlgorithm)
    {T V : Triangulation} {r : ℕ} (f : BallIso r T.toRootedMap V.toRootedMap)
    (n : ℕ) (hr : T.perimeter + 3 * n + 1 ≤ r) :
    IsIso f.darts (A.explore T n) (A.explore V n) := by
  induction n with
  | zero => exact isIso_start_of_ballIso f (by omega)
  | succ n ih =>
    let H := A.explore T n
    let J := A.explore V n
    have hH := explore_reachable A T n
    have hJ := explore_reachable A V n
    have hv := valid_of_reachable hH
    have hv' := valid_of_reachable hJ
    have hIso : IsIso f.darts H J := ih (by omega)
    have hnext := A.next_eq T V H J f.darts hH hJ hIso
    rw [PeelingAlgorithm.explore, PeelingAlgorithm.explore]
    change IsIso f.darts
      (match A.next T H with | some d => H.peel d | none => H)
      (match A.next V J with | some d => J.peel d | none => J)
    rcases hx : A.next T H with _ | d
    · have hy : A.next V J = none := by rw [hnext, hx]; rfl
      rw [hy]
      exact hIso
    · have hy : A.next V J = some (across f.darts d) := by rw [hnext, hx]; rfl
      rw [hy]
      obtain ⟨c, hc, hd⟩ := A.mem_hole T H d hx
      obtain ⟨R, hR₁⟩ := hR T H hH
      obtain ⟨R', hR₂⟩ := hR V J hJ
      have hside {z : T.Dart} (hz : z ∈ H.sides) :
          z ∈ near T.toRootedMap (T.perimeter + 3 * n) := explore_sides_near A T n hz
      have hcnear (z : T.Dart) (hz : z ∈ c) :
          z ∈ near T.toRootedMap (T.perimeter + 3 * n + 1) := by
        simpa only [T.edge_edge] using edge_near_succ (hside (hv.right_side _ hc _ hz))
      have hcross (z : T.Dart) (hz : z ∈ c) : across f.darts z = f.darts z := by
        rw [across, edge_map f (near_mono (by omega) (hcnear z hz))
          (near_mono (by omega) (hside (hv.right_side _ hc _ hz))), V.edge_edge]
      apply isIso_peel_of_agree hR₁ hR₂ hv hv' hIso hc hd (fun _ _ => rfl) (hcross d hd).symm
      · intro a ha
        have ha' : a ∈ (A.explore T (n + 1)).sides := by
          rw [PeelingAlgorithm.explore]
          change a ∈ (match A.next T H with | some d => H.peel d | none => H).sides
          rwa [hx]
        have har := explore_sides_near A T (n + 1) ha'
        exact face_map f (near_mono (by omega) har) (near_mono hr (edge_near_succ har))
      · rw [after_map_across hIso hv hc hd, hcross d hd]
        have hmem {z : T.Dart} (hz : z ∈ after d c) : z ∈ c :=
          (mem_cons_after_iff hd).mp (List.mem_cons_of_mem _ hz)
        have hmap : (after d c).map (across f.darts) = (after d c).map f.darts :=
          List.map_congr_left (fun z hz => hcross z (hmem hz))
        rw [hmap]
        have hdr := hcnear d hd
        have he := hside (hv.right_side _ hc _ hd)
        exact event_map f (near_mono (by omega) hdr) (near_mono (by omega) he)
          (near_mono (by omega) (vertex_near he))
          (near_mono (by omega) (edge_near_succ (vertex_near he)))
          (fun z hz => near_mono (by omega) (hcnear z (hmem hz)))

/-- The history up to a fixed step is determined by a ball about the original root. -/
theorem explore_same_of_agreeUpTo (hR : ReachableRegions) (A : PeelingAlgorithm)
    {T V : Triangulation} (n r : ℕ) (hr : T.perimeter + 3 * n + 1 ≤ r)
    (h : T.toRootedMap.AgreeUpTo r V.toRootedMap) :
    (A.explore T n).Same (A.explore V n) := by
  obtain ⟨f⟩ := BallIso.nonempty_iff.mpr h
  exact ⟨f.darts, isIso_explore_of_ballIso hR A f n hr⟩

end Proposition3Infinite
end PlanarMapsGrowthFragmentations
