/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaH2Geometry
public import PlanarMapsGrowthFragmentations.Layers.HeightAfterGeometry
public import PlanarMapsGrowthFragmentations.Proofs.MartingaleAdapted
public import PlanarMapsGrowthFragmentations.Proofs.MartingaleInputs

/-!
# Boundary neighborhoods at a layer stop
-/

@[expose] public section

open Set MeasureTheory

namespace PlanarMapsGrowthFragmentations
namespace LemmaH2

open PeelingD2 WithHoles

/-- The vertex count of the displayed map is determined by its history class. -/
theorem same_vertex_count {A : PeelingAlgorithm} {T V : Triangulation} {n : ℕ}
    (hs : (A.explore T n).Same (A.explore V n)) :
    (A.explore T n).vertices.ncard = (A.explore V n).vertices.ncard := by
  classical
  obtain ⟨f, hf⟩ := hs
  have ht := explore_reachable A T n
  have hv := explore_reachable A V n
  obtain ⟨_, hr⟩ := reachableRegions T _ ht
  obtain ⟨_, hr'⟩ := reachableRegions V _ hv
  have eq {a b : T.Dart} (ha : a ∈ (A.explore T n).sides)
      (hb : b ∈ (A.explore T n).sides) :=
    isIso_origin_eq_iff hf (valid_of_reachable ht) (valid_of_reachable hv) hr hr' ha hb
  have repr (x : T.Vertex) (hx : x ∈ (A.explore T n).vertices) :
      ∃ d ∈ (A.explore T n).sides, T.origin d = x := hx
  let pick (x : T.Vertex) (hx : x ∈ (A.explore T n).vertices) := (repr x hx).choose
  have spec (x : T.Vertex) (hx : x ∈ (A.explore T n).vertices) :=
    (repr x hx).choose_spec
  apply Set.ncard_congr (fun x hx => V.origin (f (pick x hx)))
  · intro x hx
    exact ⟨_, hf.bijOn.mapsTo (spec x hx).1, rfl⟩
  · intro x y hx hy he
    exact (spec x hx).2.symm.trans (((eq (spec x hx).1 (spec y hy).1).mpr he).trans
      (spec y hy).2)
  · intro y hy
    obtain ⟨d, hd, rfl⟩ : ∃ d ∈ (A.explore V n).sides, V.origin d = y := hy
    obtain ⟨a, ha, rfl⟩ := hf.bijOn.surjOn hd
    have hm : T.origin a ∈ (A.explore T n).vertices := ⟨a, ha, rfl⟩
    refine ⟨_, hm, ?_⟩
    exact (eq (spec _ hm).1 ha).mp (spec _ hm).2

/-- A layer history determines the heights on its frontier. -/
theorem frontier_heights_transport {A : PeelingAlgorithm} (hA : A.IsLayers)
    {T V : Triangulation} {n : ℕ} (hs : (A.explore T n).Same (A.explore V n))
    {P : ℕ → Prop}
    (h : ∀ c ∈ (A.explore T n).holes, ∀ e ∈ c, P (T.height (T.origin e))) :
    ∀ c ∈ (A.explore V n).holes, ∀ e ∈ c, P (V.height (V.origin e)) := by
  obtain ⟨f, hf⟩ := hs
  have ht := explore_reachable A T n
  have hv := explore_reachable A V n
  obtain ⟨_, hr⟩ := reachableRegions T _ ht
  obtain ⟨_, hr'⟩ := reachableRegions V _ hv
  intro c hc e he
  rw [hf.holes] at hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
  have hb := (valid_of_reachable ht).right_side _ hc₀ _ he₀
  have hEdge := (valid_of_reachable hv).right_side _
    (mapped_hole_mem hf hc₀) _ (List.mem_map_of_mem he₀)
  rw [← (layersState_explore reachableRegions hA V n).originLevel_eq hEdge,
    (levels_across T.perimeter_pos V.perimeter_pos hf
      (valid_of_reachable ht) (valid_of_reachable hv) hr hr' hb).1,
    (layersState_explore reachableRegions hA T n).originLevel_eq hb]
  exact h c₀ hc₀ e₀ he₀

/-- At the first time that every hole lies at or above the prescribed layer,
the revealed vertices are the whole boundary neighborhood. -/
def radialStop (A : PeelingAlgorithm) (r : ℕ) (T : Triangulation) (n : ℕ) : Prop :=
  (∀ c ∈ (A.explore T n).holes, ∀ e ∈ c, r ≤ T.height (T.origin e)) ∧
    ∀ k < n, ¬ ∀ c ∈ (A.explore T k).holes, ∀ e ∈ c, r ≤ T.height (T.origin e)

theorem radialStop_transport {A : PeelingAlgorithm} (hA : A.IsLayers)
    {T V : Triangulation} {n r : ℕ} (hs : (A.explore T n).Same (A.explore V n))
    (h : radialStop A r T n) : radialStop A r V n := by
  refine ⟨frontier_heights_transport hA hs h.1, fun k hk hV => h.2 k hk ?_⟩
  have hs' := explore_same_of_le reachableRegions A hs k hk.le
  exact frontier_heights_transport hA
    (same_symm (valid_of_reachable (explore_reachable A T k))
      (valid_of_reachable (explore_reachable A V k)) hs') hV

theorem exists_radialStop {A : PeelingAlgorithm} (hA : A.IsLayers) (T : Triangulation) (r : ℕ) :
    ∃ n, radialStop A r T n := by
  classical
  have he := exists_holes_above reachableRegions hA T r
  exact ⟨Nat.find he, Nat.find_spec he, fun k hk => Nat.find_min he hk⟩

theorem radialStop_ballState {A : PeelingAlgorithm} (hA : A.IsLayers)
    {T : Triangulation} {n r : ℕ} (h : radialStop A r T n) :
    BallState r (A.explore T n) :=
  ⟨belowLevel_explore reachableRegions hA h.2, h.1⟩

private theorem ballState_vertices {A : PeelingAlgorithm} {T : Triangulation}
    {n r : ℕ} (hb : BallState r (A.explore T n)) :
    (A.explore T n).vertices = {x : T.Vertex | T.height x ≤ r} := by
  have hr := explore_reachable A T n
  have hv := valid_of_reachable hr
  obtain ⟨_, hR⟩ := reachableRegions T _ hr
  have he := hb.faces_eq hR hv
  ext x
  refine ⟨Corollary27Proof.height_le_of_mem_ball_state he.le, fun hx => ?_⟩
  change T.height x ≤ r at hx
  cases h : T.height x with
  | zero =>
    obtain ⟨d, hd, hf⟩ := height_eq_zero_iff.mp h
    refine ⟨d, ?_, hd⟩
    change T.leftFace d ∈ (A.explore T n).faces
    rw [hf]
    exact hv.external
  | succ k =>
    obtain ⟨d, hd, hl⟩ := exists_lower_dart h
    refine ⟨T.face (T.edge d), ?_, ?_⟩
    · change T.leftFace (T.face (T.edge d)) ∈ (A.explore T n).faces
      rw [he, leftFace_face]
      refine Or.inr ⟨T.edge d, rfl, ?_⟩
      change T.height (T.target d) < r
      rw [hl]
      omega
    · rw [origin_face_eq_target]
      simpa [RootedMap.target, RootedMap.edge_edge] using hd

theorem radialStop_volume {A : PeelingAlgorithm} (hA : A.IsLayers)
    {T : Triangulation} {n r s : ℕ} (h : radialStop A r T n) :
    T ∈ boundaryVolumeSmall r s ↔ (A.explore T n).vertices.ncard ≤ s ^ 4 := by
  rw [ballState_vertices (radialStop_ballState hA h)]
  rfl

/-- A bound on the number of vertices in a boundary neighborhood is measurable. -/
theorem measurableSet_boundaryVolumeSmall (r s : ℕ) :
    MeasurableSet (boundaryVolumeSmall r s) := by
  let A := layersAlgorithm reachableRegions 0
  have hA : A.IsLayers := layersAlgorithm_isLayers reachableRegions 0
  let E (n : ℕ) := {T : Triangulation | radialStop A r T n ∧
    (A.explore T n).vertices.ncard ≤ s ^ 4}
  have he : boundaryVolumeSmall r s = ⋃ n, E n := by
    ext T
    simp only [mem_iUnion]
    refine ⟨fun ht => ?_, fun ⟨n, hn, hv⟩ => (radialStop_volume hA hn).mpr hv⟩
    obtain ⟨n, hn⟩ := exists_radialStop hA T r
    exact ⟨n, hn, (radialStop_volume hA hn).mp ht⟩
  rw [he]
  refine MeasurableSet.iUnion fun n => ?_
  obtain ⟨I, hI, R, hR⟩ := MartingaleNode.eq_iUnion_history A n (E n) (by
    intro T V hs
    have move {T V : Triangulation} (hs : (A.explore T n).Same (A.explore V n))
        (ht : T ∈ E n) : V ∈ E n :=
      ⟨radialStop_transport hA hs ht.1, same_vertex_count hs ▸ ht.2⟩
    exact ⟨move hs, move (same_symm (valid_of_reachable (explore_reachable A T n))
      (valid_of_reachable (explore_reachable A V n)) hs)⟩)
  rw [hR]
  exact MeasurableSet.iUnion fun i => MartingaleNode.measurableSet_history A (R i) n

end LemmaH2
end PlanarMapsGrowthFragmentations
