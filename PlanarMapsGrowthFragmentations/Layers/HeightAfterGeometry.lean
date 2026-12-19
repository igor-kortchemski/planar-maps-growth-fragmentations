/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Proofs.Theorem2Geometry
public import PlanarMapsGrowthFragmentations.Results.BallEqLayers
public import PlanarMapsGrowthFragmentations.Results.LayersExist
public import PlanarMapsGrowthFragmentations.Twigs.BallSizes

/-!
# Vertex heights and the holes of a layer ball
-/

@[expose] public section

open Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace Corollary27Proof

open PeelingD2 WithHoles

/-- Each vertex exposed by the layer exploration up to radius `r` has height at most `r`. -/
theorem height_le_of_mem_ball_state {T : Triangulation} {H : WithHoles T.toRootedMap}
    {r : ℕ} (hH : H.faces ⊆ T.ballFaces r) {x : T.Vertex} (hx : x ∈ H.vertices) :
    T.height x ≤ r := by
  obtain ⟨d, hd, rfl⟩ := hx
  rcases hH hd with he | ⟨e, he, hh⟩
  · exact (height_eq_zero_iff.mpr ⟨d, rfl, he⟩).le.trans (Nat.zero_le _)
  · by_cases hext : T.leftFace e = T.externalFace
    · exact (height_eq_zero_iff.mpr ⟨d, rfl, he.symm.trans hext⟩).le.trans (Nat.zero_le _)
    · rcases face_triangle T e d hext he.symm with rfl | rfl | rfl
      · exact hh.le
      · rw [origin_face_eq_target]
        exact (height_target_le e).trans (by omega)
      · have h := height_origin_le (T.face (T.face e))
        rw [target_third hext] at h
        exact h.trans (by omega)

/-- A triangulation extending above the layer ball by `h` has a filling of height at least `h`. -/
theorem tall_filling_at_layer {A : PeelingAlgorithm} (hA : A.IsLayers)
    {T : Triangulation} [Finite T.Dart] (r : ℕ) {h : ℝ} (hh : 0 < h)
    (ht : (r : ℝ) + h ≤ ((⨆ x, T.height x : ℕ) : ℝ)) :
    ∃ c ∈ (A.exploreAt T (A.theta r T)).holes, ∃ U : Triangulation, T.IsFilling c U ∧
      ∃ v : U.Vertex, h ≤ (U.height v : ℝ) := by
  let : Finite T.Vertex := inferInstanceAs (Finite (Quotient _))
  let : Nonempty T.Vertex := ⟨T.origin T.root⟩
  obtain ⟨x, hx⟩ := Finite.exists_max T.height
  have hxmax : (⨆ v, T.height v) ≤ T.height x := ciSup_le hx
  have hxt : (r : ℝ) + h ≤ (T.height x : ℝ) := ht.trans (by exact_mod_cast hxmax)
  obtain ⟨n, _, he, hb⟩ := ballState_theta reachableRegions hA T r
  rw [he]
  have hnx : x ∉ (A.explore T n).vertices := by
    intro hm
    have hu : (T.height x : ℝ) ≤ r := by
      exact_mod_cast height_le_of_mem_ball_state hb.faces hm
    linarith
  obtain ⟨c, hc, U, hu, v, y, hy, hv⟩ :=
    T2b.exists_dist_le_filling_height reachableRegions (explore_reachable A T n) hnx
  rw [← (graph_reachable x y).coe_dist_eq_edist] at hv
  have hv' : T.graph.dist x y ≤ U.height v := by exact_mod_cast hv
  have hy' := height_le_of_mem_ball_state hb.faces hy
  have hx' := height_le_add_dist x y
  refine ⟨c, hc, U, hu, v, ?_⟩
  have hle : (T.height x : ℝ) ≤ (r : ℝ) + U.height v := by
    exact_mod_cast hx'.trans (Nat.add_le_add hy' hv')
  linarith

/-- A nonempty cycle family at layer `r` certifies that the map reaches height `r`. -/
theorem layer_le_height_of_cycle {T : Triangulation} [Finite T.Dart] {r : ℕ}
    {c : Set T.Dart} (hc : c ∈ T.ballCycles r) : r ≤ ⨆ x, T.height x := by
  obtain ⟨A, hA⟩ := layersExist 0
  obtain ⟨n, _, he, hb⟩ := ballState_theta reachableRegions hA T r
  have hcycles := (ballEqLayers A hA T r).2.2.2
  rw [he] at hcycles
  rw [← hcycles] at hc
  obtain ⟨q, hq, -⟩ := List.mem_map.mp hc
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ ((valid_of_reachable
    (explore_reachable A T n)).nonempty _ hq)
  let : Finite T.Vertex := inferInstanceAs (Finite (Quotient _))
  exact Finite.le_ciSup_of_le (T.origin d) (hb.height_eq hq hd).ge

end Corollary27Proof
end PlanarMapsGrowthFragmentations
