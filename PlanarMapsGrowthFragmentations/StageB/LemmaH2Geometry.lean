/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Layers.Height
public import PlanarMapsGrowthFragmentations.Peeling.FillingVolume

/-!
# Volume comparisons for fillings
-/

@[expose] public section

open Set

namespace PlanarMapsGrowthFragmentations
namespace LemmaH2

open PeelingD2

/-- The event that the root ball of radius `R` contains at most `s ^ 4` vertices. -/
def rootSmallBall (R s : ℕ) : Set Triangulation :=
  {T | {v : T.Vertex | T.graph.dist (T.origin T.root) v ≤ R}.ncard ≤ s ^ 4}

private def fillingHom {T U : Triangulation} {c : List T.Dart} {f : U.Dart → T.Dart}
    (hf : FillingMap c U f) (hc : Encloses T.toRootedMap c) : U.graph →g T.graph where
  toFun := Quotient.lift (fun d => T.origin (f d)) fun _ _ h =>
    (hf.origin_eq_iff hc).mp (Quotient.sound h)
  map_rel' := by
    intro x y
    refine Quotient.inductionOn₂ x y (fun d e h => ?_)
    change T.graph.Adj (T.origin (f d)) (T.origin (f e))
    simp only [RootedMap.graph, SimpleGraph.fromRel_adj] at h ⊢
    refine ⟨fun hne => h.1 ((hf.origin_eq_iff hc).mpr hne), ?_⟩
    have transport (a b : U.Dart) (h : ∃ g : U.Dart, U.origin g = U.origin a ∧
        U.target g = U.origin b) :
        ∃ g : T.Dart, T.origin g = T.origin (f a) ∧ T.target g = T.origin (f b) := by
      obtain ⟨g, hg, hg'⟩ := h
      exact ⟨f g, (hf.origin_eq_iff hc).mp hg,
        by simpa only [RootedMap.target, hf.edge] using (hf.origin_eq_iff hc).mp hg'⟩
    exact h.2.imp (transport d e) (transport e d)

private theorem filling_dist_le_add_height {T U : Triangulation} {c : List T.Dart}
    {f : U.Dart → T.Dart} (hf : FillingMap c U f) (hc : Encloses T.toRootedMap c) {r : ℕ}
    (hbound : ∀ d ∈ c, T.graph.dist (T.origin T.root) (T.origin d) ≤ r) (x : U.Vertex) :
    T.graph.dist (T.origin T.root) (fillingHom hf hc x) ≤ r + U.height x := by
  let g := fillingHom hf hc
  obtain ⟨y, hy, hxy⟩ := exists_height_eq x
  have hboundary : T.graph.dist (T.origin T.root) (g y) ≤ r := by
    rw [boundaryVertices_eq U.perimeter_pos] at hy
    obtain ⟨k, rfl⟩ := hy
    exact hbound _ (hf.contour_mem k)
  obtain ⟨w, hw⟩ := (graph_reachable y x).exists_walk_length_eq_dist
  have hpath := SimpleGraph.dist_le (w.map g)
  have hwlen : w.length = U.height x := by rw [hw, hxy, SimpleGraph.dist_comm]
  rw [SimpleGraph.Walk.length_map, hwlen] at hpath
  exact ((graph_reachable (T.origin T.root) (g y)).dist_triangle_left (g x)).trans
    (Nat.add_le_add hboundary hpath)

/-- Starting a new exploration inside a filling adds its height to the radius budget at
the old frontier, measured from the original root. -/
theorem filling_origin_dist_le_add_height {T U : Triangulation} {c : List T.Dart}
    {f : U.Dart → T.Dart} (hf : FillingMap c U f) (hc : Encloses T.toRootedMap c) {r : ℕ}
    (hbound : ∀ d ∈ c, T.graph.dist (T.origin T.root) (T.origin d) ≤ r) (d : U.Dart) :
    T.graph.dist (T.origin T.root) (T.origin (f d)) ≤ r + U.height (U.origin d) :=
  filling_dist_le_add_height hf hc hbound (U.origin d)

/-- A filling of height at most `h`, whose whole boundary is within radius `r`, contributes
all its inner vertices to the ambient root ball of radius `r + h`. -/
theorem filling_volume_le_root_ball {T U : Triangulation} {c : List T.Dart}
    (hc : Encloses T.toRootedMap c) (hu : T.IsFilling c U) {r h : ℕ}
    (hbound : ∀ d ∈ c, T.graph.dist (T.origin T.root) (T.origin d) ≤ r)
    (hheight : ∀ x, U.height x ≤ h) :
    U.innerVertices ≤ {v : T.Vertex | T.graph.dist (T.origin T.root) v ≤ r + h}.ncard := by
  obtain ⟨f, hf⟩ := isFilling_iff.mp hu
  let g := fillingHom hf hc
  have hgi : Function.Injective g := by
    intro x y
    refine Quotient.inductionOn₂ x y (fun d e he => ?_)
    exact (hf.origin_eq_iff hc).mpr he
  have hmaps : Set.MapsTo g U.boundaryVerticesᶜ
      {v : T.Vertex | T.graph.dist (T.origin T.root) v ≤ r + h} :=
    fun x _ => (filling_dist_le_add_height hf hc hbound x).trans
      (Nat.add_le_add_left (hheight x) r)
  have hfinite : {v : T.Vertex | T.graph.dist (T.origin T.root) v ≤ r + h}.Finite := by
    refine (finite_height_le T.perimeter_pos (r + h)).subset (fun v hv => ?_)
    have hroot := (boundary_mem T.perimeter_pos T.root).mpr rfl
    have hb : T.origin T.root ∈ T.boundaryVertices :=
      height_eq_zero_iff.mp (height_boundary T.perimeter_pos hroot)
    exact (height_le_dist hb).trans (by rwa [SimpleGraph.dist_comm])
  exact Set.ncard_le_ncard_of_injOn g hmaps hgi.injOn hfinite

/-- Small volume in the neighborhood of the entire exterior boundary. -/
def boundaryVolumeSmall (r s : ℕ) : Set Triangulation :=
  {T | {x : T.Vertex | T.height x ≤ r}.ncard ≤ s ^ 4}

private theorem filling_height_le {T U : Triangulation} {c : List T.Dart}
    {f : U.Dart → T.Dart} (hf : FillingMap c U f) (hc : Encloses T.toRootedMap c) {r : ℕ}
    (hbound : ∀ d ∈ c, T.height (T.origin d) ≤ r) (x : U.Vertex) :
    T.height (fillingHom hf hc x) ≤ r + U.height x := by
  let g := fillingHom hf hc
  obtain ⟨y, hy, hxy⟩ := exists_height_eq x
  have hboundary : T.height (g y) ≤ r := by
    rw [boundaryVertices_eq U.perimeter_pos] at hy
    obtain ⟨k, rfl⟩ := hy
    exact hbound _ (hf.contour_mem k)
  obtain ⟨w, hw⟩ := (graph_reachable x y).exists_walk_length_eq_dist
  have hpath := SimpleGraph.dist_le (w.map g)
  rw [SimpleGraph.Walk.length_map, hw, ← hxy] at hpath
  exact (height_le_add_dist (g x) (g y)).trans (Nat.add_le_add hboundary hpath)

/-- The boundary neighborhood of a filling injects into a boundary neighborhood of the
ambient map with the radius increased by the maximum height on the frontier. -/
theorem filling_boundary_volume_le {T U : Triangulation} {c : List T.Dart}
    (hc : Encloses T.toRootedMap c) (hu : T.IsFilling c U) {r h : ℕ}
    (hbound : ∀ d ∈ c, T.height (T.origin d) ≤ r) :
    {x : U.Vertex | U.height x ≤ h}.ncard ≤ {x : T.Vertex | T.height x ≤ r + h}.ncard := by
  obtain ⟨f, hf⟩ := isFilling_iff.mp hu
  let g := fillingHom hf hc
  have hgi : Function.Injective g := by
    intro x y
    refine Quotient.inductionOn₂ x y (fun d e he => ?_)
    exact (hf.origin_eq_iff hc).mpr he
  exact Set.ncard_le_ncard_of_injOn g
    (fun x hx => (filling_height_le hf hc hbound x).trans (Nat.add_le_add_left hx r))
    hgi.injOn (finite_height_le T.perimeter_pos _)

/-- A filling of bounded height contributes all its inner vertices to the ambient
boundary neighborhood. -/
theorem filling_volume_le_boundary_ball {T U : Triangulation} {c : List T.Dart}
    (hc : Encloses T.toRootedMap c) (hu : T.IsFilling c U) {r h : ℕ}
    (hbound : ∀ d ∈ c, T.height (T.origin d) ≤ r) (hheight : ∀ x, U.height x ≤ h) :
    U.innerVertices ≤ {x : T.Vertex | T.height x ≤ r + h}.ncard :=
  (Set.ncard_le_ncard (fun x _ => hheight x) (finite_height_le U.perimeter_pos h)).trans
    (filling_boundary_volume_le hc hu hbound)


end LemmaH2
end PlanarMapsGrowthFragmentations
