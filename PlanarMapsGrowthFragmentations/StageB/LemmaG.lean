/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaGInputs
public import PlanarMapsGrowthFragmentations.StageB.Rerooting

/-!
# The first-moment reduction for small balls in the uniform monogon law
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace StageB.LemmaG

open Rerooting

private theorem graph_dist {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (g : G ≃g H) (x y : V) : H.dist (g x) (g y) = G.dist x y := by
  by_cases h : G.Reachable x y
  · obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
    have h' : H.Reachable (g x) (g y) := ⟨p.map g.toHom⟩
    obtain ⟨q, hq⟩ := h'.exists_walk_length_eq_dist
    apply le_antisymm
    · simpa [hp] using SimpleGraph.dist_le (p.map g.toHom)
    · simpa [hq] using SimpleGraph.dist_le (q.map g.symm.toHom)
  · have h' : ¬ H.Reachable (g x) (g y) := by
      rintro ⟨p⟩
      exact h ⟨by simpa using p.map g.symm.toHom⟩
    rw [SimpleGraph.dist_eq_zero_of_not_reachable h, SimpleGraph.dist_eq_zero_of_not_reachable h']

private theorem ball_card_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (g : G ≃g H) (x : V) (r : ℕ) :
    {y | G.dist x y ≤ r}.ncard = {y | H.dist (g x) y ≤ r}.ncard :=
  Nat.card_congr (g.toEquiv.subtypeEquiv (fun y => by
    change G.dist x y ≤ r ↔ H.dist (g x) (g y) ≤ r
    rw [graph_dist]))

private def rootedGraphIso {T U : RootedMap} (e : Counting.MapIso T U) : T.graph ≃g U.graph where
  toEquiv := e.vertices
  map_rel_iff' := by
    intro x y
    have h (a b : T.Vertex) :
        (∃ d, RootedMap.origin d = e.vertices a ∧ RootedMap.target d = e.vertices b) ↔
        (∃ d, RootedMap.origin d = a ∧ RootedMap.target d = b) := by
      symm
      apply e.darts.exists_congr
      intro d
      simp only [RootedMap.target, ← e.edge, ← e.vertices_origin, e.vertices.apply_eq_iff_eq]
    simp only [RootedMap.graph, SimpleGraph.fromRel_adj, h, ne_eq, e.vertices.apply_eq_iff_eq]

/-- The vertex small-ball predicate is invariant under choosing a sphere dart to cap. -/
theorem smallBall_rootIndependent (r s : ℕ) :
    RootIndependent (fun T x => {y : T.Vertex | T.graph.dist x y ≤ r}.ncard ≤ s ^ 4) := by
  constructor
  · intro T U e x
    exact iff_of_eq (congrArg (· ≤ s ^ 4) (ball_card_iso (rootedGraphIso e) x r))
  · intro S d x
    have h₁ := ball_card_iso S.capGraph x r
    have h₂ := ball_card_iso (S.reroot d).capGraph x r
    exact iff_of_eq (congrArg (· ≤ s ^ 4) (h₁.symm.trans h₂))

/-- Applying the re-rooting bound to small balls gives the first-moment estimate from the
root-ball lower tail, with volume scale `n` and exponent `5 / 2`. -/
theorem firstMoment (hG1 : RootBallEstimate) : FirstMomentEstimate := by
  refine firstMoment_of_rootBall (fun n r s hn => ?_) hG1
  exact reroot_bound_linear n hn _ (smallBall_rootIndependent r s)

private theorem same_ball_card_two {V : Type} (G : SimpleGraph V) (hV : Nat.card V = 2)
    (x y : V) (r : ℕ) : {v | G.dist x v ≤ r}.ncard = {v | G.dist y v ≤ r}.ncard := by
  classical
  by_cases h : x = y
  · rw [h]
  obtain ⟨u, v, huv, hset⟩ := Nat.card_eq_two_iff.mp hV
  have all (a : V) : a = u ∨ a = v := by
    have ha : a ∈ ({u, v} : Set V) := by rw [hset]; exact Set.mem_univ _
    simpa using ha
  let E : G ≃g G :=
    { toEquiv := Equiv.swap u v
      map_rel_iff' := by
        intro a b
        rcases all a with rfl | rfl <;> rcases all b with rfl | rfl <;> simp [G.adj_comm] }
  have hxy : E x = y := by
    change Equiv.swap u v x = y
    rcases all x with rfl | rfl <;> rcases all y with rfl | rfl <;> simp_all
  simpa only [hxy] using ball_card_iso E x r

/-- The order-two sphere case of G2 for vertex ball sizes. -/
theorem smallBall_reroot_bound_two (r s : ℕ) :
    (∫⁻ T, ({x : T.Vertex | {y : T.Vertex | T.graph.dist x y ≤ r}.ncard ≤ s ^ 4}.ncard :
        ℝ≥0∞) ∂uniformLaw 1 1) ≤ 2 * uniformLaw 1 1 (rootSmallBall r s) := by
  refine reroot_bound_two _ (smallBall_rootIndependent r s) (fun T hfin hp hn x => ?_)
  let : Finite T.Dart := hfin
  have hV : Nat.card T.Vertex = 2 := (card_vertices T).trans (by rw [hp, hn])
  exact iff_of_eq (congrArg (· ≤ s ^ 4) (same_ball_card_two T.graph hV x (T.origin T.root) r))

end StageB.LemmaG
end PlanarMapsGrowthFragmentations
