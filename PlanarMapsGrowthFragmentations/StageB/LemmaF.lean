/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PlanarMapsGrowthFragmentations.StageB.LemmaFInterval
public import PlanarMapsGrowthFragmentations.StageB.StatefulPeelingReplay
public import PlanarMapsGrowthFragmentations.Uipt.AgreeUpTo

/-!
# Boundary small balls with a reservoir

This module specifies the boundary small-ball estimate and its stronger form with an
unexplored reservoir. The center is specified by its index on the original boundary.
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace PlanarMapsGrowthFragmentations
namespace LemmaF

open StatefulPeeling PeelingD2

/-- A path measured in darts with at least one side exposed. Loops are allowed and count as
one step. The darts may be traversed in either direction. -/
inductive RevealedPath {T : RootedMap} (H : WithHoles T) (x : T.Vertex) : ℕ → T.Vertex → Prop
  | start : RevealedPath H x 0 x
  | step {n : ℕ} {d : T.Dart} : RevealedPath H x n (T.origin d) →
      (d ∈ H.sides ∨ T.edge d ∈ H.sides) → RevealedPath H x (n + 1) (T.target d)

/-- An exposed path bounds the ambient graph distance. -/
theorem RevealedPath.dist_le {T : RootedMap} {H : WithHoles T} {x y : T.Vertex} {n : ℕ}
    (h : RevealedPath H x n y) : T.graph.dist x y ≤ n := by
  induction h with
  | start => simp
  | @step k d _ _ ih =>
    have hr : T.graph.Reachable (T.origin d) (T.target d) :=
      (UIPT.reachable_origin T d).symm.trans (UIPT.reachable_origin T (T.edge d))
    exact (hr.dist_triangle_right x).trans (Nat.add_le_add ih (UIPT.graph_dist_edge T d))

/-- A path certificate survives peeling any dart. -/
theorem RevealedPath.peel {T : RootedMap} {H : WithHoles T} {x y : T.Vertex} {n : ℕ}
    (h : RevealedPath H x n y) (d : T.Dart) : RevealedPath (H.peel d) x n y := by
  induction h with
  | start => exact .start
  | step _ hs ih =>
    exact .step ih (hs.imp (fun h => sides_subset_peel H d h) (fun h => sides_subset_peel H d h))

/-- The third vertex of the peeled triangle can be reached in one additional exposed
step from either endpoint. This also supplies the singleton fallback after a split. -/
theorem revealedPath_third_vertex {T : Triangulation} {H : WithHoles T.toRootedMap}
    {d : T.Dart} (htri : T.leftFace d ≠ T.externalFace) {x : T.Vertex} {n : ℕ}
    (h : RevealedPath H x n (T.origin d) ∨ RevealedPath H x n (T.target d)) :
    RevealedPath (H.peel d) x (n + 1) (T.origin (T.face (T.face d))) := by
  have he (e : T.Dart) : T.origin (T.face e) = T.target e := origin_vertex_step (T.edge e)
  let a := T.face d
  let b := T.face a
  have ha : a ∈ (H.peel d).sides := mem_sides_peel.mpr (Or.inl (leftFace_face d))
  have hb : b ∈ (H.peel d).sides :=
    mem_sides_peel.mpr (Or.inl ((leftFace_face a).trans (leftFace_face d)))
  rcases h with h | h
  · have hh : T.origin (T.edge b) = T.origin d := (he b).symm.trans
      (congrArg T.origin (triangle_return T htri))
    have ht : T.target (T.edge b) = T.origin b := congrArg T.origin (T.edge_edge b)
    rw [show T.origin (T.face (T.face d)) = T.target (T.edge b) from ht.symm]
    exact .step (hh.symm ▸ h.peel d) (Or.inr (by rwa [T.edge_edge]))
  · rw [show T.origin (T.face (T.face d)) = T.target a from he a]
    exact .step ((he d).symm ▸ h.peel d) (Or.inl ha)

/-- The small-ball event centered at a specified boundary index. -/
def boundarySmallBall (i R s : ℕ) : Set Triangulation :=
  {T | ∃ d : T.Dart, T.boundary[i]? = some d ∧
    {v : T.Vertex | T.graph.dist (T.origin d) v ≤ R}.ncard ≤ s ^ 4}

/-- A successful terminal state gives exposed paths to more than `s ^ 4` vertices.
On failure, the terminal state designates a remaining hole by its index. -/
structure ReservoirExploration (L i R s : ℕ) (c : ℝ) where
  Memory : Type
  policy : Policy Memory
  terminalTime : Triangulation → ℕ
  reservoir : Memory → List ℕ → Option ℕ
  failureMeasurable : MeasurableSet {T : Triangulation |
    let H := policy.run T (terminalTime T)
    (reservoir H.2 (H.1.holes.map List.length)).isSome}
  stopped : ∀ T : Triangulation, Finite T.Dart → T.perimeter = L →
    let H := policy.run T (terminalTime T)
    policy.selected H.1 H.2 = none ∧
      ∀ k < terminalTime T, (policy.selected (policy.run T k).1 (policy.run T k).2).isSome
  certifies : ∀ T : Triangulation, Finite T.Dart → T.perimeter = L →
    ∀ d : T.Dart, T.boundary[i]? = some d →
      let H := policy.run T (terminalTime T)
      match reservoir H.2 (H.1.holes.map List.length) with
      | none => s ^ 4 < {v ∈ H.1.vertices |
          ∃ n ≤ R, RevealedPath H.1 (T.origin d) n v}.ncard
      | some j => ∃ C : List T.Dart, H.1.holes[j]? = some C ∧ c * (s : ℝ) ^ 2 ≤ C.length

/-- Failure as read from the terminal memory and ordered perimeters. -/
def ReservoirExploration.failure {L i R s : ℕ} {c : ℝ}
    (E : ReservoirExploration L i R s c) : Set Triangulation :=
  {T | let H := E.policy.run T (E.terminalTime T)
       (E.reservoir H.2 (H.1.holes.map List.length)).isSome}

/-- The terminal time and reservoir index are determined by the matched terminal history.
Here both maps lie in the finite Boltzmann support. -/
theorem ReservoirExploration.terminal_agrees {L i R s : ℕ} {c : ℝ}
    (E : ReservoirExploration L i R s c) {T U : Triangulation} [Finite T.Dart]
    (hU : Finite U.Dart) (hTp : T.perimeter = L) (hUp : U.perimeter = L)
    (hs : E.policy.SameHistory T U (E.terminalTime T)) :
    E.terminalTime U = E.terminalTime T ∧
      (let H := E.policy.run T (E.terminalTime T)
       let J := E.policy.run U (E.terminalTime U)
       E.reservoir H.2 (H.1.holes.map List.length) =
         E.reservoir J.2 (J.1.holes.map List.length)) := by
  let n := E.terminalTime T
  let m := E.terminalTime U
  obtain ⟨hstop, hsteps⟩ := E.stopped T inferInstance hTp
  obtain ⟨hstop', hsteps'⟩ := E.stopped U hU hUp
  have hmem {j : ℕ} (hj : j ≤ n) : (E.policy.run T j).2 = (E.policy.run U j).2 :=
    E.policy.memory_eq_of_sameHistory (fun k hk => hsteps k (by omega))
      (fun k hk => hs k (hk.trans hj))
  have hi {j : ℕ} (hj : j ≤ n) :
      (E.policy.selected (E.policy.run T j).1 (E.policy.run T j).2).isSome =
      (E.policy.selected (E.policy.run U j).1 (E.policy.run U j).2).isSome := by
    obtain ⟨f, hf⟩ := hs j hj
    rw [← hmem hj, E.policy.selected_iso hf, Option.isSome_map]
  have hnm : m = n := by
    rcases lt_trichotomy m n with h | h | h
    · have h' := (hi h.le).symm.trans (hsteps m h)
      simp [m, hstop'] at h'
    · exact h
    · have h' := (hi (j := n) le_rfl).trans (hsteps' n h)
      simp [n, hstop] at h'
  refine ⟨hnm, ?_⟩
  change E.reservoir (E.policy.run T n).2 ((E.policy.run T n).1.holes.map List.length) =
    E.reservoir (E.policy.run U m).2 ((E.policy.run U m).1.holes.map List.length)
  rw [hnm, hmem le_rfl, same_perimeters (hs n le_rfl)]

/-- Lemma F with the remaining hole left unfilled. The radius and scale are positive integers,
the constants in the feasibility condition are universal, and the probability constant may
depend on the desired exponent. -/
def BoundarySmallBallWithReservoir : Prop :=
  ∃ C₀ c : ℝ, 0 < C₀ ∧ 0 < c ∧
    ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧
      ∀ (R s L : ℕ), 1 ≤ R → 1 ≤ s → C₀ * s ≤ R → R * s ≤ L →
        ∀ i : Fin L, ∃ E : ReservoirExploration L i R s c,
          boltzmann L E.failure ≤ ENNReal.ofReal (C * ((s : ℝ) / R) ^ D)

/-- The boundary small-ball estimate follows from the failure estimate of any certified
exploration. -/
theorem boundarySmallBall_le_failure {L i R s : ℕ} {c : ℝ}
    (E : ReservoirExploration L i R s c) :
    boltzmann L (boundarySmallBall i R s) ≤ boltzmann L E.failure := by
  apply MeasureTheory.measure_mono_ae
  filter_upwards [BoltzmannProbability.ae_finite_perimeter L] with T hT
  intro h
  obtain ⟨d, hd, hcount⟩ := h
  have hc := E.certifies T hT.1 hT.2 d hd
  let H := E.policy.run T (E.terminalTime T)
  change (E.reservoir H.2 (H.1.holes.map List.length)).isSome
  cases he : E.reservoir H.2 (H.1.holes.map List.length) with
  | none =>
    change (match E.reservoir H.2 (H.1.holes.map List.length) with
      | none => s ^ 4 < {v ∈ H.1.vertices |
          ∃ n ≤ R, RevealedPath H.1 (T.origin d) n v}.ncard
      | some j => ∃ C : List T.Dart, H.1.holes[j]? = some C ∧ c * (s : ℝ) ^ 2 ≤ C.length) at hc
    rw [he] at hc
    have hsub : {v ∈ H.1.vertices | ∃ n ≤ R, RevealedPath H.1 (T.origin d) n v} ⊆
        {v : T.Vertex | T.graph.dist (T.origin d) v ≤ R} := by
      rintro v ⟨_, n, hn, hv⟩
      exact hv.dist_le.trans hn
    let _ : Finite T.Dart := hT.1
    let _ : Finite T.Vertex := Quotient.finite _
    exact False.elim (hc.not_ge ((Set.ncard_le_ncard hsub).trans hcount))
  | some _ => rfl

/-- The probability-only assertion of Lemma F. -/
def BoundarySmallBallTail : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧
    ∀ (R s L : ℕ), 1 ≤ R → 1 ≤ s → C₀ * s ≤ R → R * s ≤ L →
      ∀ i : Fin L, boltzmann L (boundarySmallBall i R s) ≤
        ENNReal.ofReal (C * ((s : ℝ) / R) ^ D)

/-- The probability-only assertion is a consequence of the reservoir assertion. -/
theorem BoundarySmallBallWithReservoir.tail (h : BoundarySmallBallWithReservoir) :
    BoundarySmallBallTail := by
  obtain ⟨C₀, c, hC₀, _, hf⟩ := h
  refine ⟨C₀, hC₀, fun D hD => ?_⟩
  obtain ⟨C, hC, h⟩ := hf D hD
  refine ⟨C, hC, fun R s L hR hs hscale hper i => ?_⟩
  obtain ⟨E, hE⟩ := h R s L hR hs hscale hper i
  exact (boundarySmallBall_le_failure E).trans hE

end LemmaF
end PlanarMapsGrowthFragmentations
