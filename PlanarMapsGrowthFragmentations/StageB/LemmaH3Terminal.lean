/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.LemmaH3Contact
public import PlanarMapsGrowthFragmentations.StageB.LemmaH1Bounded
public import PlanarMapsGrowthFragmentations.Counting.RootStepTransport
public import PlanarMapsGrowthFragmentations.Proofs.Proposition3FiniteTransport

/-!
# The bad first-contact kernel

The first-contact census with a small ball injects into a marked disk
census restricted to a small ball at boundary index one.
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal Classical

namespace PlanarMapsGrowthFragmentations
namespace StageB.Corollary26

open Amplification

/-- A dart isomorphism induces a graph isomorphism on the vertex quotients. -/
def graphIso_of_mapIso {T U : RootedMap} (e : Counting.MapIso T U) : T.graph ≃g U.graph where
  toEquiv := e.vertices
  map_rel_iff' := by
    intro x y
    have hh (a b : T.Vertex) :
        (∃ d, U.origin d = e.vertices a ∧ U.target d = e.vertices b) ↔
          (∃ d, T.origin d = a ∧ T.target d = b) := by
      symm
      apply e.darts.exists_congr
      intro d
      simp only [RootedMap.target, ← e.edge, ← e.vertices_origin, e.vertices.apply_eq_iff_eq]
    simp only [RootedMap.graph, SimpleGraph.fromRel_adj, hh, ne_eq, e.vertices.apply_eq_iff_eq]

theorem ballCard_graphIso {T U : RootedMap} (e : T.graph ≃g U.graph) (x : T.Vertex) (r : ℕ) :
    (vertexBall U.graph (e x) r).ncard = (vertexBall T.graph x r).ncard := by
  have hd (y : T.Vertex) : U.graph.dist (e x) (e y) = T.graph.dist x y := by
    obtain ⟨w, hw⟩ := (PeelingD2.graph_reachable x y).exists_walk_length_eq_dist
    obtain ⟨v, hv⟩ := (PeelingD2.graph_reachable (e x) (e y)).exists_walk_length_eq_dist
    exact le_antisymm (by simpa [hw] using SimpleGraph.dist_le (w.map e.toHom))
      (by simpa [hv] using SimpleGraph.dist_le (v.map e.symm.toHom))
  have he : e '' vertexBall T.graph x r = vertexBall U.graph (e x) r := by
    ext y
    obtain ⟨z, rfl⟩ := e.surjective y
    constructor
    · rintro ⟨w, hw, hwz⟩
      obtain rfl := e.injective hwz
      change U.graph.dist (e x) (e w) ≤ r
      rwa [hd]
    · intro hz
      exact ⟨z, by simpa [vertexBall, hd] using hz, rfl⟩
  rw [← he, Set.ncard_image_of_injective _ e.injective]

theorem boundarySmallBall_of_iso {T U : Triangulation} (h : T.Iso U) {i r s : ℕ}
    (ht : T ∈ LemmaF.boundarySmallBall i r s) : U ∈ LemmaF.boundarySmallBall i r s := by
  obtain ⟨e⟩ := Counting.iso_mapIso h
  obtain ⟨d, hi, hd⟩ := ht
  refine ⟨e.darts d, ?_, ?_⟩
  · rw [← RootStep.map_boundary e, List.getElem?_map, hi, Option.map_some]
  · have hh := ballCard_graphIso (graphIso_of_mapIso e) (T.origin d) r
    exact hh.le.trans hd

namespace Annulus

/-- The subcensus of terminal contacts for which the marked opened polygon
has a small ball at the contact copy. -/
def badTerminal (n k p r s : ℕ) : Set (terminalCensus n k p) :=
  {a | Quotient.out (terminalRecord a).1.val ∈ LemmaF.boundarySmallBall 1 r s}

/-- A small original ball implies membership in the terminal subcensus at twice
the volume-scale parameter. -/
theorem mem_badTerminal {n k p : ℕ} (a : terminalCensus n k p) (x : (Quotient.out a.val.val).Vertex)
    {r R s : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (hp : 1 ≤ p)
    (hd : let A := Quotient.out a.val.val
      A.graph.dist x (A.origin A.deleted.t2.val) + r ≤ R)
    (hb : (vertexBall (Quotient.out a.val.val).graph x R).ncard ≤ s ^ 4) :
    a ∈ badTerminal n k p r (2 * s) := by
  let A := Quotient.out a.val.val
  let h : A.FirstContact := Classical.choice a.property
  have hper : 1 < (A.openContact h).perimeter := by
    rw [A.openContact_perimeter h, (census_out a.val).2.1, (census_out a.val).2.2]
    omega
  have hb' := contact_boundarySmallBall h x hs hd hb hper
  have he : (A.openContact h).Iso (Quotient.out (terminalRecord a).1.val) :=
    Quotient.exact (Quotient.out_eq (terminalRecord a).1.val).symm
  exact boundarySmallBall_of_iso he hb'

/-- The restricted terminal census counts at most `p` marks for each admissible disk. -/
theorem badTerminal_card_le (n k p r s : ℕ) :
    (badTerminal n k p r s).ncard ≤
      p * ({q : triangulations n (k + p + 1) |
        Quotient.out q.val ∈ LemmaF.boundarySmallBall 1 r s}).ncard := by
  let good : Set (triangulations n (k + p + 1)) :=
    {q | Quotient.out q.val ∈ LemmaF.boundarySmallBall 1 r s}
  let f : badTerminal n k p r s → Fin p × good :=
    fun a => ⟨(terminalRecord a.val).2, ⟨(terminalRecord a.val).1, a.property⟩⟩
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply terminalRecord_injective n k p
    exact Prod.ext (congrArg (fun x : Fin p × good => x.2.val) hab) (congrArg Prod.fst hab)
  have hc := Nat.card_le_card_of_injective f hinj
  rwa [Nat.card_prod, Nat.card_fin] at hc

private theorem boundary_counting_eq (n p r s : ℕ) :
    countingLaw n p {T | Finite T.Dart ∧ T.perimeter = p ∧
        T ∈ LemmaF.boundarySmallBall 1 r s} =
      ({q : triangulations n p | Quotient.out q.val ∈ LemmaF.boundarySmallBall 1 r s}.ncard : ℝ≥0∞)
    := by
  let S := {T : Triangulation | Finite T.Dart ∧ T.perimeter = p ∧
    T ∈ LemmaF.boundarySmallBall 1 r s}
  have hm : MeasurableSet S := Proposition3Finite.measurable_finite_event p _
    (fun {_ _} h hs => boundarySmallBall_of_iso h hs)
  change countingLaw n p S = _
  rw [countingLaw, Measure.sum_apply _ hm]
  simp only [Measure.dirac_apply' _ hm, Set.indicator_apply, Pi.one_apply]
  have hs (q : triangulations n p) :
      Quotient.out q.val ∈ S ↔ Quotient.out q.val ∈ LemmaF.boundarySmallBall 1 r s :=
    ⟨fun h => h.2.2, fun h => ⟨(Counting.out_spec q).1, (Counting.out_spec q).2.1, h⟩⟩
  simp_rw [hs]
  rw [tsum_fintype, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card']
  have he : Finset.univ.filter (fun q : triangulations n p =>
      Quotient.out q.val ∈ LemmaF.boundarySmallBall 1 r s) =
      ({q : triangulations n p |
        Quotient.out q.val ∈ LemmaF.boundarySmallBall 1 r s} :
        Set (triangulations n p)).toFinset := by
    ext q
    simp
  rw [he]

/-- Summing the restricted terminal weights gives the marked-disk
Boltzmann bound, before applying the boundary estimate. -/
theorem badTerminal_mass_le (k p r s : ℕ) :
    (∑' n, ENNReal.ofReal (criticalWeight ^ n) * (badTerminal n k p r s).ncard) ≤
      (p : ℝ≥0∞) * ENNReal.ofReal (Z (k + p + 1)) *
        boltzmann (k + p + 1) (LemmaF.boundarySmallBall 1 r s) := by
  let L := k + p + 1
  let S := {T : Triangulation | Finite T.Dart ∧ T.perimeter = L ∧
    T ∈ LemmaF.boundarySmallBall 1 r s}
  have hm : MeasurableSet S := Proposition3Finite.measurable_finite_event L _
    (fun {_ _} h hs => boundarySmallBall_of_iso h hs)
  have hz : 0 < Z L := K1Weights.Z_pos partitionFunction (by dsimp [L]; omega)
  have hS : boltzmann L S ≤ boltzmann L (LemmaF.boundarySmallBall 1 r s) :=
    measure_mono fun _ h => h.2.2
  change _ ≤ (p : ℝ≥0∞) * ENNReal.ofReal (Z L) * boltzmann L _
  calc
    _ ≤ (p : ℝ≥0∞) * ENNReal.ofReal (Z L) * boltzmann L S := by
      rw [boltzmann, Measure.sum_apply _ hm, ← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro n
      have hc := badTerminal_card_le n k p r s
      change _ ≤ (p : ℝ≥0∞) * ENNReal.ofReal (Z L) *
        (ENNReal.ofReal (criticalWeight ^ n / Z L) * countingLaw n L S)
      have hmul : ENNReal.ofReal (Z L) * ENNReal.ofReal (criticalWeight ^ n / Z L) =
          ENNReal.ofReal (criticalWeight ^ n) := by
        rw [← ENNReal.ofReal_mul hz.le]
        congr 1
        field_simp
      rw [boundary_counting_eq, mul_assoc (p : ℝ≥0∞), ← mul_assoc (ENNReal.ofReal (Z L)), hmul]
      rw [← mul_assoc, mul_comm (p : ℝ≥0∞), mul_assoc, ← Nat.cast_mul]
      gcongr
    _ ≤ _ := by gcongr

/-- The probability-only boundary estimate bounds the restricted terminal kernel
at every admissible perimeter and residual radius. -/
theorem badTerminal_mass_small (hF : LemmaF.BoundarySmallBallTail) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ D : ℝ, 0 < D → ∃ K : ℝ, 0 < K ∧
      ∀ (k p r s : ℕ), 1 ≤ k → 1 ≤ p → 1 ≤ r → 1 ≤ s → C₀ * (s : ℝ) ≤ r → r * s ≤ k + p + 1 →
        (∑' n, ENNReal.ofReal (criticalWeight ^ n) * (badTerminal n k p r s).ncard) ≤
          (p : ℝ≥0∞) * ENNReal.ofReal (Z (k + p + 1)) *
            ENNReal.ofReal (K * ((s : ℝ) / r) ^ D) := by
  obtain ⟨C₀, hC₀, hh⟩ := hF
  refine ⟨C₀, hC₀, fun D hD => ?_⟩
  obtain ⟨K, hK, hf⟩ := hh D hD
  refine ⟨K, hK, fun k p r s hk hp hr hs hscale hper => ?_⟩
  refine (badTerminal_mass_le k p r s).trans ?_
  have hi : 1 < k + p + 1 := by omega
  have he := hf r s (k + p + 1) hr hs hscale hper ⟨1, hi⟩
  exact mul_right_mono he

end Annulus
end StageB.Corollary26
end PlanarMapsGrowthFragmentations
