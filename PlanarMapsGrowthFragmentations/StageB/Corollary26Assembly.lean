/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.StageB.AmplificationAnalytic
public import PlanarMapsGrowthFragmentations.StageB.LemmaH3Pointed
public import PlanarMapsGrowthFragmentations.StageB.LemmaH3Terminal
public import PlanarMapsGrowthFragmentations.StageB.LemmaH4
public import PlanarMapsGrowthFragmentations.StageB.LemmaFComplete

/-!
# Corollary 26 from the interior first moment

The boundary first moment follows from Lemma F. Adding it to the interior
first moment gives the estimate for amplification with volume scale `p²`.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace PlanarMapsGrowthFragmentations.StageB.Corollary26

open Amplification

private def badBoundary (T : Triangulation) (r s : ℕ) : Set T.Vertex :=
  {x ∈ T.boundaryVertices | (vertexBall T.graph x r).ncard ≤ s ^ 4}

private theorem badBoundary_card_iso {T U : Triangulation} (h : T.Iso U) (r s : ℕ) :
    (badBoundary T r s).ncard = (badBoundary U r s).ncard := by
  obtain ⟨e⟩ := Counting.iso_mapIso h
  have hb (x : T.Vertex) : e.vertices x ∈ U.boundaryVertices ↔ x ∈ T.boundaryVertices := by
    change (∃ d, U.origin d = e.vertices x ∧ U.leftFace d = U.externalFace) ↔ _
    symm
    apply e.darts.exists_congr
    intro d
    simp only [← e.vertices_origin, ← e.faces_leftFace, ← e.faces_externalFace,
      Equiv.apply_eq_iff_eq]
  have he : e.vertices '' badBoundary T r s = badBoundary U r s := by
    ext x
    obtain ⟨y, rfl⟩ := e.vertices.surjective x
    rw [Set.mem_image_equiv]
    simp only [Equiv.symm_apply_apply, badBoundary, Set.mem_ofPred_eq, hb]
    have hh : (vertexBall U.graph (e.vertices y) r).ncard =
        (vertexBall T.graph y r).ncard := ballCard_graphIso (graphIso_of_mapIso e) y r
    rw [hh]
  rw [← he, Set.ncard_image_of_injective _ e.vertices.injective]

private theorem boundary_count_aeMeasurable (p r s : ℕ) :
    AEMeasurable (fun T => ((badBoundary T r s).ncard : ℝ≥0∞)) (boltzmann p) := by
  classical
  let g (T : Triangulation) : ℝ≥0∞ :=
    if Finite T.Dart ∧ T.perimeter = p then (badBoundary T r s).ncard else 0
  refine ⟨g, ?_, ?_⟩
  · intro S hS
    let B : Set Triangulation := {T | Finite T.Dart ∧ T.perimeter = p}
    have hB := BoltzmannProbability.measurableSet_finite_perimeter p
    have hg : g ⁻¹' S = {T | Finite T.Dart ∧ T.perimeter = p ∧
        ((badBoundary T r s).ncard : ℝ≥0∞) ∈ S} ∪ (if (0 : ℝ≥0∞) ∈ S then Bᶜ else ∅) := by
      ext T
      by_cases hT : Finite T.Dart ∧ T.perimeter = p <;>
        by_cases h0 : (0 : ℝ≥0∞) ∈ S <;> simp [g, B, hT, h0, ← and_assoc]
    rw [hg]
    refine (Proposition3Finite.measurable_finite_event p _ ?_).union ?_
    · intro V W hV h
      change ((badBoundary V r s).ncard : ℝ≥0∞) ∈ S at h
      rwa [badBoundary_card_iso hV r s] at h
    · split_ifs
      · exact hB.compl
      · exact MeasurableSet.empty
  · filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T hT
    exact (ite_eq_left hT).symm

private theorem centerCount_eq {T : Triangulation} (hT : Finite T.Dart) (r s : ℕ) :
    centerCount r ((s : ℝ) ^ (4 : ℕ)) T =
      interiorCount r s T + ((badBoundary T r s).ncard : ℝ≥0∞) := by
  let : Finite T.Dart := hT
  let : Finite T.Vertex := Quotient.finite _
  have hdis : Disjoint (badInterior T r s) (badBoundary T r s) :=
    Set.disjoint_left.mpr fun _ hx hy => hx.1 hy.1
  have hset : {x : T.Vertex | ((vertexBall T.graph x r).ncard : ℝ) ≤ (s : ℝ) ^ (4 : ℕ)} =
      badInterior T r s ∪ badBoundary T r s := by
    ext x
    have hc : ((vertexBall T.graph x r).ncard : ℝ) ≤ (s : ℝ) ^ (4 : ℕ) ↔
        (vertexBall T.graph x r).ncard ≤ s ^ 4 := by exact_mod_cast Iff.rfl
    by_cases h : x ∈ T.boundaryVertices <;> simp [badInterior, badBoundary, hc, h]
  rw [centerCount, interiorCount, ite_eq_left hT, ite_eq_left hT, hset,
    Set.ncard_union_eq hdis, Nat.cast_add]

/-- Adding the proved boundary estimate to an interior estimate with exponent 12
suffices for Corollary 26. -/
theorem corollary26_of_interior_moment {C₀ K : ℝ} (hK : 0 ≤ K)
    (hInterior : ∀ (R s p : ℕ), 1 ≤ s → C₀ * (s : ℝ) ≤ R → R ^ 2 ≤ p →
      (∫⁻ T, interiorCount R s T ∂boltzmann p) ≤
        ENNReal.ofReal (K * (p : ℝ) ^ 2 * ((s : ℝ) / R) ^ (12 : ℝ))) :
    PlanarMapsGrowthFragmentations.Corollary26 := by
  obtain ⟨B₀, _, hB⟩ := h4_of_lemmaF LemmaF.boundarySmallBallWithReservoir
  obtain ⟨L, hL, hBoundary⟩ := hB 12 (by norm_num)
  let C := max 1 (max C₀ B₀)
  have hpv (p : ℕ) : ((p : ℝ) ^ (2 : ℕ)) ^ (1 / 4 : ℝ) = Real.sqrt (p : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Real.sqrt_eq_rpow]
    norm_num
  have hmoment (i : {p : ℕ // 1 ≤ p}) (R s : ℕ)
      (hs : 1 ≤ s) (hscale : C * (s : ℝ) ≤ R)
      (hR : (R : ℝ) ≤ ((i.val : ℝ) ^ (2 : ℕ)) ^ (1 / 4 : ℝ)) :
      (∫⁻ T, centerCount R ((s : ℝ) ^ (4 : ℕ)) T ∂boltzmann i.val) ≤
        ENNReal.ofReal ((K + L) * (i.val : ℝ) ^ 2 * ((s : ℝ) / R) ^ (12 : ℝ)) := by
    rw [hpv] at hR
    have hp : R ^ 2 ≤ i.val := by
      exact_mod_cast (Real.le_sqrt (Nat.cast_nonneg R) (Nat.cast_nonneg i.val)).mp hR
    have hscale₁ : C₀ * (s : ℝ) ≤ R :=
      (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right 1 _))
        (Nat.cast_nonneg _)).trans hscale
    have hscale₂ : B₀ * (s : ℝ) ≤ R :=
      (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right 1 _))
        (Nat.cast_nonneg _)).trans hscale
    have hEq : (fun T => centerCount R ((s : ℝ) ^ (4 : ℕ)) T) =ᵐ[boltzmann i.val]
        (fun T => interiorCount R s T + ((badBoundary T R s).ncard : ℝ≥0∞)) := by
      filter_upwards [BoltzmannProbability.ae_finite_perimeter i.val] with T hT
      exact centerCount_eq hT.1 R s
    rw [lintegral_congr_ae hEq, lintegral_add_right' _ (boundary_count_aeMeasurable i.val R s)]
    refine (add_le_add (hInterior R s i.val hs hscale₁ hp)
      (hBoundary R s i.val hs hscale₂ hp)).trans ?_
    have hi : (1 : ℝ) ≤ i.val := by exact_mod_cast i.property
    have hii : (i.val : ℝ) ≤ (i.val : ℝ) ^ 2 := by nlinarith
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ K * (i.val : ℝ) ^ 2 * ((s : ℝ) / R) ^ (12 : ℝ) +
          L * (i.val : ℝ) ^ 2 * ((s : ℝ) / R) ^ (12 : ℝ) := by gcongr
      _ = _ := by ring
  intro ε hε
  simpa only [iSup_subtype, hpv] using
    (tendsto_iSup_smallBallEvent (ι := {p : ℕ // 1 ≤ p})
      (fun i => boltzmann i.val) (fun i => (i.val : ℝ) ^ (2 : ℕ))
      (fun i => one_le_pow₀ (by exact_mod_cast i.property)) (le_max_left 1 _)
      (add_nonneg hK hL.le) (a := 0) (D := 12) le_rfl (by norm_num)
      (fun i R s hs hc hr => by simpa only [Real.rpow_zero, mul_one] using hmoment i R s hs hc hr)
      hε)

end PlanarMapsGrowthFragmentations.StageB.Corollary26
